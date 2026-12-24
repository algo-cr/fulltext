require "digest/crc32"
require "./errors"
require "./analyzer"
require "./query"

module Fulltext
  # Global corpus-wide BM25 statistics used to compute consistent BM25 scores
  # across multiple batches, partitions, or cold storage segments.
  #
  # ```
  # seg_a = Fulltext::Segment.build([{1_i64, "Crystal streaming engine"}])
  # seg_b = Fulltext::Segment.build([{2_i64, "Crystal columnar database"}])
  # stats = Fulltext::CorpusStats.merge([seg_a.corpus_stats, seg_b.corpus_stats])
  #
  # hits_a = seg_a.search("crystal", corpus_stats: stats)
  # hits_b = seg_b.search("crystal", corpus_stats: stats)
  # ```
  struct CorpusStats
    # Total number of indexed documents across the corpus.
    getter doc_count : Int64

    # Average analyzed token count per document across the corpus.
    getter avgdl : Float64

    # Document frequency (`term => document_count`) map for analyzed terms.
    getter df : Hash(String, Int64)

    # Creates a `CorpusStats` snapshot from `doc_count`, `avgdl`, and per-term `df`.
    def initialize(
      @doc_count : Int64,
      @avgdl : Float64,
      @df : Hash(String, Int64) = {} of String => Int64,
    )
    end

    # Merges multiple per-segment `CorpusStats` snapshots into a single global
    # statistics object by summing document counts, total token lengths, and
    # per-term document frequencies.
    def self.merge(segments : Array(CorpusStats)) : CorpusStats
      total_docs = 0_i64
      total_len = 0.0
      merged_df = {} of String => Int64

      segments.each do |cs|
        total_docs += cs.doc_count
        total_len += cs.avgdl * cs.doc_count.to_f64
        cs.df.each do |term, freq|
          merged_df[term] = (merged_df[term]? || 0_i64) + freq
        end
      end

      avg = total_docs > 0 ? total_len / total_docs.to_f64 : 0.0
      new(total_docs, avg, merged_df)
    end
  end

  # Compact sorted posting entry stored inside an immutable `InvertedIndexSegment`.
  struct SegmentPosting
    # External document identifier.
    getter doc_id : Int64

    # Term frequency (number of occurrences of the term in `doc_id`).
    getter tf : Int32

    # Zero-based original token positions of the term in `doc_id` (empty when
    # the segment was built with `include_positions: false`).
    getter positions : Array(Int32)

    # Creates a `SegmentPosting` for `doc_id` with term frequency `tf` and optional `positions`.
    def initialize(@doc_id : Int64, @tf : Int32, @positions : Array(Int32) = [] of Int32)
    end
  end

  # Immutable, deterministic, binary-serializable inverted index segment for
  # persisted cold-storage full-text search (`.fts` sidecars).
  #
  # Stores a lexicographically sorted term dictionary with delta-varint
  # compressed sorted `doc_id` posting lists (plus optional delta-varint
  # token positions), analyzer configuration (including custom stop words in v2),
  # and a trailing IEEE CRC32 integrity checksum.
  #
  # ```
  # seg = Fulltext::InvertedIndexSegment.build([
  #   {1_i64, "Crystal streaming search engine"},
  #   {2_i64, "Distributed columnar storage"},
  # ])
  # bytes = seg.to_bytes
  # restored = Fulltext::InvertedIndexSegment.from_bytes(bytes)
  # restored.search("streaming search", limit: 5).first[0] # => 1_i64
  # ```
  class InvertedIndexSegment
    # Four-byte magic header (`"QFTS"`) identifying serialized segments.
    MAGIC = Bytes[81, 70, 84, 83] # "QFTS"

    # Legacy binary format version 1 (default English stop words only).
    VERSION_V1 = 1_u16

    # Current binary format version 2 (supports persisted custom stop-word sets).
    VERSION = 2_u16

    # Header flag bit indicating that positional token offsets are stored.
    FLAG_POSITIONS = 0x0001_u16

    # Header flag bit indicating that a custom stop-word table follows the header.
    FLAG_CUSTOM_STOPWORDS = 0x0002_u16

    # Analyzer flag bit indicating `Analyzer#remove_stopwords?` is enabled.
    ANALYZER_STOP = 0x01_u8

    # Analyzer flag bit indicating `Analyzer#stem?` is enabled.
    ANALYZER_STEM = 0x02_u8

    # Text `Analyzer` configuration used to build and query this segment.
    getter analyzer : Analyzer

    # BM25 term-frequency saturation parameter `k1`.
    getter k1 : Float64

    # BM25 document-length normalization parameter `b`.
    getter b : Float64

    # Total number of documents stored in this segment.
    getter doc_count : Int64

    # Sum of analyzed token lengths across all documents in this segment.
    getter total_doc_length : Int64

    # Returns `true` if token positions are stored (required for `#search_phrase`).
    getter? has_positions : Bool

    # Lexicographically sorted array of distinct analyzed terms in this segment.
    getter terms : Array(String)

    # Flat cache-contiguous posting storage (zero per-posting Array allocations).
    @term_posting_starts : Array(Int32)
    @posting_doc_ids : Array(Int64)
    @posting_tfs : Array(Int32)
    @posting_pos_starts : Array(Int32)
    @posting_positions : Array(Int32)
    @doc_ids : Array(Int64)
    @doc_lengths : Array(Int32)

    # Constructs an `InvertedIndexSegment` from pre-sorted `terms`, corresponding
    # per-term `postings` arrays (sorted by `doc_id`), sorted `doc_ids`, and
    # parallel `doc_lengths`.
    def initialize(
      @terms : Array(String),
      postings : Array(Array(SegmentPosting)),
      @doc_ids : Array(Int64),
      @doc_lengths : Array(Int32),
      @total_doc_length : Int64,
      @analyzer : Analyzer = Analyzer.new,
      @k1 : Float64 = 1.2,
      @b : Float64 = 0.75,
      @has_positions : Bool = true,
    )
      @doc_count = @doc_ids.size.to_i64

      total_postings = 0
      total_positions = 0
      postings.each do |plist|
        total_postings += plist.size
        if @has_positions
          plist.each { |p| total_positions += p.positions.size }
        end
      end

      @term_posting_starts = Array(Int32).new(@terms.size + 1)
      @posting_doc_ids = Array(Int64).new(total_postings)
      @posting_tfs = Array(Int32).new(total_postings)
      @posting_pos_starts = @has_positions ? Array(Int32).new(total_postings + 1) : [] of Int32
      @posting_positions = @has_positions ? Array(Int32).new(total_positions) : [] of Int32

      postings.each do |plist|
        @term_posting_starts << @posting_doc_ids.size
        plist.each do |p|
          @posting_doc_ids << p.doc_id
          @posting_tfs << p.tf
          if @has_positions
            @posting_pos_starts << @posting_positions.size
            p.positions.each { |pos| @posting_positions << pos }
          end
        end
      end
      @term_posting_starts << @posting_doc_ids.size
      @posting_pos_starts << @posting_positions.size if @has_positions
    end

    # :nodoc:
    protected def initialize(
      @terms : Array(String),
      @term_posting_starts : Array(Int32),
      @posting_doc_ids : Array(Int64),
      @posting_tfs : Array(Int32),
      @posting_pos_starts : Array(Int32),
      @posting_positions : Array(Int32),
      @doc_ids : Array(Int64),
      @doc_lengths : Array(Int32),
      @total_doc_length : Int64,
      @analyzer : Analyzer,
      @k1 : Float64,
      @b : Float64,
      @has_positions : Bool,
    )
      @doc_count = @doc_ids.size.to_i64
    end

    # :nodoc:
    protected def self.from_flat(
      terms : Array(String),
      term_posting_starts : Array(Int32),
      posting_doc_ids : Array(Int64),
      posting_tfs : Array(Int32),
      posting_pos_starts : Array(Int32),
      posting_positions : Array(Int32),
      doc_ids : Array(Int64),
      doc_lengths : Array(Int32),
      total_doc_length : Int64,
      analyzer : Analyzer = Analyzer.new,
      k1 : Float64 = 1.2,
      b : Float64 = 0.75,
      has_positions : Bool = true,
    ) : InvertedIndexSegment
      new(
        terms,
        term_posting_starts,
        posting_doc_ids,
        posting_tfs,
        posting_pos_starts,
        posting_positions,
        doc_ids,
        doc_lengths,
        total_doc_length,
        analyzer,
        k1,
        b,
        has_positions,
      )
    end

    # Low-allocation streaming builder for monotonic unique `doc_id`s (e.g. cold
    # storage table flushes). Stores postings in flat per-term primitive arrays
    # and interns each distinct term `String` exactly once across the segment.
    #
    # ```
    # builder = Fulltext::InvertedIndexSegment::Builder.new
    # builder.add_text(1_i64, "Crystal streaming search engine")
    # builder.add_bytes(5_i64, "Fast columnar storage engine".to_slice)
    # segment = builder.finish
    # segment.doc_count # => 2_i64
    # ```
    class Builder
      @analyzer : Analyzer
      @k1 : Float64
      @b : Float64
      @include_positions : Bool
      @max_terms : Int64?
      @terms = [] of String
      @term_dict = Hash(Bytes, Int32).new
      @term_doc_ids = [] of Array(Int64)
      @term_tfs = [] of Array(Int32)
      @term_pos_starts = [] of Array(Int32)
      @term_positions = [] of Array(Int32)
      @doc_ids : Array(Int64)
      @doc_lengths : Array(Int32)
      @total_doc_length = 0_i64
      @last_doc_id = Int64::MIN
      @has_last = false
      @doc_pairs = Array({Int32, Int32}).new(32)

      # Creates a new streaming segment builder.
      #
      # - `analyzer`: text analyzer applied to every added document.
      # - `k1`, `b`: BM25 ranking parameters recorded in the resulting segment.
      # - `include_positions`: whether to store token positions for phrase search.
      # - `max_terms`: optional cap on distinct dictionary terms.
      # - `initial_docs`: initial capacity hint for document metadata arrays.
      def initialize(
        @analyzer : Analyzer = Analyzer.new,
        @k1 : Float64 = 1.2,
        @b : Float64 = 0.75,
        @include_positions : Bool = true,
        @max_terms : Int64? = nil,
        initial_docs : Int32 = 64,
      )
        @doc_ids = Array(Int64).new(initial_docs)
        @doc_lengths = Array(Int32).new(initial_docs)
      end

      # Returns `true` if no documents have been added yet.
      def empty? : Bool
        @doc_ids.empty?
      end

      # Analyzes and appends `text` under `doc_id`.
      #
      # Raises `ArgumentError` if `doc_id` is not strictly greater than the
      # previously added document ID.
      def add_text(doc_id : Int64, text : String) : Nil
        add_bytes(doc_id, text.to_slice)
      end

      # Analyzes and appends UTF-8 `text` bytes under `doc_id` without allocating
      # an intermediate `String` for ASCII inputs.
      #
      # Raises `ArgumentError` if `doc_id` is not strictly greater than the
      # previously added document ID.
      def add_bytes(doc_id : Int64, text : Bytes) : Nil
        if @has_last && doc_id <= @last_doc_id
          raise ArgumentError.new("InvertedIndexSegment::Builder requires strictly increasing doc_ids (got #{doc_id} after #{@last_doc_id})")
        end
        @has_last = true
        @last_doc_id = doc_id

        @doc_pairs.clear
        doc_len = 0
        @analyzer.each_analyzed_term_bytes(text) do |term_bytes, pos|
          doc_len += 1
          tid = @term_dict[term_bytes]?
          if tid.nil?
            if (mt = @max_terms) && @terms.size.to_i64 >= mt
              next
            end
            owned = String.new(term_bytes)
            tid = @terms.size
            @terms << owned
            @term_dict[owned.to_slice] = tid
            @term_doc_ids << [] of Int64
            @term_tfs << [] of Int32
            if @include_positions
              @term_pos_starts << [] of Int32
              @term_positions << [] of Int32
            end
          end
          @doc_pairs << {tid, pos}
        end

        @doc_ids << doc_id
        @doc_lengths << doc_len
        @total_doc_length += doc_len.to_i64

        n = @doc_pairs.size
        return if n == 0

        # Sort pairs by (tid, pos) in-place (insertion sort for small docs: zero allocs)
        if n > 1
          if n <= 32
            ptr = @doc_pairs.to_unsafe
            i = 1
            while i < n
              key = ptr[i]
              j = i - 1
              while j >= 0 && (ptr[j][0] > key[0] || (ptr[j][0] == key[0] && ptr[j][1] > key[1]))
                ptr[j + 1] = ptr[j]
                j -= 1
              end
              ptr[j + 1] = key
              i += 1
            end
          else
            @doc_pairs.sort! do |a, b|
              c = a[0] <=> b[0]
              c == 0 ? (a[1] <=> b[1]) : c
            end
          end
        end

        # Emit one posting per unique tid in this document
        ptr = @doc_pairs.to_unsafe
        i = 0
        while i < n
          tid = ptr[i][0]
          j = i + 1
          while j < n && ptr[j][0] == tid
            j += 1
          end
          tf = j - i
          @term_doc_ids[tid] << doc_id
          @term_tfs[tid] << tf
          if @include_positions
            pbuf = @term_positions[tid]
            @term_pos_starts[tid] << pbuf.size
            k = i
            while k < j
              pbuf << ptr[k][1]
              k += 1
            end
          end
          i = j
        end
      end

      # Sorts the term dictionary and freezes all accumulated postings into an
      # immutable `InvertedIndexSegment`.
      def finish : InvertedIndexSegment
        n_terms = @terms.size
        order = Array(Int32).new(n_terms) { |i| i }
        order.sort! { |a, b| @terms[a] <=> @terms[b] }

        sorted_terms = Array(String).new(n_terms) { |i| @terms[order[i]] }
        total_postings = 0
        total_positions = 0
        order.each do |tid|
          total_postings += @term_doc_ids[tid].size
          total_positions += @term_positions[tid].size if @include_positions
        end

        term_posting_starts = Array(Int32).new(n_terms + 1)
        posting_doc_ids = Array(Int64).new(total_postings)
        posting_tfs = Array(Int32).new(total_postings)
        posting_pos_starts = @include_positions ? Array(Int32).new(total_postings + 1) : [] of Int32
        posting_positions = @include_positions ? Array(Int32).new(total_positions) : [] of Int32

        order.each do |tid|
          term_posting_starts << posting_doc_ids.size
          dids = @term_doc_ids[tid]
          tfs = @term_tfs[tid]
          dids.each { |d| posting_doc_ids << d }
          tfs.each { |tf| posting_tfs << tf }
          if @include_positions
            base = posting_positions.size
            @term_pos_starts[tid].each { |ps| posting_pos_starts << (base + ps) }
            @term_positions[tid].each { |p| posting_positions << p }
          end
        end
        term_posting_starts << posting_doc_ids.size
        posting_pos_starts << posting_positions.size if @include_positions

        InvertedIndexSegment.from_flat(
          sorted_terms,
          term_posting_starts,
          posting_doc_ids,
          posting_tfs,
          posting_pos_starts,
          posting_positions,
          @doc_ids,
          @doc_lengths,
          @total_doc_length,
          @analyzer,
          @k1,
          @b,
          @include_positions,
        )
      end
    end

    # Builds an immutable `InvertedIndexSegment` from an enumerable of `{doc_id, text}` pairs.
    def self.build(
      docs : Enumerable({Int64, String}),
      analyzer : Analyzer = Analyzer.new,
      k1 : Float64 = 1.2,
      b : Float64 = 0.75,
      include_positions : Bool = true,
      max_terms : Int64? = nil,
    ) : InvertedIndexSegment
      doc_len_map = {} of Int64 => Int32
      doc_terms_map = {} of Int64 => Array(String)
      term_map = {} of String => Hash(Int64, SegmentPosting)
      total_len = 0_i64

      docs.each do |doc_id, text|
        if prev_len = doc_len_map[doc_id]?
          total_len -= prev_len.to_i64
          if prev_terms = doc_terms_map.delete(doc_id)
            prev_terms.each do |old_term|
              if old_plist = term_map[old_term]?
                old_plist.delete(doc_id)
                term_map.delete(old_term) if old_plist.empty?
              end
            end
          end
        end

        if include_positions
          tokens = analyzer.tokenize_with_positions(text)
          doc_len = tokens.size
          doc_len_map[doc_id] = doc_len
          total_len += doc_len.to_i64

          tpos = {} of String => Array(Int32)
          tokens.each do |term, pos|
            list = tpos[term]?
            if list
              list << pos
            else
              tpos[term] = [pos]
            end
          end

          recorded_terms = Array(String).new(tpos.size)
          tpos.each do |term, positions|
            plist = term_map[term]?
            unless plist
              next if max_terms && term_map.size.to_i64 >= max_terms
              plist = {} of Int64 => SegmentPosting
              term_map[term] = plist
            end
            plist[doc_id] = SegmentPosting.new(doc_id, positions.size, positions)
            recorded_terms << term
          end
          doc_terms_map[doc_id] = recorded_terms
        else
          tokens = analyzer.tokenize(text)
          doc_len = tokens.size
          doc_len_map[doc_id] = doc_len
          total_len += doc_len.to_i64

          tfs = {} of String => Int32
          tokens.each { |term| tfs[term] = (tfs[term]? || 0) + 1 }

          recorded_terms = Array(String).new(tfs.size)
          tfs.each do |term, tf|
            plist = term_map[term]?
            unless plist
              next if max_terms && term_map.size.to_i64 >= max_terms
              plist = {} of Int64 => SegmentPosting
              term_map[term] = plist
            end
            plist[doc_id] = SegmentPosting.new(doc_id, tf)
            recorded_terms << term
          end
          doc_terms_map[doc_id] = recorded_terms
        end
      end

      sorted_docs = doc_len_map.keys.sort!
      sorted_doc_lens = Array(Int32).new(sorted_docs.size) { |i| doc_len_map[sorted_docs[i]] }

      sorted_terms = term_map.keys.sort!
      sorted_postings = Array(Array(SegmentPosting)).new(sorted_terms.size) do |i|
        plist = term_map[sorted_terms[i]]
        arr = plist.values
        arr.sort_by!(&.doc_id)
        arr
      end

      new(
        sorted_terms,
        sorted_postings,
        sorted_docs,
        sorted_doc_lens,
        total_len,
        analyzer: analyzer,
        k1: k1,
        b: b,
        has_positions: include_positions,
      )
    end

    # Returns the number of distinct analyzed terms in the segment dictionary.
    def term_count : Int32
      @terms.size
    end

    # Returns the average analyzed token length across all documents in the segment.
    def avg_doc_length : Float64
      return 0.0 if @doc_count == 0
      @total_doc_length.to_f64 / @doc_count.to_f64
    end

    # Returns the analyzed token length for `doc_id`, or `nil` if not present.
    def doc_length(doc_id : Int64) : Int32?
      idx = @doc_ids.bsearch_index { |d| d >= doc_id }
      return nil unless idx && @doc_ids[idx] == doc_id
      @doc_lengths[idx]
    end

    # Binary-searches the sorted term dictionary returning the term index or `nil`.
    @[AlwaysInline]
    private def lookup_term_index(term : String) : Int32?
      idx = @terms.bsearch_index { |t| t >= term }
      return nil unless idx && @terms[idx] == term
      idx
    end

    # Binary-searches the sorted term dictionary for an already-analyzed `term`.
    def lookup_term(term : String) : Array(SegmentPosting)?
      ti = lookup_term_index(term)
      return nil unless ti
      s = @term_posting_starts[ti]
      e = @term_posting_starts[ti + 1]
      out = Array(SegmentPosting).new(e - s)
      i = s
      while i < e
        pos_arr = if @has_positions
                    ps = @posting_pos_starts[i]
                    pe = @posting_pos_starts[i + 1]
                    Array(Int32).new(pe - ps) { |k| @posting_positions[ps + k] }
                  else
                    [] of Int32
                  end
        out << SegmentPosting.new(@posting_doc_ids[i], @posting_tfs[i], pos_arr)
        i += 1
      end
      out
    end

    # Returns `true` if the already-analyzed `term` exists in the segment dictionary.
    def contains_term?(term : String) : Bool
      !lookup_term_index(term).nil?
    end

    # Returns the sorted list of matching `doc_id`s for an already-analyzed `term`.
    def doc_ids_for(term : String) : Array(Int64)
      ti = lookup_term_index(term)
      return [] of Int64 unless ti
      s = @term_posting_starts[ti]
      e = @term_posting_starts[ti + 1]
      Array(Int64).new(e - s) { |k| @posting_doc_ids[s + k] }
    end

    # Fast file/segment skip check for query predicates (conjunctive or disjunctive).
    def might_match_query?(query : String, match_all : Bool = true) : Bool
      q_terms = @analyzer.tokenize(query).uniq
      return true if q_terms.empty?
      if match_all
        !match_doc_ids(query, match_all: true).empty?
      else
        q_terms.any? { |t| contains_term?(t) }
      end
    end

    # Returns sorted matching `doc_id`s using linear merge intersection (when `match_all`)
    # or k-way union (when `!match_all`).
    def match_doc_ids(query : String, match_all : Bool = true) : Array(Int64)
      q_terms = @analyzer.tokenize(query).uniq
      return [] of Int64 if q_terms.empty? || @doc_count == 0

      if match_all
        term_indices = Array(Int32).new(q_terms.size)
        q_terms.each do |t|
          ti = lookup_term_index(t)
          return [] of Int64 unless ti
          term_indices << ti
        end
        intersect_term_indices(term_indices)
      else
        seen = Set(Int64).new
        q_terms.each do |t|
          if ti = lookup_term_index(t)
            s = @term_posting_starts[ti]
            e = @term_posting_starts[ti + 1]
            i = s
            while i < e
              seen << @posting_doc_ids[i]
              i += 1
            end
          end
        end
        seen.to_a.sort!
      end
    end

    # BM25-ranked search over this persisted segment, optionally using global `corpus_stats`.
    def search(
      query : String,
      limit : Int32 = 10,
      match_all : Bool = false,
      corpus_stats : CorpusStats? = nil,
    ) : Array({Int64, Float64})
      return [] of {Int64, Float64} if limit <= 0 || @doc_count == 0
      q_terms = @analyzer.tokenize(query).uniq
      return [] of {Int64, Float64} if q_terms.empty?

      if match_all
        search_conjunctive(q_terms, limit, corpus_stats)
      else
        search_disjunctive(q_terms, limit, corpus_stats)
      end
    end

    # Consecutive or sloppy positional phrase search over this persisted segment.
    def search_phrase(
      phrase : String,
      limit : Int32 = 10,
      slop : Int32 = 0,
      corpus_stats : CorpusStats? = nil,
    ) : Array({Int64, Float64})
      raise ArgumentError.new("Phrase slop must be >= 0, got #{slop}") if slop < 0
      return [] of {Int64, Float64} if limit <= 0 || @doc_count == 0 || !@has_positions

      phrase_tokens = @analyzer.tokenize_with_positions(phrase)
      return [] of {Int64, Float64} if phrase_tokens.empty?

      if phrase_tokens.size == 1
        return search_disjunctive([phrase_tokens[0][0]], limit, corpus_stats)
      end

      first_pos = phrase_tokens[0][1]
      term_indices = Array(Int32).new(phrase_tokens.size)
      rel_offsets = Array(Int32).new(phrase_tokens.size)

      phrase_tokens.each do |term, pos|
        ti = lookup_term_index(term)
        return [] of {Int64, Float64} unless ti
        term_indices << ti
        rel_offsets << (pos - first_pos)
      end

      cand_ids = intersect_term_indices(term_indices)
      return [] of {Int64, Float64} if cand_ids.empty?

      unique_terms = phrase_tokens.map(&.[0]).uniq
      unique_tids = unique_terms.map { |t| lookup_term_index(t).not_nil! }
      n = corpus_stats ? corpus_stats.doc_count : @doc_count
      avgdl = corpus_stats ? corpus_stats.avgdl : avg_doc_length
      idfs = Array(Float64).new(unique_tids.size) do |i|
        ti = unique_tids[i]
        df = corpus_stats ? (corpus_stats.df[unique_terms[i]]? || (@term_posting_starts[ti + 1] - @term_posting_starts[ti]).to_i64) : (@term_posting_starts[ti + 1] - @term_posting_starts[ti]).to_i64
        compute_idf(n, df)
      end
      scored = [] of {Int64, Float64}

      ti0 = term_indices[0]
      s0 = @term_posting_starts[ti0]
      e0 = @term_posting_starts[ti0 + 1]

      cand_ids.each do |doc_id|
        matched = if slop == 0
                    p0 = find_posting_index(s0, e0, doc_id)
                    next if p0 < 0
                    ps0 = @posting_pos_starts[p0]
                    pe0 = @posting_pos_starts[p0 + 1]

                    found = false
                    k0 = ps0
                    while k0 < pe0
                      start_pos = @posting_positions[k0]
                      ok = true
                      i = 1
                      while i < term_indices.size
                        tii = term_indices[i]
                        pi = find_posting_index(@term_posting_starts[tii], @term_posting_starts[tii + 1], doc_id)
                        if pi < 0 || !has_position_in_range?(@posting_pos_starts[pi], @posting_pos_starts[pi + 1], start_pos + rel_offsets[i])
                          ok = false
                          break
                        end
                        i += 1
                      end
                      if ok
                        found = true
                        break
                      end
                      k0 += 1
                    end
                    found
                  else
                    pos_lists = Array(Slice(Int32)).new(term_indices.size)
                    all_ok = true
                    term_indices.each do |tii|
                      pi = find_posting_index(@term_posting_starts[tii], @term_posting_starts[tii + 1], doc_id)
                      if pi < 0
                        all_ok = false
                        break
                      end
                      ps = @posting_pos_starts[pi]
                      pe = @posting_pos_starts[pi + 1]
                      pos_lists << Slice.new(@posting_positions.to_unsafe + ps, pe - ps)
                    end
                    all_ok && Fulltext.sloppy_phrase_match?(pos_lists, rel_offsets, slop)
                  end
        next unless matched
        scored << {doc_id, bm25_doc_score_indexed(doc_id, unique_tids, idfs, avgdl)}
      end

      rank_and_limit(scored, limit)
    end

    # Prefix search using binary search range scan on the sorted term dictionary.
    def search_prefix(
      prefix : String,
      limit : Int32 = 10,
      corpus_stats : CorpusStats? = nil,
    ) : Array({Int64, Float64})
      return [] of {Int64, Float64} if limit <= 0 || @doc_count == 0
      prefixes = @analyzer.normalize_prefixes(prefix).uniq
      return [] of {Int64, Float64} if prefixes.empty?

      matched_terms = [] of String
      prefixes.each do |pref|
        start_idx = @terms.bsearch_index { |t| t >= pref }
        next unless start_idx
        i = start_idx
        while i < @terms.size && @terms[i].starts_with?(pref)
          matched_terms << @terms[i]
          i += 1
        end
      end

      matched_terms.uniq!
      return [] of {Int64, Float64} if matched_terms.empty?
      search_disjunctive(matched_terms, limit, corpus_stats)
    end

    # Extracts corpus-level BM25 statistics (`doc_count`, `avgdl`, `df`) for
    # cross-segment score normalization.
    def corpus_stats : CorpusStats
      df_map = Hash(String, Int64).new(initial_capacity: @terms.size)
      starts = @term_posting_starts.to_unsafe
      @terms.each_with_index do |t, i|
        df_map[t] = (starts[i + 1] - starts[i]).to_i64
      end
      CorpusStats.new(@doc_count, avg_doc_length, df_map)
    end

    # Deterministic binary serialization with trailing IEEE CRC32 checksum.
    def write_to(io : IO) : Nil
      io.write(to_bytes)
    end

    # Direct pointer-buffered serialization (zero IO::Memory copy, fast inline varint).
    def to_bytes : Bytes
      est = 64 + @doc_ids.size * 4 + @terms.size * 12 + @posting_doc_ids.size * 5 + @posting_positions.size * 2
      cap = Math.max(256, est)
      buf = Pointer(UInt8).malloc(cap)
      pos = 0

      # Header (QFTS v2; backward-compatible with v1 reader)
      has_custom_sw = @analyzer.remove_stopwords? && !@analyzer.stopwords.same?(Analyzer::DEFAULT_STOPWORDS) && @analyzer.stopwords != Analyzer::DEFAULT_STOPWORDS
      buf.copy_from(MAGIC.to_unsafe, 4); pos += 4
      pos = write_le16(buf, pos, VERSION)
      flags = @has_positions ? FLAG_POSITIONS : 0_u16
      flags |= FLAG_CUSTOM_STOPWORDS if has_custom_sw
      pos = write_le16(buf, pos, flags)
      pos = write_le64(buf, pos, @doc_count.unsafe_as(UInt64))
      pos = write_le64(buf, pos, @total_doc_length.unsafe_as(UInt64))
      pos = write_le64(buf, pos, @k1.unsafe_as(UInt64))
      pos = write_le64(buf, pos, @b.unsafe_as(UInt64))

      aflags = 0_u8
      aflags |= ANALYZER_STOP if @analyzer.remove_stopwords?
      aflags |= ANALYZER_STEM if @analyzer.stem?
      buf[pos] = aflags; pos += 1
      buf[pos] = @analyzer.min_token_length.clamp(0, 255).to_u8; pos += 1

      if has_custom_sw
        sw_sorted = @analyzer.stopwords.to_a.sort!
        sw_bytes = sw_sorted.sum { |w| w.bytesize + 5 } + 10
        buf, cap = ensure_cap(buf, cap, pos + sw_bytes)
        pos = write_uvarint_ptr(buf, pos, sw_sorted.size.to_u64)
        sw_sorted.each do |w|
          wlen = w.bytesize
          pos = write_uvarint_ptr(buf, pos, wlen.to_u64)
          if wlen > 0
            (buf + pos).copy_from(w.to_unsafe, wlen)
            pos += wlen
          end
        end
      end

      # Document table
      doc_n = @doc_ids.size
      buf, cap = ensure_cap(buf, cap, pos + 16 + doc_n * 20)
      pos = write_le32(buf, pos, doc_n.to_u32)
      if doc_n > 0
        dids = @doc_ids.to_unsafe
        dlens = @doc_lengths.to_unsafe
        prev_id = dids[0]
        pos = write_le64(buf, pos, prev_id.unsafe_as(UInt64))
        pos = write_uvarint_ptr(buf, pos, dlens[0].to_u64)
        i = 1
        while i < doc_n
          did = dids[i]
          delta_u = did.unsafe_as(UInt64) &- prev_id.unsafe_as(UInt64)
          pos = write_uvarint_ptr(buf, pos, delta_u)
          pos = write_uvarint_ptr(buf, pos, dlens[i].to_u64)
          prev_id = did
          i += 1
        end
      end

      # Sorted term dictionary + delta-compressed posting lists
      term_n = @terms.size
      buf, cap = ensure_cap(buf, cap, pos + 8)
      pos = write_le32(buf, pos, term_n.to_u32)

      tstarts = @term_posting_starts.to_unsafe
      p_dids = @posting_doc_ids.to_unsafe
      p_tfs = @posting_tfs.to_unsafe
      p_pstarts = @posting_pos_starts.to_unsafe
      p_pos = @posting_positions.to_unsafe
      has_pos = @has_positions

      ti = 0
      while ti < term_n
        term = @terms.to_unsafe[ti]
        tlen = term.bytesize
        s = tstarts[ti]
        e = tstarts[ti + 1]
        pcount = e - s

        # Upper-bound needed space for this term: term bytes + header + worst-case varints
        pos_count = has_pos && pcount > 0 ? (p_pstarts[e] - p_pstarts[s]) : 0
        needed = tlen + 32 + pcount * 24 + pos_count * 6
        buf, cap = ensure_cap(buf, cap, pos + needed)

        pos = write_uvarint_ptr(buf, pos, tlen.to_u64)
        if tlen > 0
          (buf + pos).copy_from(term.to_unsafe, tlen)
          pos += tlen
        end

        pos = write_uvarint_ptr(buf, pos, pcount.to_u64)
        if pcount > 0
          first_did = p_dids[s]
          pos = write_le64(buf, pos, first_did.unsafe_as(UInt64))
          pos = write_uvarint_ptr(buf, pos, p_tfs[s].to_u64)
          if has_pos
            ps = p_pstarts[s]
            pe = p_pstarts[s + 1]
            pc = pe - ps
            pos = write_uvarint_ptr(buf, pos, pc.to_u64)
            prev_p = 0
            k = ps
            while k < pe
              cur_p = p_pos[k]
              pos = write_uvarint_ptr(buf, pos, (cur_p - prev_p).to_u64)
              prev_p = cur_p
              k += 1
            end
          end

          prev_did = first_did
          pi = s + 1
          if has_pos
            while pi < e
              did = p_dids[pi]
              delta_u = did.unsafe_as(UInt64) &- prev_did.unsafe_as(UInt64)
              tf_i = p_tfs[pi]
              ps = p_pstarts[pi]
              pe = p_pstarts[pi + 1]
              pc = pe - ps
              if pc == 1
                p0 = p_pos[ps]
                if delta_u < 0x80_u64 && tf_i < 0x80 && p0 >= 0 && p0 < 0x80
                  buf[pos] = delta_u.to_u8
                  buf[pos + 1] = tf_i.to_u8
                  buf[pos + 2] = 1_u8
                  buf[pos + 3] = p0.to_u8
                  pos += 4
                else
                  pos = write_uvarint_ptr(buf, pos, delta_u)
                  pos = write_uvarint_ptr(buf, pos, tf_i.to_u64)
                  buf[pos] = 1_u8
                  pos += 1
                  pos = write_uvarint_ptr(buf, pos, p0.to_u64)
                end
              else
                pos = write_uvarint_ptr(buf, pos, delta_u)
                pos = write_uvarint_ptr(buf, pos, tf_i.to_u64)
                pos = write_uvarint_ptr(buf, pos, pc.to_u64)
                prev_p = 0
                k = ps
                while k < pe
                  cur_p = p_pos[k]
                  pos = write_uvarint_ptr(buf, pos, (cur_p - prev_p).to_u64)
                  prev_p = cur_p
                  k += 1
                end
              end
              prev_did = did
              pi += 1
            end
          else
            while pi < e
              did = p_dids[pi]
              delta_u = did.unsafe_as(UInt64) &- prev_did.unsafe_as(UInt64)
              tf_i = p_tfs[pi]
              if delta_u < 0x80_u64 && tf_i < 0x80
                buf[pos] = delta_u.to_u8
                buf[pos + 1] = tf_i.to_u8
                pos += 2
              else
                pos = write_uvarint_ptr(buf, pos, delta_u)
                pos = write_uvarint_ptr(buf, pos, tf_i.to_u64)
              end
              prev_did = did
              pi += 1
            end
          end
        end

        ti += 1
      end

      buf, cap = ensure_cap(buf, cap, pos + 4)
      crc = Digest::CRC32.checksum(Slice.new(buf, pos))
      pos = write_le32(buf, pos, crc)
      Slice.new(buf, pos)
    end

    # Deserializes an `InvertedIndexSegment` from raw `bytes` after verifying
    # the trailing IEEE CRC32 checksum and validating header/table bounds.
    #
    # Supports both v2 (with custom stop-word persistence) and legacy v1 segments.
    # Raises `Fulltext::Error` on truncation, invalid magic, unsupported version,
    # CRC32 mismatch, or corrupted counts.
    def self.from_bytes(bytes : Bytes) : InvertedIndexSegment
      raise Error.new("InvertedIndexSegment data too short (#{bytes.size} bytes)") if bytes.size < 8
      body_len = bytes.size - 4
      ptr = bytes.to_unsafe
      stored_crc = read_le32(ptr, body_len)
      actual_crc = Digest::CRC32.checksum(Slice.new(ptr, body_len))
      raise Error.new("InvertedIndexSegment CRC32 mismatch") unless stored_crc == actual_crc
      parse_body_ptr(ptr, body_len)
    end

    # Reads all remaining bytes from `io` and deserializes an `InvertedIndexSegment`
    # via `.from_bytes`. Raises `Fulltext::Error` on invalid or corrupted data.
    def self.read_from(io : IO) : InvertedIndexSegment
      raw = io.getb_to_end
      from_bytes(raw)
    end

    # Serializes this segment via `#to_bytes` and writes it to `path`.
    def write_file(path : String) : Nil
      File.write(path, to_bytes)
    end

    # Reads a serialized segment file from `path` and deserializes it via `.from_bytes`.
    # Raises `Fulltext::Error` on invalid or corrupted data.
    def self.from_file(path : String) : InvertedIndexSegment
      from_bytes(File.read(path).to_slice)
    end

    private def self.parse_body_ptr(ptr : Pointer(UInt8), len : Int32) : InvertedIndexSegment
      raise Error.new("InvertedIndexSegment header truncated") if len < 42
      unless ptr[0] == 81_u8 && ptr[1] == 70_u8 && ptr[2] == 84_u8 && ptr[3] == 83_u8
        raise Error.new("Invalid InvertedIndexSegment magic header")
      end

      pos = 4
      version = read_le16(ptr, pos); pos += 2
      unless version == VERSION_V1 || version == VERSION
        raise Error.new("Unsupported InvertedIndexSegment version #{version}")
      end

      flags = read_le16(ptr, pos); pos += 2
      has_positions = (flags & FLAG_POSITIONS) != 0_u16
      has_custom_sw = version >= VERSION && (flags & FLAG_CUSTOM_STOPWORDS) != 0_u16

      _doc_count = read_le64(ptr, pos).unsafe_as(Int64); pos += 8
      total_doc_length = read_le64(ptr, pos).unsafe_as(Int64); pos += 8
      k1 = read_le64(ptr, pos).unsafe_as(Float64); pos += 8
      b = read_le64(ptr, pos).unsafe_as(Float64); pos += 8

      raise Error.new("Unexpected EOF reading analyzer flags") if pos + 2 > len
      aflags = ptr[pos]; pos += 1
      min_tok = ptr[pos].to_i32; pos += 1

      stopwords = Analyzer::DEFAULT_STOPWORDS
      if has_custom_sw
        sw_count_u, pos = read_uvarint_ptr(ptr, pos, len)
        rem_sw = (len - pos).to_u64
        raise Error.new("Corrupted segment: stopword count #{sw_count_u} exceeds remaining bytes") if sw_count_u > rem_sw
        sw_count = sw_count_u.to_i32
        custom_sw = Set(String).new(initial_capacity: sw_count)
        sw_count.times do
          wlen_u, pos = read_uvarint_ptr(ptr, pos, len)
          raise Error.new("Corrupted segment: stopword length exceeds remaining bytes") if wlen_u > (len - pos).to_u64
          wlen = wlen_u.to_i32
          custom_sw << (wlen > 0 ? String.new(Slice.new(ptr + pos, wlen)) : "")
          pos += wlen
        end
        stopwords = custom_sw
      end

      analyzer = Analyzer.new(
        remove_stopwords: (aflags & ANALYZER_STOP) != 0_u8,
        stem: (aflags & ANALYZER_STEM) != 0_u8,
        stopwords: stopwords,
        min_token_length: min_tok,
      )

      raise Error.new("Unexpected EOF reading document table") if pos + 4 > len
      doc_table_count_u = read_le32(ptr, pos); pos += 4
      if doc_table_count_u > 0_u32
        min_doc_bytes = 9_u64 + (doc_table_count_u.to_u64 - 1_u64) * 2_u64
        if min_doc_bytes > (len - pos).to_u64
          raise Error.new("Corrupted segment: doc_table_count #{doc_table_count_u} exceeds remaining bytes")
        end
      end
      doc_table_count = doc_table_count_u.to_i32
      doc_ids = Array(Int64).new(doc_table_count)
      doc_lengths = Array(Int32).new(doc_table_count)
      if doc_table_count > 0
        raise Error.new("Unexpected EOF reading first doc_id") if pos + 8 > len
        first_id = read_le64(ptr, pos).unsafe_as(Int64); pos += 8
        first_len, pos = read_uvarint_ptr(ptr, pos, len)
        doc_ids << first_id
        doc_lengths << first_len.to_i32
        prev_id = first_id
        i = 1
        while i < doc_table_count
          if pos + 2 <= len
            b0 = ptr[pos]
            b1 = ptr[pos + 1]
            if ((b0 | b1) & 0x80_u8) == 0_u8
              did = (prev_id.unsafe_as(UInt64) &+ b0.to_u64).unsafe_as(Int64)
              doc_ids << did
              doc_lengths << b1.to_i32
              prev_id = did
              pos += 2
              i += 1
              next
            end
          end
          delta, pos = read_uvarint_ptr(ptr, pos, len)
          dlen, pos = read_uvarint_ptr(ptr, pos, len)
          did = (prev_id.unsafe_as(UInt64) &+ delta).unsafe_as(Int64)
          doc_ids << did
          doc_lengths << dlen.to_i32
          prev_id = did
          i += 1
        end
      end

      raise Error.new("Unexpected EOF reading term count") if pos + 4 > len
      term_count_u = read_le32(ptr, pos); pos += 4
      if term_count_u.to_u64 * 2_u64 > (len - pos).to_u64
        raise Error.new("Corrupted segment: term_count #{term_count_u} exceeds remaining bytes")
      end
      term_count = term_count_u.to_i32
      terms = Array(String).new(term_count)
      term_posting_starts = Array(Int32).new(term_count + 1)

      est_postings = Math.max(16, (len - pos) // 4)
      posting_doc_ids = Array(Int64).new(est_postings)
      posting_tfs = Array(Int32).new(est_postings)
      posting_pos_starts = has_positions ? Array(Int32).new(est_postings + 1) : [] of Int32
      posting_positions = has_positions ? Array(Int32).new(est_postings) : [] of Int32

      ti = 0
      while ti < term_count
        tlen_u, pos = read_uvarint_ptr(ptr, pos, len)
        raise Error.new("Unexpected EOF reading term bytes") if tlen_u > (len - pos).to_u64
        tlen = tlen_u.to_i32
        terms << (tlen > 0 ? String.new(Slice.new(ptr + pos, tlen)) : "")
        pos += tlen

        term_posting_starts << posting_doc_ids.size
        pcount_u, pos = read_uvarint_ptr(ptr, pos, len)
        if pcount_u > 0_u64
          min_p_bytes = 9_u64 + (pcount_u - 1_u64) * 2_u64
          if min_p_bytes > (len - pos).to_u64
            raise Error.new("Corrupted segment: posting count #{pcount_u} exceeds remaining bytes")
          end
        end
        pcount = pcount_u.to_i32

        if pcount > 0
          raise Error.new("Unexpected EOF reading first posting doc_id") if pos + 8 > len
          did = read_le64(ptr, pos).unsafe_as(Int64); pos += 8
          tf_u, pos = read_uvarint_ptr(ptr, pos, len)
          posting_doc_ids << did
          posting_tfs << tf_u.to_i32
          if has_positions
            posting_pos_starts << posting_positions.size
            pc_u, pos = read_uvarint_ptr(ptr, pos, len)
            raise Error.new("Corrupted segment: position count #{pc_u} exceeds remaining bytes") if pc_u > (len - pos).to_u64
            pc = pc_u.to_i32
            prev_p = 0
            k = 0
            while k < pc
              pdelta, pos = read_uvarint_ptr(ptr, pos, len)
              cur_p = prev_p + pdelta.to_i32
              posting_positions << cur_p
              prev_p = cur_p
              k += 1
            end
          end

          prev_did = did
          pi = 1
          if has_positions
            while pi < pcount
              if pos + 4 <= len
                b0 = ptr[pos]
                b1 = ptr[pos + 1]
                b2 = ptr[pos + 2]
                b3 = ptr[pos + 3]
                if ((b0 | b1 | b3) & 0x80_u8) == 0_u8 && b2 == 1_u8
                  did = (prev_did.unsafe_as(UInt64) &+ b0.to_u64).unsafe_as(Int64)
                  posting_doc_ids << did
                  posting_tfs << b1.to_i32
                  posting_pos_starts << posting_positions.size
                  posting_positions << b3.to_i32
                  prev_did = did
                  pos += 4
                  pi += 1
                  next
                end
              end
              ddelta, pos = read_uvarint_ptr(ptr, pos, len)
              tf_u, pos = read_uvarint_ptr(ptr, pos, len)
              did = (prev_did.unsafe_as(UInt64) &+ ddelta).unsafe_as(Int64)
              posting_doc_ids << did
              posting_tfs << tf_u.to_i32
              posting_pos_starts << posting_positions.size
              pc_u, pos = read_uvarint_ptr(ptr, pos, len)
              raise Error.new("Corrupted segment: position count #{pc_u} exceeds remaining bytes") if pc_u > (len - pos).to_u64
              pc = pc_u.to_i32
              if pc == 1
                p0, pos = read_uvarint_ptr(ptr, pos, len)
                posting_positions << p0.to_i32
              else
                prev_p = 0
                k = 0
                while k < pc
                  pdelta, pos = read_uvarint_ptr(ptr, pos, len)
                  cur_p = prev_p + pdelta.to_i32
                  posting_positions << cur_p
                  prev_p = cur_p
                  k += 1
                end
              end
              prev_did = did
              pi += 1
            end
          else
            while pi < pcount
              if pos + 2 <= len
                b0 = ptr[pos]
                b1 = ptr[pos + 1]
                if ((b0 | b1) & 0x80_u8) == 0_u8
                  did = (prev_did.unsafe_as(UInt64) &+ b0.to_u64).unsafe_as(Int64)
                  posting_doc_ids << did
                  posting_tfs << b1.to_i32
                  prev_did = did
                  pos += 2
                  pi += 1
                  next
                end
              end
              ddelta, pos = read_uvarint_ptr(ptr, pos, len)
              tf_u, pos = read_uvarint_ptr(ptr, pos, len)
              did = (prev_did.unsafe_as(UInt64) &+ ddelta).unsafe_as(Int64)
              posting_doc_ids << did
              posting_tfs << tf_u.to_i32
              prev_did = did
              pi += 1
            end
          end
        end

        ti += 1
      end
      term_posting_starts << posting_doc_ids.size
      posting_pos_starts << posting_positions.size if has_positions

      from_flat(
        terms,
        term_posting_starts,
        posting_doc_ids,
        posting_tfs,
        posting_pos_starts,
        posting_positions,
        doc_ids,
        doc_lengths,
        total_doc_length,
        analyzer: analyzer,
        k1: k1,
        b: b,
        has_positions: has_positions,
      )
    end

    private def intersect_term_indices(term_indices : Array(Int32)) : Array(Int64)
      return [] of Int64 if term_indices.empty?
      sorted_tids = term_indices.sort_by { |ti| @term_posting_starts[ti + 1] - @term_posting_starts[ti] }
      ti0 = sorted_tids[0]
      s0 = @term_posting_starts[ti0]
      e0 = @term_posting_starts[ti0 + 1]
      acc = Array(Int64).new(e0 - s0) { |k| @posting_doc_ids[s0 + k] }

      p_dids = @posting_doc_ids.to_unsafe
      li = 1
      while li < sorted_tids.size && !acc.empty?
        tii = sorted_tids[li]
        si = @term_posting_starts[tii]
        ei = @term_posting_starts[tii + 1]
        next_acc = Array(Int64).new(Math.min(acc.size, ei - si))
        i = 0
        j = si
        aptr = acc.to_unsafe
        alen = acc.size
        while i < alen && j < ei
          a = aptr[i]
          b = p_dids[j]
          if a == b
            next_acc << a
            i += 1
            j += 1
          elsif a < b
            i += 1
          else
            j += 1
          end
        end
        acc = next_acc
        li += 1
      end
      acc
    end

    @[AlwaysInline]
    private def find_posting_index(s : Int32, e : Int32, doc_id : Int64) : Int32
      dids = @posting_doc_ids.to_unsafe
      lo = s
      hi = e - 1
      while lo <= hi
        mid = lo + ((hi - lo) >> 1)
        v = dids[mid]
        if v == doc_id
          return mid
        elsif v < doc_id
          lo = mid + 1
        else
          hi = mid - 1
        end
      end
      -1
    end

    @[AlwaysInline]
    private def has_position_in_range?(ps : Int32, pe : Int32, target : Int32) : Bool
      pptr = @posting_positions.to_unsafe
      lo = ps
      hi = pe - 1
      while lo <= hi
        mid = lo + ((hi - lo) >> 1)
        v = pptr[mid]
        if v == target
          return true
        elsif v < target
          lo = mid + 1
        else
          hi = mid - 1
        end
      end
      false
    end

    private def search_disjunctive(
      terms : Array(String),
      limit : Int32,
      corpus_stats : CorpusStats?,
    ) : Array({Int64, Float64})
      scores = {} of Int64 => Float64
      n = corpus_stats ? corpus_stats.doc_count : @doc_count
      avgdl = corpus_stats ? corpus_stats.avgdl : avg_doc_length

      terms.each do |term|
        ti = lookup_term_index(term)
        next unless ti
        s = @term_posting_starts[ti]
        e = @term_posting_starts[ti + 1]
        df = corpus_stats ? (corpus_stats.df[term]? || (e - s).to_i64) : (e - s).to_i64
        idf = compute_idf(n, df)
        i = s
        while i < e
          did = @posting_doc_ids[i]
          dl = doc_length(did) || 0
          term_score = idf * compute_tf_component(@posting_tfs[i], dl, avgdl)
          scores[did] = (scores[did]? || 0.0) + term_score
          i += 1
        end
      end

      return [] of {Int64, Float64} if scores.empty?
      scored = Array({Int64, Float64}).new(scores.size)
      scores.each { |did, sc| scored << {did, sc} }
      rank_and_limit(scored, limit)
    end

    private def search_conjunctive(
      terms : Array(String),
      limit : Int32,
      corpus_stats : CorpusStats?,
    ) : Array({Int64, Float64})
      term_indices = Array(Int32).new(terms.size)
      terms.each do |t|
        ti = lookup_term_index(t)
        return [] of {Int64, Float64} unless ti
        term_indices << ti
      end

      cand_ids = intersect_term_indices(term_indices)
      return [] of {Int64, Float64} if cand_ids.empty?

      n = corpus_stats ? corpus_stats.doc_count : @doc_count
      avgdl = corpus_stats ? corpus_stats.avgdl : avg_doc_length
      idfs = Array(Float64).new(term_indices.size) do |i|
        ti = term_indices[i]
        df = corpus_stats ? (corpus_stats.df[terms[i]]? || (@term_posting_starts[ti + 1] - @term_posting_starts[ti]).to_i64) : (@term_posting_starts[ti + 1] - @term_posting_starts[ti]).to_i64
        compute_idf(n, df)
      end
      scored = Array({Int64, Float64}).new(cand_ids.size)
      cand_ids.each do |did|
        scored << {did, bm25_doc_score_indexed(did, term_indices, idfs, avgdl)}
      end
      rank_and_limit(scored, limit)
    end

    private def bm25_doc_score_indexed(
      doc_id : Int64,
      term_indices : Array(Int32),
      idfs : Array(Float64),
      avgdl : Float64,
    ) : Float64
      dl = doc_length(doc_id) || 0
      dl_norm = avgdl > 0.0 ? (1.0 - @b + @b * (dl.to_f64 / avgdl)) : 1.0
      k1_dl = @k1 * dl_norm
      k1_plus_1 = @k1 + 1.0
      total = 0.0
      i = 0
      while i < term_indices.size
        ti = term_indices[i]
        pi = find_posting_index(@term_posting_starts[ti], @term_posting_starts[ti + 1], doc_id)
        if pi >= 0
          tf = @posting_tfs[pi].to_f64
          total += idfs[i] * (tf * k1_plus_1) / (tf + k1_dl)
        end
        i += 1
      end
      total
    end

    @[AlwaysInline]
    private def compute_idf(n : Int64, df : Int64) : Float64
      Math.log(1.0 + (n - df + 0.5) / (df + 0.5))
    end

    @[AlwaysInline]
    private def compute_tf_component(tf : Int32, doc_len : Int32, avgdl : Float64) : Float64
      dl_norm = avgdl > 0.0 ? (1.0 - @b + @b * (doc_len.to_f64 / avgdl)) : 1.0
      (tf.to_f64 * (@k1 + 1.0)) / (tf.to_f64 + @k1 * dl_norm)
    end

    private def rank_and_limit(scored : Array({Int64, Float64}), limit : Int32) : Array({Int64, Float64})
      scored.sort! do |a, b|
        cmp = b[1] <=> a[1]
        cmp != 0 ? cmp : (a[0] <=> b[0])
      end
      scored.size > limit ? scored[0, limit] : scored
    end

    @[AlwaysInline]
    private def ensure_cap(buf : Pointer(UInt8), cap : Int32, needed : Int32) : {Pointer(UInt8), Int32}
      return {buf, cap} if needed <= cap
      new_cap = cap * 2
      while new_cap < needed
        new_cap *= 2
      end
      {buf.realloc(new_cap), new_cap}
    end

    @[AlwaysInline]
    private def write_le16(buf : Pointer(UInt8), pos : Int32, v : UInt16) : Int32
      {% if flag?(:big_endian) %}
        IO::ByteFormat::LittleEndian.encode(v, Slice.new(buf + pos, 2))
      {% else %}
        (buf + pos).as(Pointer(UInt16)).value = v
      {% end %}
      pos + 2
    end

    @[AlwaysInline]
    private def write_le32(buf : Pointer(UInt8), pos : Int32, v : UInt32) : Int32
      {% if flag?(:big_endian) %}
        IO::ByteFormat::LittleEndian.encode(v, Slice.new(buf + pos, 4))
      {% else %}
        (buf + pos).as(Pointer(UInt32)).value = v
      {% end %}
      pos + 4
    end

    @[AlwaysInline]
    private def write_le64(buf : Pointer(UInt8), pos : Int32, v : UInt64) : Int32
      {% if flag?(:big_endian) %}
        IO::ByteFormat::LittleEndian.encode(v, Slice.new(buf + pos, 8))
      {% else %}
        (buf + pos).as(Pointer(UInt64)).value = v
      {% end %}
      pos + 8
    end

    @[AlwaysInline]
    private def write_uvarint_ptr(buf : Pointer(UInt8), pos : Int32, v : UInt64) : Int32
      if v < 0x80_u64
        buf[pos] = v.to_u8
        return pos + 1
      end
      n = v
      while n >= 0x80_u64
        buf[pos] = ((n & 0x7F_u64) | 0x80_u64).to_u8
        pos += 1
        n >>= 7
      end
      buf[pos] = n.to_u8
      pos + 1
    end

    @[AlwaysInline]
    private def self.read_le16(ptr : Pointer(UInt8), pos : Int32) : UInt16
      {% if flag?(:big_endian) %}
        IO::ByteFormat::LittleEndian.decode(UInt16, Slice.new(ptr + pos, 2))
      {% else %}
        (ptr + pos).as(Pointer(UInt16)).value
      {% end %}
    end

    @[AlwaysInline]
    private def self.read_le32(ptr : Pointer(UInt8), pos : Int32) : UInt32
      {% if flag?(:big_endian) %}
        IO::ByteFormat::LittleEndian.decode(UInt32, Slice.new(ptr + pos, 4))
      {% else %}
        (ptr + pos).as(Pointer(UInt32)).value
      {% end %}
    end

    @[AlwaysInline]
    private def self.read_le64(ptr : Pointer(UInt8), pos : Int32) : UInt64
      {% if flag?(:big_endian) %}
        IO::ByteFormat::LittleEndian.decode(UInt64, Slice.new(ptr + pos, 8))
      {% else %}
        (ptr + pos).as(Pointer(UInt64)).value
      {% end %}
    end

    @[AlwaysInline]
    private def self.read_uvarint_ptr(ptr : Pointer(UInt8), pos : Int32, len : Int32) : {UInt64, Int32}
      raise Error.new("Unexpected EOF in segment varint") if pos >= len
      b0 = ptr[pos]
      pos += 1
      return {b0.to_u64, pos} if b0 < 0x80_u8

      res = (b0 & 0x7F_u8).to_u64
      shift = 7
      loop do
        raise Error.new("Unexpected EOF in segment varint") if pos >= len
        b = ptr[pos]
        pos += 1
        res |= ((b & 0x7F_u8).to_u64 << shift)
        return {res, pos} if b < 0x80_u8
        shift += 7
        raise Error.new("Segment varint overflow") if shift >= 64
      end
    end
  end

  # Shorthand alias for `InvertedIndexSegment`.
  alias Segment = InvertedIndexSegment
end
