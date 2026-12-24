require "sync"
require "./errors"
require "./analyzer"
require "./segment"
require "./query"

module Fulltext
  # Single document entry inside a term's posting list returned by `InvertedIndex#postings_for`.
  struct Posting
    # Term frequency (number of occurrences of the term in the document).
    getter tf : Int32

    # Zero-based original token positions of the term in the document.
    getter positions : Array(Int32)

    # Creates a `Posting` with term frequency `tf` and token `positions`.
    def initialize(@tf : Int32, @positions : Array(Int32))
    end
  end

  # Thread-safe (`Sync::Mutex`) in-memory positional inverted index with Okapi
  # BM25 ranking, exact WAND (Weak-AND) top-k pruning, incremental
  # add/update/delete support, tombstone compaction, exact and sloppy phrase
  # search, prefix search, Lucene-style structured queries, snippet highlighting,
  # and optional stored document fields.
  #
  # ```
  # index = Fulltext::InvertedIndex.new
  # index.add_document(1_i64, "Crystal streaming search engine", fields: {"title" => "Doc 1"})
  # index.add_document(2_i64, "Distributed columnar storage engine", fields: {"title" => "Doc 2"})
  #
  # index.search("streaming search", limit: 5).first[0]    # => 1_i64
  # index.search_phrase("columnar storage").first[0]       # => 2_i64
  # index.search_query("crytsal~1 AND -columnar").first[0] # => 1_i64
  # index.stored_field(1_i64, "title")                     # => "Doc 1"
  # ```
  class InvertedIndex
    # Compact cache-contiguous posting list for a single term.
    # `idocs` is strictly ascending because internal doc IDs increase monotonically.
    # When `tf == 1` (the common case), `pos_or_off` stores the single position
    # directly without touching `extra_positions`.
    private class TermPostingList
      INITIAL_CAP = 16

      getter idocs_ptr : Pointer(Int32)
      getter tfs_ptr : Pointer(Int32)
      getter pos_ptr : Pointer(Int32)
      getter len : Int32 = 0
      getter extra_positions : Array(Int32)
      property live_count : Int32 = 0
      getter total_positions : Int32 = 0
      property max_tf : Int32 = 0
      property min_dl : Int32 = Int32::MAX

      @cap : Int32 = INITIAL_CAP

      def initialize
        @idocs_ptr = Pointer(Int32).malloc(INITIAL_CAP)
        @tfs_ptr = Pointer(Int32).malloc(INITIAL_CAP)
        @pos_ptr = Pointer(Int32).malloc(INITIAL_CAP)
        @extra_positions = [] of Int32
      end

      @[AlwaysInline]
      def append_one(idoc : Int32, pos : Int32, doc_len : Int32) : Nil
        grow if @len == @cap
        idx = @len
        @idocs_ptr[idx] = idoc
        @tfs_ptr[idx] = 1
        @pos_ptr[idx] = pos
        @len = idx + 1
        @live_count += 1
        @total_positions += 1
        @max_tf = 1 if @max_tf < 1
        @min_dl = doc_len if doc_len < @min_dl
      end

      @[AlwaysInline]
      def begin_multi(idoc : Int32, tf : Int32, doc_len : Int32) : Nil
        grow if @len == @cap
        idx = @len
        @idocs_ptr[idx] = idoc
        @tfs_ptr[idx] = tf
        @pos_ptr[idx] = @extra_positions.size
        @len = idx + 1
        @live_count += 1
        @total_positions += tf
        @max_tf = tf if tf > @max_tf
        @min_dl = doc_len if doc_len < @min_dl
      end

      @[AlwaysInline]
      def push_pos(pos : Int32) : Nil
        @extra_positions << pos
      end

      @[NoInline]
      private def grow : Nil
        new_cap = @cap << 1
        @idocs_ptr = @idocs_ptr.realloc(new_cap)
        @tfs_ptr = @tfs_ptr.realloc(new_cap)
        @pos_ptr = @pos_ptr.realloc(new_cap)
        @cap = new_cap
      end

      @[AlwaysInline]
      def find_idoc_index(idoc : Int32) : Int32
        ptr = @idocs_ptr
        lo = 0
        hi = @len - 1
        while lo <= hi
          mid = lo + ((hi - lo) >> 1)
          v = ptr[mid]
          if v == idoc
            return mid
          elsif v < idoc
            lo = mid + 1
          else
            hi = mid - 1
          end
        end
        -1
      end

      @[AlwaysInline]
      def has_position_at?(posting_idx : Int32, target : Int32) : Bool
        tf = @tfs_ptr[posting_idx]
        if tf == 1
          return @pos_ptr[posting_idx] == target
        end
        ps = @pos_ptr[posting_idx]
        pptr = @extra_positions.to_unsafe
        lo = ps
        hi = ps + tf - 1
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
    end

    # Fast Fibonacci-hashed open-addressing Int64 -> Int32 map (avoids SipHash).
    private class DocIdMap
      EMPTY_VAL = -1
      TOMB_VAL  = -2

      @keys : Array(Int64)
      @vals : Array(Int32)
      @mask : Int32
      @size : Int32 = 0
      @used : Int32 = 0

      def initialize(initial_cap : Int32 = 512)
        cap = 16
        while cap < initial_cap
          cap <<= 1
        end
        @keys = Array(Int64).new(cap, 0_i64)
        @vals = Array(Int32).new(cap, EMPTY_VAL)
        @mask = cap - 1
      end

      @[AlwaysInline]
      def []?(key : Int64) : Int32?
        kptr = @keys.to_unsafe
        vptr = @vals.to_unsafe
        mask = @mask
        slot = hash_i64(key, mask)
        loop do
          v = vptr[slot]
          return nil if v == EMPTY_VAL
          return v if v >= 0 && kptr[slot] == key
          slot = (slot + 1) & mask
        end
      end

      @[AlwaysInline]
      def has_key?(key : Int64) : Bool
        !self[key]?.nil?
      end

      @[AlwaysInline]
      def []=(key : Int64, val : Int32) : Nil
        rehash(@vals.size << 1) if (@used + 1) * 10 >= @vals.size * 6
        kptr = @keys.to_unsafe
        vptr = @vals.to_unsafe
        mask = @mask
        slot = hash_i64(key, mask)
        first_tomb = -1
        loop do
          v = vptr[slot]
          if v == EMPTY_VAL
            dst = first_tomb >= 0 ? first_tomb : slot
            kptr[dst] = key
            vptr[dst] = val
            @size += 1
            @used += 1 if first_tomb < 0
            return
          elsif v == TOMB_VAL
            first_tomb = slot if first_tomb < 0
          elsif kptr[slot] == key
            vptr[slot] = val
            return
          end
          slot = (slot + 1) & mask
        end
      end

      def delete(key : Int64) : Int32?
        kptr = @keys.to_unsafe
        vptr = @vals.to_unsafe
        mask = @mask
        slot = hash_i64(key, mask)
        loop do
          v = vptr[slot]
          return nil if v == EMPTY_VAL
          if v >= 0 && kptr[slot] == key
            vptr[slot] = TOMB_VAL
            @size -= 1
            return v
          end
          slot = (slot + 1) & mask
        end
      end

      @[AlwaysInline]
      private def hash_i64(key : Int64, mask : Int32) : Int32
        h = key.unsafe_as(UInt64) &* 0x9e3779b97f4a7c15_u64
        ((h ^ (h >> 32)) & mask.to_u64).to_i32
      end

      private def rehash(new_cap : Int32) : Nil
        old_k = @keys
        old_v = @vals
        @keys = Array(Int64).new(new_cap, 0_i64)
        @vals = Array(Int32).new(new_cap, EMPTY_VAL)
        @mask = new_cap - 1
        @used = 0
        kptr = @keys.to_unsafe
        vptr = @vals.to_unsafe
        mask = @mask
        n = old_v.size
        i = 0
        while i < n
          v = old_v.to_unsafe[i]
          if v >= 0
            k = old_k.to_unsafe[i]
            slot = hash_i64(k, mask)
            while vptr[slot] != EMPTY_VAL
              slot = (slot + 1) & mask
            end
            kptr[slot] = k
            vptr[slot] = v
            @used += 1
          end
          i += 1
        end
      end
    end

    # :nodoc:
    RAW_CACHE_MAX_ENTRIES = 8192

    # Text `Analyzer` applied when indexing documents and parsing search queries.
    getter analyzer : Analyzer

    # Okapi BM25 term-frequency saturation parameter `k1` (default: `1.2`).
    getter k1 : Float64

    # Okapi BM25 document-length normalization parameter `b` (default: `0.75`).
    getter b : Float64

    # Optional maximum number of distinct active terms allowed in the dictionary.
    getter max_terms : Int64?

    # Optional maximum number of live documents allowed in the index.
    getter max_docs : Int64?

    @mutex = Sync::Mutex.new(:reentrant)

    # Zero-allocation Bytes -> term_id open-addressing dictionary
    @terms : Array(String)
    @term_lists : Array(TermPostingList)
    @term_active : Array(Bool)
    @term_hashes : Array(UInt64)
    @term_buckets : Array(Int32)
    @term_mask : Int32
    @active_term_count : Int32 = 0

    # Bounded raw-lowercase-token -> (term_id | -2 stopword) cache to skip
    # repeated stop-word filtering & stemming on recurring vocabulary.
    @raw_cache_keys : Array(Bytes)
    @raw_cache_tids : Array(Int32)
    @raw_cache_hashes : Array(UInt64)
    @raw_cache_buckets : Array(Int32)
    @raw_cache_mask : Int32

    # Dense internal doc storage (idoc = 0, 1, 2, ...)
    @doc_id_to_idoc : DocIdMap
    @idoc_to_doc_id : Array(Int64)
    @idoc_lengths : Array(Int32)
    @idoc_deleted : Array(Bool)
    @idoc_term_starts : Array(Int32)
    @idoc_term_counts : Array(Int32)
    @doc_term_pool : Array(Int32)
    @live_doc_count : Int32 = 0
    @has_deletions : Bool = false
    @docs_sorted : Bool = true
    @last_doc_id : Int64 = Int64::MIN
    @max_doc_id : Int64 = Int64::MIN

    @stored_fields : Hash(Int64, Hash(String, String))
    @total_doc_length : Int64 = 0_i64
    @dropped_terms_count : Int64 = 0_i64
    @dropped_docs_count : Int64 = 0_i64

    # Reusable zero-alloc scratch buffers for add_document
    @add_term_epoch : Array(UInt32)
    @add_term_slot : Array(Int32)
    @add_epoch : UInt32 = 0_u32
    @add_unique_tids : Array(Int32)
    @add_tfs : Array(Int32)
    @add_pos_head : Array(Int32)
    @add_pos_tail : Array(Int32)
    @add_tok_pos : Array(Int32)
    @add_tok_next : Array(Int32)

    # Reusable zero-alloc scratch buffers for search
    @score_epoch : Array(UInt32)
    @score_vals : Array(Float64)
    @score_cur_epoch : UInt32 = 0_u32
    @touched_idocs : Array(Int32)
    @top_heap : Array({Int64, Float64})
    @scratch_tids : Array(Int32)
    @scratch_phrase_tids : Array(Int32)
    @scratch_phrase_pos : Array(Int32)
    @wand_cursors : Array(WandCursor)
    @wand_order : Array(Int32)

    # Lazily-maintained lexicographically sorted term IDs for O(log V) prefix search
    @sorted_term_ids : Array(Int32)
    @sorted_terms_dirty : Bool = true
    @max_doc_len : Int32 = 0

    # Cached BM25 length-normalization LUT (invalidated only when avgdl / max_doc_len changes)
    @cached_k1_dl_tbl : Slice(Float64)
    @cached_inv_tf1_tbl : Slice(Float64)
    @cached_dl_avgdl : Float64 = -1.0
    @cached_dl_limit : Int32 = -1

    # Creates a new empty `InvertedIndex`.
    #
    # - `analyzer`: `Analyzer` used for tokenization, stop-word filtering, and stemming.
    # - `k1`: BM25 term-frequency saturation parameter (default: `1.2`).
    # - `b`: BM25 document-length normalization parameter (default: `0.75`).
    # - `max_terms`: optional cap on distinct active terms; excess new terms are
    #   dropped and counted in `#dropped_terms_count`.
    # - `max_docs`: optional cap on live documents; excess inserts are dropped
    #   and counted in `#dropped_docs_count`.
    def initialize(
      @analyzer : Analyzer = Analyzer.new,
      @k1 : Float64 = 1.2,
      @b : Float64 = 0.75,
      @max_terms : Int64? = nil,
      @max_docs : Int64? = nil,
    )
      @terms = Array(String).new(256)
      @term_lists = Array(TermPostingList).new(256)
      @term_active = Array(Bool).new(256)
      @term_hashes = Array(UInt64).new(256)
      @term_buckets = Array(Int32).new(512, 0)
      @term_mask = 511

      @raw_cache_keys = Array(Bytes).new(256)
      @raw_cache_tids = Array(Int32).new(256)
      @raw_cache_hashes = Array(UInt64).new(256)
      @raw_cache_buckets = Array(Int32).new(512, 0)
      @raw_cache_mask = 511

      @doc_id_to_idoc = DocIdMap.new(512)
      @idoc_to_doc_id = Array(Int64).new(512)
      @idoc_lengths = Array(Int32).new(512)
      @idoc_deleted = Array(Bool).new(512)
      @idoc_term_starts = Array(Int32).new(512)
      @idoc_term_counts = Array(Int32).new(512)
      @doc_term_pool = Array(Int32).new(4096)

      @stored_fields = {} of Int64 => Hash(String, String)

      @add_term_epoch = Array(UInt32).new(256)
      @add_term_slot = Array(Int32).new(256)
      @add_unique_tids = Array(Int32).new(64)
      @add_tfs = Array(Int32).new(64)
      @add_pos_head = Array(Int32).new(64)
      @add_pos_tail = Array(Int32).new(64)
      @add_tok_pos = Array(Int32).new(64)
      @add_tok_next = Array(Int32).new(64)

      @score_epoch = Array(UInt32).new(512)
      @score_vals = Array(Float64).new(512)
      @touched_idocs = Array(Int32).new(512)
      @top_heap = Array({Int64, Float64}).new(32)
      @scratch_tids = Array(Int32).new(32)
      @scratch_phrase_tids = Array(Int32).new(16)
      @scratch_phrase_pos = Array(Int32).new(16)
      @wand_cursors = Array(WandCursor).new(16)
      @wand_order = Array(Int32).new(16)
      @sorted_term_ids = Array(Int32).new(256)
      @cached_k1_dl_tbl = Slice(Float64).new(128, 0.0)
      @cached_inv_tf1_tbl = Slice(Float64).new(128, 0.0)
    end

    # Number of new term insertions skipped because `#max_terms` was reached.
    def dropped_terms_count : Int64
      @mutex.synchronize { @dropped_terms_count }
    end

    # Number of new document insertions skipped because `#max_docs` was reached.
    def dropped_docs_count : Int64
      @mutex.synchronize { @dropped_docs_count }
    end

    # Total number of indexed documents.
    def doc_count : Int64
      @mutex.synchronize { @live_doc_count.to_i64 }
    end

    # Average analyzed token length across all indexed documents.
    def avg_doc_length : Float64
      @mutex.synchronize do
        return 0.0 if @live_doc_count == 0
        @total_doc_length.to_f64 / @live_doc_count.to_f64
      end
    end

    # Number of distinct indexed terms in the dictionary.
    def term_count : Int32
      @mutex.synchronize { @active_term_count }
    end

    # Returns the analyzed token length for `doc_id`, or `nil` if absent.
    def doc_length(doc_id : Int64) : Int32?
      @mutex.synchronize do
        if idoc = @doc_id_to_idoc[doc_id]?
          @idoc_lengths[idoc]
        else
          nil
        end
      end
    end

    # Returns `true` if `doc_id` is currently indexed.
    def has_document?(doc_id : Int64) : Bool
      @mutex.synchronize { @doc_id_to_idoc.has_key?(doc_id) }
    end

    # Returns a snapshot of the posting map (`doc_id => Posting`) for an already-analyzed `term`.
    def postings_for(term : String) : Hash(Int64, Posting)?
      @mutex.synchronize do
        tid = lookup_term_id_bytes(term.to_slice)
        return nil if tid < 0
        plist = @term_lists[tid]
        out = Hash(Int64, Posting).new(initial_capacity: plist.live_count)
        idocs = plist.idocs_ptr
        tfs = plist.tfs_ptr
        poff = plist.pos_ptr
        epos = plist.extra_positions.to_unsafe
        del = @idoc_deleted.to_unsafe
        dids = @idoc_to_doc_id.to_unsafe
        n = plist.len
        i = 0
        while i < n
          idoc = idocs[i]
          unless del[idoc]
            tf = tfs[i]
            pos_arr = if tf == 1
                        [poff[i]]
                      else
                        ps = poff[i]
                        Array(Int32).new(tf) { |k| epos[ps + k] }
                      end
            out[dids[idoc]] = Posting.new(tf, pos_arr)
          end
          i += 1
        end
        out
      end
    end

    # Returns optional stored fields associated with `doc_id`, if any.
    def stored_fields(doc_id : Int64) : Hash(String, String)?
      @mutex.synchronize { @stored_fields[doc_id]?.try(&.dup) }
    end

    # Returns a specific stored field value for `doc_id`, or `nil`.
    def stored_field(doc_id : Int64, key : String) : String?
      @mutex.synchronize { @stored_fields[doc_id]?.try(&.[key]?) }
    end

    # Extracts global corpus-wide BM25 statistics (`doc_count`, `avgdl`, `df`).
    def corpus_stats : CorpusStats
      @mutex.synchronize do
        n = @live_doc_count.to_i64
        avg = n > 0 ? @total_doc_length.to_f64 / n.to_f64 : 0.0
        df = Hash(String, Int64).new(initial_capacity: @active_term_count)
        i = 0
        tn = @terms.size
        while i < tn
          if @term_active[i]
            df[@terms[i]] = @term_lists[i].live_count.to_i64
          end
          i += 1
        end
        CorpusStats.new(n, avg, df)
      end
    end

    # Freezes the current index state into an immutable, binary-serializable
    # `InvertedIndexSegment` for cold-storage persistence (zero intermediate
    # per-posting Array allocations).
    def to_segment(include_positions : Bool = true) : InvertedIndexSegment
      @mutex.synchronize do
        live_n = @live_doc_count
        total_idocs = @idoc_to_doc_id.size
        del = @idoc_deleted.to_unsafe
        dids_all = @idoc_to_doc_id.to_unsafe
        dlens_all = @idoc_lengths.to_unsafe

        # Build sorted doc_ids and doc_lengths
        sorted_docs = Array(Int64).new(live_n)
        sorted_doc_lens = Array(Int32).new(live_n)

        if @docs_sorted && !@has_deletions
          sorted_docs.concat(@idoc_to_doc_id)
          sorted_doc_lens.concat(@idoc_lengths)
        elsif @docs_sorted
          i = 0
          while i < total_idocs
            unless del[i]
              sorted_docs << dids_all[i]
              sorted_doc_lens << dlens_all[i]
            end
            i += 1
          end
        else
          live_idocs = Array(Int32).new(live_n)
          i = 0
          while i < total_idocs
            live_idocs << i unless del[i]
            i += 1
          end
          live_idocs.sort! { |a, b| dids_all[a] <=> dids_all[b] }
          live_idocs.each do |idoc|
            sorted_docs << dids_all[idoc]
            sorted_doc_lens << dlens_all[idoc]
          end
        end

        # Reuse cached lexicographically sorted term IDs
        ensure_sorted_terms!
        sids = @sorted_term_ids.to_unsafe
        sn = @sorted_term_ids.size
        active_tids = Array(Int32).new(@active_term_count)
        total_postings = 0
        total_positions = 0
        aptr = @term_active.to_unsafe
        lptr = @term_lists.to_unsafe
        ti = 0
        while ti < sn
          tid = sids[ti]
          if aptr[tid]
            active_tids << tid
            pl = lptr[tid]
            total_postings += pl.live_count
            total_positions += pl.total_positions if include_positions
          end
          ti += 1
        end

        terms_ptr = @terms.to_unsafe
        active_n = active_tids.size
        tids_ptr = active_tids.to_unsafe
        sorted_terms = Array(String).new(active_n)
        term_posting_starts = Array(Int32).new(active_n + 1)

        no_del = !@has_deletions
        fast_sorted = @docs_sorted

        if fast_sorted && no_del
          posting_doc_ids = Array(Int64).new(total_postings, 0_i64)
          posting_tfs = Array(Int32).new(total_postings, 0)
          posting_pos_starts = include_positions ? Array(Int32).new(total_postings + 1, 0) : [] of Int32
          posting_positions = include_positions ? Array(Int32).new(total_positions, 0) : [] of Int32

          pd_out = posting_doc_ids.to_unsafe
          pt_out = posting_tfs.to_unsafe
          pps_out = posting_pos_starts.to_unsafe
          pp_out = posting_positions.to_unsafe
          p_idx = 0
          pos_idx = 0

          k = 0
          while k < active_n
            tid = tids_ptr[k]
            sorted_terms << terms_ptr[tid]
            term_posting_starts << p_idx

            pl = lptr[tid]
            p_idocs = pl.idocs_ptr
            p_tfs = pl.tfs_ptr
            p_poff = pl.pos_ptr
            p_epos = pl.extra_positions.to_unsafe
            plen = pl.len

            if include_positions
              pi = 0
              while pi < plen
                pd_out[p_idx] = dids_all[p_idocs[pi]]
                tf = p_tfs[pi]
                pt_out[p_idx] = tf
                pps_out[p_idx] = pos_idx
                if tf == 1
                  pp_out[pos_idx] = p_poff[pi]
                  pos_idx += 1
                else
                  ps = p_poff[pi]
                  j = 0
                  while j < tf
                    pp_out[pos_idx] = p_epos[ps + j]
                    pos_idx += 1
                    j += 1
                  end
                end
                p_idx += 1
                pi += 1
              end
            else
              pi = 0
              while pi < plen
                pd_out[p_idx] = dids_all[p_idocs[pi]]
                pt_out[p_idx] = p_tfs[pi]
                p_idx += 1
                pi += 1
              end
            end
            k += 1
          end
          term_posting_starts << p_idx
          pps_out[p_idx] = pos_idx if include_positions

          return InvertedIndexSegment.from_flat(
            sorted_terms,
            term_posting_starts,
            posting_doc_ids,
            posting_tfs,
            posting_pos_starts,
            posting_positions,
            sorted_docs,
            sorted_doc_lens,
            @total_doc_length,
            analyzer: @analyzer,
            k1: @k1,
            b: @b,
            has_positions: include_positions,
          )
        end

        posting_doc_ids = Array(Int64).new(total_postings)
        posting_tfs = Array(Int32).new(total_postings)
        posting_pos_starts = include_positions ? Array(Int32).new(total_postings + 1) : [] of Int32
        posting_positions = include_positions ? Array(Int32).new(total_positions) : [] of Int32

        k = 0
        while k < active_n
          tid = tids_ptr[k]
          sorted_terms << terms_ptr[tid]
          term_posting_starts << posting_doc_ids.size

          pl = lptr[tid]
          p_idocs = pl.idocs_ptr
          p_tfs = pl.tfs_ptr
          p_poff = pl.pos_ptr
          p_epos = pl.extra_positions.to_unsafe
          plen = pl.len

          if fast_sorted
            pi = 0
            while pi < plen
              idoc = p_idocs[pi]
              unless del[idoc]
                posting_doc_ids << dids_all[idoc]
                tf = p_tfs[pi]
                posting_tfs << tf
                if include_positions
                  posting_pos_starts << posting_positions.size
                  if tf == 1
                    posting_positions << p_poff[pi]
                  else
                    ps = p_poff[pi]
                    j = 0
                    while j < tf
                      posting_positions << p_epos[ps + j]
                      j += 1
                    end
                  end
                end
              end
              pi += 1
            end
          else
            # Out-of-order doc_ids: sort posting indices by doc_id
            order = Array(Int32).new(pl.live_count)
            pi = 0
            while pi < plen
              idoc = p_idocs[pi]
              order << pi unless del[idoc]
              pi += 1
            end
            order.sort! { |a, b| dids_all[p_idocs[a]] <=> dids_all[p_idocs[b]] }
            order.each do |opi|
              idoc = p_idocs[opi]
              posting_doc_ids << dids_all[idoc]
              tf = p_tfs[opi]
              posting_tfs << tf
              if include_positions
                posting_pos_starts << posting_positions.size
                if tf == 1
                  posting_positions << p_poff[opi]
                else
                  ps = p_poff[opi]
                  j = 0
                  while j < tf
                    posting_positions << p_epos[ps + j]
                    j += 1
                  end
                end
              end
            end
          end

          k += 1
        end
        term_posting_starts << posting_doc_ids.size
        posting_pos_starts << posting_positions.size if include_positions

        InvertedIndexSegment.from_flat(
          sorted_terms,
          term_posting_starts,
          posting_doc_ids,
          posting_tfs,
          posting_pos_starts,
          posting_positions,
          sorted_docs,
          sorted_doc_lens,
          @total_doc_length,
          analyzer: @analyzer,
          k1: @k1,
          b: @b,
          has_positions: include_positions,
        )
      end
    end

    # Indexes a document under `doc_id`. If `doc_id` already exists, replaces it.
    # Respects optional `max_docs` and `max_terms` cardinality caps.
    def add_document(
      doc_id : Int64,
      text : String,
      fields : Hash(String, String)? = nil,
    ) : Nil
      @mutex.synchronize do
        replacing = if @idoc_to_doc_id.size > 0 && doc_id <= @max_doc_id
                      @doc_id_to_idoc.has_key?(doc_id)
                    else
                      false
                    end
        if !replacing
          if cap = @max_docs
            if @live_doc_count.to_i64 >= cap
              @dropped_docs_count += 1_i64
              return
            end
          end
        else
          delete_document_unlocked(doc_id)
        end

        # Advance per-document deduplication epoch
        @add_epoch &+= 1_u32
        if @add_epoch == 0_u32
          @add_term_epoch.fill(0_u32)
          @add_epoch = 1_u32
        end
        epoch = @add_epoch

        @add_unique_tids.clear
        @add_tfs.clear
        @add_pos_head.clear
        @add_pos_tail.clear
        @add_tok_pos.clear
        @add_tok_next.clear

        doc_len = 0
        tcap = @max_terms

        if text.ascii_only?
          min_len = @analyzer.min_token_length
          do_stem = @analyzer.stem?
          if !@analyzer.remove_stopwords? && !do_stem
            @analyzer.each_raw_ascii_token_bytes(text) do |raw_bytes, pos|
              next if raw_bytes.size < min_len
              doc_len += 1
              tid = get_or_insert_term_id(raw_bytes, tcap)
              next if tid < 0

              record_doc_token(tid, pos, epoch)
            end
          else
            @analyzer.each_raw_ascii_token_bytes(text) do |raw_bytes, pos|
              tid = resolve_raw_ascii_token(raw_bytes, min_len, do_stem, tcap)
              next if tid == -2 # stopword or below min_token_length
              doc_len += 1
              next if tid < 0 # dropped by max_terms

              record_doc_token(tid, pos, epoch)
            end
          end
        else
          @analyzer.each_analyzed_term_bytes(text) do |term_bytes, pos|
            doc_len += 1
            tid = get_or_insert_term_id(term_bytes, tcap)
            next if tid < 0

            record_doc_token(tid, pos, epoch)
          end
        end

        # Register new dense internal doc ID
        idoc = @idoc_to_doc_id.size
        if idoc > 0 && doc_id <= @last_doc_id
          @docs_sorted = false
        end
        @last_doc_id = doc_id
        @max_doc_id = doc_id if idoc == 0 || doc_id > @max_doc_id
        @max_doc_len = doc_len if doc_len > @max_doc_len

        @doc_id_to_idoc[doc_id] = idoc
        @idoc_to_doc_id << doc_id
        @idoc_lengths << doc_len
        @idoc_deleted << false
        @score_epoch << 0_u32
        @score_vals << 0.0
        @live_doc_count += 1
        @total_doc_length += doc_len.to_i64

        u_cnt = @add_unique_tids.size
        @idoc_term_starts << @doc_term_pool.size
        @idoc_term_counts << u_cnt

        u_tids = @add_unique_tids.to_unsafe
        u_tfs = @add_tfs.to_unsafe
        u_heads = @add_pos_head.to_unsafe
        tok_pos = @add_tok_pos.to_unsafe
        tok_next = @add_tok_next.to_unsafe
        lists_ptr = @term_lists.to_unsafe

        si = 0
        while si < u_cnt
          tid = u_tids[si]
          tf = u_tfs[si]
          head = u_heads[si]
          @doc_term_pool << tid
          pl = lists_ptr[tid]
          if tf == 1
            pl.append_one(idoc, tok_pos[head], doc_len)
          else
            pl.begin_multi(idoc, tf, doc_len)
            cur = head
            while cur >= 0
              pl.push_pos(tok_pos[cur])
              cur = tok_next[cur]
            end
          end
          si += 1
        end

        @stored_fields[doc_id] = fields.dup if fields
      end
    end

    @[AlwaysInline]
    private def record_doc_token(tid : Int32, pos : Int32, epoch : UInt32) : Nil
      tok_idx = @add_tok_pos.size
      @add_tok_pos << pos
      @add_tok_next << -1

      if @add_term_epoch.to_unsafe[tid] != epoch
        @add_term_epoch.to_unsafe[tid] = epoch
        slot = @add_unique_tids.size
        @add_term_slot.to_unsafe[tid] = slot
        @add_unique_tids << tid
        @add_tfs << 1
        @add_pos_head << tok_idx
        @add_pos_tail << tok_idx
      else
        slot = @add_term_slot.to_unsafe[tid]
        @add_tfs.to_unsafe[slot] += 1
        tail = @add_pos_tail.to_unsafe[slot]
        @add_tok_next.to_unsafe[tail] = tok_idx
        @add_pos_tail.to_unsafe[slot] = tok_idx
      end
    end

    # Resolves a raw lowercased ASCII token via the bounded raw-token cache:
    # - returns `-2` if excluded (stopword / shorter than min_token_length / empty stem)
    # - returns `-1` if dropped by `max_terms`
    # - returns `tid >= 0` for an active term
    @[AlwaysInline]
    private def resolve_raw_ascii_token(
      raw_bytes : Bytes,
      min_len : Int32,
      do_stem : Bool,
      max_terms : Int64?,
    ) : Int32
      ptr = raw_bytes.to_unsafe
      len = raw_bytes.size
      return -2 if len < min_len

      h = hash_term_bytes(ptr, len)
      bptr = @raw_cache_buckets.to_unsafe
      hptr = @raw_cache_hashes.to_unsafe
      kptr = @raw_cache_keys.to_unsafe
      tptr = @raw_cache_tids.to_unsafe
      mask = @raw_cache_mask
      slot = (h & mask.to_u64).to_i32

      loop do
        entry = bptr[slot]
        break if entry == 0
        idx = entry - 1
        if hptr[idx] == h
          ck = kptr[idx]
          if ck.size == len && fast_bytes_eq?(ck.to_unsafe, ptr, len)
            cached_tid = tptr[idx]
            return -2 if cached_tid == -2
            unless @term_active.to_unsafe[cached_tid]
              if tcap = max_terms
                if @active_term_count.to_i64 >= tcap
                  @dropped_terms_count += 1_i64
                  return -1
                end
              end
              @term_active.to_unsafe[cached_tid] = true
              @active_term_count += 1
            end
            return cached_tid
          end
        end
        slot = (slot + 1) & mask
      end

      # Cache miss: check stopword, stem in-place (on a stack copy so raw_bytes stays intact for cache),
      # and look up / insert into term dictionary.
      if @analyzer.stopword_bytes?(ptr, len)
        insert_raw_cache(slot, h, raw_bytes, -2)
        return -2
      end

      tid = if do_stem
              if len <= 256
                sbuf = uninitialized UInt8[256]
                sbuf.to_unsafe.copy_from(ptr, len)
                slen = @analyzer.stem_bytes_in_place(sbuf.to_unsafe, len)
                return -2 if slen == 0
                get_or_insert_term_id(Slice.new(sbuf.to_unsafe, slen), max_terms)
              else
                hbuf = Bytes.new(len)
                hbuf.to_unsafe.copy_from(ptr, len)
                slen = @analyzer.stem_bytes_in_place(hbuf.to_unsafe, len)
                return -2 if slen == 0
                get_or_insert_term_id(hbuf[0, slen], max_terms)
              end
            else
              get_or_insert_term_id(raw_bytes, max_terms)
            end

      insert_raw_cache(slot, h, raw_bytes, tid) if tid >= 0
      tid
    end

    private def insert_raw_cache(slot : Int32, h : UInt64, raw_bytes : Bytes, tid : Int32) : Nil
      return if @raw_cache_keys.size >= RAW_CACHE_MAX_ENTRIES
      copy = Bytes.new(raw_bytes.size)
      raw_bytes.copy_to(copy) unless raw_bytes.empty?
      idx = @raw_cache_keys.size
      @raw_cache_keys << copy
      @raw_cache_tids << tid
      @raw_cache_hashes << h
      @raw_cache_buckets.to_unsafe[slot] = idx + 1

      if @raw_cache_keys.size * 10 >= @raw_cache_buckets.size * 6
        rehash_raw_cache(@raw_cache_buckets.size << 1)
      end
    end

    private def rehash_raw_cache(new_cap : Int32) : Nil
      new_buckets = Array(Int32).new(new_cap, 0)
      bptr = new_buckets.to_unsafe
      hptr = @raw_cache_hashes.to_unsafe
      mask = new_cap - 1
      n = @raw_cache_keys.size
      i = 0
      while i < n
        slot = (hptr[i] & mask.to_u64).to_i32
        while bptr[slot] != 0
          slot = (slot + 1) & mask
        end
        bptr[slot] = i + 1
        i += 1
      end
      @raw_cache_buckets = new_buckets
      @raw_cache_mask = mask
    end

    # Removes `doc_id` from the index, updating document counts and posting lists.
    # Returns `true` if the document existed and was removed.
    def delete_document(doc_id : Int64) : Bool
      @mutex.synchronize { delete_document_unlocked(doc_id) }
    end

    private def delete_document_unlocked(doc_id : Int64) : Bool
      idoc = @doc_id_to_idoc.delete(doc_id)
      return false unless idoc

      @idoc_deleted[idoc] = true
      @has_deletions = true
      @live_doc_count -= 1
      @total_doc_length -= @idoc_lengths[idoc].to_i64

      tstart = @idoc_term_starts[idoc]
      tcnt = @idoc_term_counts[idoc]
      pool = @doc_term_pool.to_unsafe
      i = 0
      while i < tcnt
        tid = pool[tstart + i]
        pl = @term_lists[tid]
        pl.live_count -= 1
        if pl.live_count == 0 && @term_active[tid]
          @term_active[tid] = false
          @active_term_count -= 1
        end
        i += 1
      end

      @stored_fields.delete(doc_id)
      true
    end

    # Updates an existing (or inserts a new) document with new text and optional fields.
    def update_document(
      doc_id : Int64,
      text : String,
      fields : Hash(String, String)? = nil,
    ) : Nil
      @mutex.synchronize do
        delete_document_unlocked(doc_id)
        add_document(doc_id, text, fields: fields)
      end
    end

    # Reclaims deleted document tombstones, dead postings, and inactive terms,
    # tightening BM25 WAND upper bounds (`max_tf` / `min_dl`) and shrinking memory.
    def compact! : Nil
      @mutex.synchronize do
        return unless @has_deletions

        old_total = @idoc_to_doc_id.size
        live_n = @live_doc_count
        old_to_new_idoc = Array(Int32).new(old_total, -1)

        new_idoc_to_doc_id = Array(Int64).new(live_n)
        new_idoc_lengths = Array(Int32).new(live_n)
        new_idoc_deleted = Array(Bool).new(live_n, false)
        new_doc_id_to_idoc = DocIdMap.new(Math.max(16, live_n * 2))

        docs_sorted = true
        last_did = Int64::MIN
        max_did = Int64::MIN

        old_idoc = 0
        while old_idoc < old_total
          unless @idoc_deleted[old_idoc]
            did = @idoc_to_doc_id[old_idoc]
            new_idoc = new_idoc_to_doc_id.size
            if new_idoc > 0 && did <= last_did
              docs_sorted = false
            end
            last_did = did
            max_did = did if new_idoc == 0 || did > max_did
            old_to_new_idoc[old_idoc] = new_idoc
            new_doc_id_to_idoc[did] = new_idoc
            new_idoc_to_doc_id << did
            new_idoc_lengths << @idoc_lengths[old_idoc]
          end
          old_idoc += 1
        end

        # Rebuild active term dictionary & compacted posting lists
        old_term_n = @terms.size
        old_to_new_tid = Array(Int32).new(old_term_n, -1)
        new_terms = Array(String).new(@active_term_count)
        new_lists = Array(TermPostingList).new(@active_term_count)
        new_active = Array(Bool).new(@active_term_count, true)
        new_hashes = Array(UInt64).new(@active_term_count)

        ti = 0
        while ti < old_term_n
          if @term_active[ti]
            old_pl = @term_lists[ti]
            comp_pl = TermPostingList.new
            p_idocs = old_pl.idocs_ptr
            p_tfs = old_pl.tfs_ptr
            p_poff = old_pl.pos_ptr
            p_epos = old_pl.extra_positions.to_unsafe
            plen = old_pl.len

            pi = 0
            while pi < plen
              oid = p_idocs[pi]
              nid = old_to_new_idoc[oid]
              if nid >= 0
                tf = p_tfs[pi]
                dl = new_idoc_lengths[nid]
                if tf == 1
                  comp_pl.append_one(nid, p_poff[pi], dl)
                else
                  comp_pl.begin_multi(nid, tf, dl)
                  ps = p_poff[pi]
                  k = 0
                  while k < tf
                    comp_pl.push_pos(p_epos[ps + k])
                    k += 1
                  end
                end
              end
              pi += 1
            end

            if comp_pl.live_count > 0
              new_tid = new_terms.size
              old_to_new_tid[ti] = new_tid
              new_terms << @terms[ti]
              new_lists << comp_pl
              new_hashes << @term_hashes[ti]
            end
          end
          ti += 1
        end

        # Rebuild per-doc term pool
        new_idoc_term_starts = Array(Int32).new(live_n)
        new_idoc_term_counts = Array(Int32).new(live_n)
        new_doc_term_pool = Array(Int32).new(@doc_term_pool.size)
        old_idoc = 0
        while old_idoc < old_total
          if old_to_new_idoc[old_idoc] >= 0
            new_idoc_term_starts << new_doc_term_pool.size
            ts = @idoc_term_starts[old_idoc]
            tc = @idoc_term_counts[old_idoc]
            cnt = 0
            k = 0
            while k < tc
              ntid = old_to_new_tid[@doc_term_pool[ts + k]]
              if ntid >= 0
                new_doc_term_pool << ntid
                cnt += 1
              end
              k += 1
            end
            new_idoc_term_counts << cnt
          end
          old_idoc += 1
        end

        @doc_id_to_idoc = new_doc_id_to_idoc
        @idoc_to_doc_id = new_idoc_to_doc_id
        @idoc_lengths = new_idoc_lengths
        @idoc_deleted = new_idoc_deleted
        @idoc_term_starts = new_idoc_term_starts
        @idoc_term_counts = new_idoc_term_counts
        @doc_term_pool = new_doc_term_pool
        @score_epoch = Array(UInt32).new(live_n, 0_u32)
        @score_vals = Array(Float64).new(live_n, 0.0)
        @score_cur_epoch = 0_u32

        @terms = new_terms
        @term_lists = new_lists
        @term_active = new_active
        @term_hashes = new_hashes
        @active_term_count = new_terms.size
        @add_term_epoch = Array(UInt32).new(new_terms.size, 0_u32)
        @add_term_slot = Array(Int32).new(new_terms.size, 0)
        @add_epoch = 0_u32

        tcap = 16
        while tcap < Math.max(16, new_terms.size * 2)
          tcap <<= 1
        end
        rehash_terms(tcap)

        # Clear raw token cache because term IDs were compacted
        @raw_cache_keys.clear
        @raw_cache_tids.clear
        @raw_cache_hashes.clear
        @raw_cache_buckets.fill(0)

        @has_deletions = false
        @docs_sorted = docs_sorted
        @last_doc_id = last_did
        @max_doc_id = max_did
        @sorted_terms_dirty = true
        max_dl = 0
        new_idoc_lengths.each { |dl| max_dl = dl if dl > max_dl }
        @max_doc_len = max_dl
      end
    end

    # Read-only lookup of a raw lowercased ASCII token via `@raw_cache`, falling back
    # to stopword check + in-place stem + term dictionary lookup on cache miss.
    # Returns:
    # - `-2` if excluded (stopword / below min_token_length / empty stem)
    # - `-1` if term is not in the active index
    # - `tid >= 0` for an active term
    @[AlwaysInline]
    private def lookup_raw_ascii_token(raw_bytes : Bytes, min_len : Int32, do_stem : Bool) : Int32
      ptr = raw_bytes.to_unsafe
      len = raw_bytes.size
      return -2 if len < min_len

      h = hash_term_bytes(ptr, len)
      bptr = @raw_cache_buckets.to_unsafe
      hptr = @raw_cache_hashes.to_unsafe
      kptr = @raw_cache_keys.to_unsafe
      tptr = @raw_cache_tids.to_unsafe
      mask = @raw_cache_mask
      slot = (h & mask.to_u64).to_i32

      loop do
        entry = bptr[slot]
        break if entry == 0
        idx = entry - 1
        if hptr[idx] == h
          ck = kptr[idx]
          if ck.size == len && fast_bytes_eq?(ck.to_unsafe, ptr, len)
            cached_tid = tptr[idx]
            return -2 if cached_tid == -2
            return @term_active.to_unsafe[cached_tid] ? cached_tid : -1
          end
        end
        slot = (slot + 1) & mask
      end

      return -2 if @analyzer.stopword_bytes?(ptr, len)

      if do_stem
        if len <= 256
          sbuf = uninitialized UInt8[256]
          sbuf.to_unsafe.copy_from(ptr, len)
          slen = @analyzer.stem_bytes_in_place(sbuf.to_unsafe, len)
          return -2 if slen == 0
          lookup_term_id_bytes(Slice.new(sbuf.to_unsafe, slen))
        else
          hbuf = Bytes.new(len)
          hbuf.to_unsafe.copy_from(ptr, len)
          slen = @analyzer.stem_bytes_in_place(hbuf.to_unsafe, len)
          return -2 if slen == 0
          lookup_term_id_bytes(hbuf[0, slen])
        end
      else
        lookup_term_id_bytes(raw_bytes)
      end
    end

    # Populates `out_tids` with unique active term IDs for `query` using the raw-token cache
    # fast path for ASCII strings. Returns `true` if any analyzed query term was absent.
    @[AlwaysInline]
    private def collect_query_tids(query : String, out_tids : Array(Int32)) : Bool
      out_tids.clear
      missing = false
      if query.ascii_only?
        min_len = @analyzer.min_token_length
        do_stem = @analyzer.stem?
        if !@analyzer.remove_stopwords? && !do_stem
          @analyzer.each_raw_ascii_token_bytes(query) do |raw_bytes, _pos|
            next if raw_bytes.size < min_len
            tid = lookup_term_id_bytes(raw_bytes)
            if tid < 0
              missing = true
            else
              out_tids << tid unless out_tids.includes?(tid)
            end
          end
        else
          @analyzer.each_raw_ascii_token_bytes(query) do |raw_bytes, _pos|
            tid = lookup_raw_ascii_token(raw_bytes, min_len, do_stem)
            next if tid == -2
            if tid < 0
              missing = true
            else
              out_tids << tid unless out_tids.includes?(tid)
            end
          end
        end
      else
        @analyzer.each_analyzed_term_bytes(query) do |term_bytes, _pos|
          tid = lookup_term_id_bytes(term_bytes)
          if tid < 0
            missing = true
          else
            out_tids << tid unless out_tids.includes?(tid)
          end
        end
      end
      missing
    end

    # Searches the index using Okapi BM25 ranking.
    # When `match_all` is `true`, only documents containing every analyzed query
    # term are returned. Disjunctive top-k queries use exact WAND (Weak-AND)
    # early termination when `wand: true`.
    def search(
      query : String,
      limit : Int32 = 10,
      match_all : Bool = false,
      corpus_stats : CorpusStats? = nil,
      wand : Bool = true,
    ) : Array({Int64, Float64})
      return [] of {Int64, Float64} if limit <= 0

      @mutex.synchronize do
        return [] of {Int64, Float64} if @live_doc_count == 0

        tids = @scratch_tids
        missing = collect_query_tids(query, tids)

        if match_all
          return [] of {Int64, Float64} if missing || tids.empty?
          search_conjunctive_tids(tids, limit, corpus_stats)
        else
          return [] of {Int64, Float64} if tids.empty?
          search_disjunctive_tids(tids, limit, corpus_stats, use_wand: wand)
        end
      end
    end

    # Parses a Lucene-syntax query string via `QueryParser` and executes it.
    def search_query(
      lucene_query : String,
      limit : Int32 = 10,
      corpus_stats : CorpusStats? = nil,
      default_occur : Occur = Occur::Should,
    ) : Array({Int64, Float64})
      parsed = QueryParser.parse(lucene_query, default_occur: default_occur)
      search(parsed, limit: limit, corpus_stats: corpus_stats)
    end

    # Executes a structured `Query` AST (`TermQuery`, `PhraseQuery`, `PrefixQuery`,
    # `WildcardQuery`, `FuzzyQuery`, `BooleanQuery`) with BM25 scoring & clause boosts.
    def search(
      query : Query,
      limit : Int32 = 10,
      corpus_stats : CorpusStats? = nil,
    ) : Array({Int64, Float64})
      return [] of {Int64, Float64} if limit <= 0
      @mutex.synchronize do
        return [] of {Int64, Float64} if @live_doc_count == 0
        scores = evaluate_query_idocs(query, corpus_stats)
        return [] of {Int64, Float64} if scores.empty?
        dids_all = @idoc_to_doc_id.to_unsafe
        heap = @top_heap
        heap.clear
        min_score = -Float64::INFINITY
        sptr = scores.to_unsafe
        sn = scores.size
        i = 0
        while i < sn
          idoc, sc = sptr[i]
          if heap.size < limit || sc >= min_score
            min_score = top_k_push(heap, limit, dids_all[idoc], sc, min_score)
          end
          i += 1
        end
        top_k_finish(heap)
      end
    end

    # Generates a highlighted snippet from `text` matching `query` using this index's analyzer.
    def highlight(
      text : String,
      query : String | Query,
      pre_tag : String = "<b>",
      post_tag : String = "</b>",
      max_len : Int32 = 160,
    ) : String
      Fulltext.highlight(text, query, analyzer: @analyzer, pre_tag: pre_tag, post_tag: post_tag, max_len: max_len)
    end

    # Exact (`slop == 0`) or sloppy (`slop > 0`) positional phrase search ranked by BM25.
    # Preserves token position gaps across stop words.
    def search_phrase(
      phrase : String,
      limit : Int32 = 10,
      slop : Int32 = 0,
      corpus_stats : CorpusStats? = nil,
    ) : Array({Int64, Float64})
      raise ArgumentError.new("Phrase slop must be >= 0, got #{slop}") if slop < 0
      return [] of {Int64, Float64} if limit <= 0

      @mutex.synchronize do
        return [] of {Int64, Float64} if @live_doc_count == 0
        search_phrase_unlocked(phrase, limit, slop, corpus_stats)
      end
    end

    @[AlwaysInline]
    private def collect_phrase_tokens(phrase : String, out_tids : Array(Int32), out_pos : Array(Int32)) : Bool
      out_tids.clear
      out_pos.clear
      missing = false
      if phrase.ascii_only?
        min_len = @analyzer.min_token_length
        do_stem = @analyzer.stem?
        if !@analyzer.remove_stopwords? && !do_stem
          @analyzer.each_raw_ascii_token_bytes(phrase) do |raw_bytes, pos|
            next if raw_bytes.size < min_len
            tid = lookup_term_id_bytes(raw_bytes)
            if tid < 0
              missing = true
            else
              out_tids << tid
              out_pos << pos
            end
          end
        else
          @analyzer.each_raw_ascii_token_bytes(phrase) do |raw_bytes, pos|
            tid = lookup_raw_ascii_token(raw_bytes, min_len, do_stem)
            next if tid == -2
            if tid < 0
              missing = true
            else
              out_tids << tid
              out_pos << pos
            end
          end
        end
      else
        @analyzer.each_analyzed_term_bytes(phrase) do |term_bytes, pos|
          tid = lookup_term_id_bytes(term_bytes)
          if tid < 0
            missing = true
          else
            out_tids << tid
            out_pos << pos
          end
        end
      end
      missing
    end

    private def search_phrase_unlocked(
      phrase : String,
      limit : Int32,
      slop : Int32,
      corpus_stats : CorpusStats?,
    ) : Array({Int64, Float64})
      phrase_tids = @scratch_phrase_tids
      phrase_positions = @scratch_phrase_pos
      missing = collect_phrase_tokens(phrase, phrase_tids, phrase_positions)

      return [] of {Int64, Float64} if missing || phrase_tids.empty?

      pcount = phrase_tids.size
      if pcount == 1
        return search_disjunctive_tids(phrase_tids, limit, corpus_stats)
      end

      # Zero-allocation register fast path for 2-term exact phrases (most common case)
      if pcount == 2 && slop == 0
        return search_phrase_2_exact(
          phrase_tids.to_unsafe[0],
          phrase_tids.to_unsafe[1],
          phrase_positions.to_unsafe[1] - phrase_positions.to_unsafe[0],
          limit,
          corpus_stats,
        )
      end

      first_pos = phrase_positions[0]
      lists = Array(TermPostingList).new(pcount) { |i| @term_lists[phrase_tids[i]] }
      rel_offsets = Array(Int32).new(pcount) { |i| phrase_positions[i] - first_pos }

      # Choose smallest posting list to drive intersection
      smallest_idx = 0
      i = 1
      while i < pcount
        if lists[i].len < lists[smallest_idx].len
          smallest_idx = i
        end
        i += 1
      end

      # Deduplicate term IDs and precompute IDFs ONCE outside the candidate loop
      unique_tids = Array(Int32).new(pcount)
      phrase_tids.each { |t| unique_tids << t unless unique_tids.includes?(t) }
      u_lists = Array(TermPostingList).new(unique_tids.size) { |idx| @term_lists[unique_tids[idx]] }

      n = corpus_stats ? corpus_stats.doc_count : @live_doc_count.to_i64
      avgdl = corpus_stats ? corpus_stats.avgdl : (@total_doc_length.to_f64 / @live_doc_count.to_f64)
      u_idfs = Array(Float64).new(unique_tids.size) do |idx|
        tid = unique_tids[idx]
        df = corpus_stats ? (corpus_stats.df[@terms[tid]]? || u_lists[idx].live_count.to_i64) : u_lists[idx].live_count.to_i64
        compute_idf(n, df)
      end

      one_minus_b = 1.0 - @b
      b_over_avgdl = avgdl > 0.0 ? (@b / avgdl) : 0.0
      k1 = @k1
      k1_plus_1 = k1 + 1.0

      del = @idoc_deleted.to_unsafe
      no_del = !@has_deletions
      dids_all = @idoc_to_doc_id.to_unsafe
      dlens_all = @idoc_lengths.to_unsafe

      # Maintain cursor per posting list for O(N) synchronized merge intersection
      cursors = Array(Int32).new(pcount, 0)
      found_pos = Array(Int32).new(pcount, 0)
      cptr = cursors.to_unsafe
      fptr = found_pos.to_unsafe
      lptr = lists.to_unsafe
      roffs = rel_offsets.to_unsafe

      driver = lists[smallest_idx]
      d_idocs = driver.idocs_ptr
      d_len = driver.len

      heap = @top_heap
      heap.clear
      min_score = -Float64::INFINITY

      di = 0
      while di < d_len
        idoc = d_idocs[di]
        di += 1
        next unless no_del || !del[idoc]

        # Advance all other posting lists to >= idoc using galloping/linear advance
        all_have = true
        li = 0
        while li < pcount
          if li == smallest_idx
            fptr[li] = di - 1
          else
            pl = lptr[li]
            arr = pl.idocs_ptr
            alen = pl.len
            cur = cptr[li]
            # Gallop forward if far behind
            if cur < alen && arr[cur] < idoc
              step = 1
              while cur + step < alen && arr[cur + step] < idoc
                cur += step
                step <<= 1
              end
              lo = cur
              hi = Math.min(cur + step, alen - 1)
              while lo <= hi
                mid = lo + ((hi - lo) >> 1)
                if arr[mid] < idoc
                  lo = mid + 1
                else
                  hi = mid - 1
                end
              end
              cur = lo
              cptr[li] = cur
            end
            if cur >= alen || arr[cur] != idoc
              all_have = false
              break
            end
            fptr[li] = cur
          end
          li += 1
        end
        next unless all_have

        # Verify exact consecutive (slop == 0) or sloppy (slop > 0) positional alignment
        matched = if slop == 0
                    pl0 = lptr[0]
                    p0_idx = fptr[0]
                    tf0 = pl0.tfs_ptr[p0_idx]

                    found = false
                    if tf0 == 1
                      start_pos = pl0.pos_ptr[p0_idx]
                      all_aligned = true
                      li = 1
                      while li < pcount
                        unless lptr[li].has_position_at?(fptr[li], start_pos + roffs[li])
                          all_aligned = false
                          break
                        end
                        li += 1
                      end
                      found = all_aligned
                    else
                      ps0 = pl0.pos_ptr[p0_idx]
                      pos0_ptr = pl0.extra_positions.to_unsafe
                      k = 0
                      while k < tf0
                        start_pos = pos0_ptr[ps0 + k]
                        all_aligned = true
                        li = 1
                        while li < pcount
                          unless lptr[li].has_position_at?(fptr[li], start_pos + roffs[li])
                            all_aligned = false
                            break
                          end
                          li += 1
                        end
                        if all_aligned
                          found = true
                          break
                        end
                        k += 1
                      end
                    end
                    found
                  else
                    single_storage = Array(Int32).new(pcount, 0)
                    pos_lists = Array(Slice(Int32)).new(pcount)
                    li = 0
                    while li < pcount
                      pl = lptr[li]
                      pidx = fptr[li]
                      tf = pl.tfs_ptr[pidx]
                      if tf == 1
                        single_storage[li] = pl.pos_ptr[pidx]
                        pos_lists << Slice.new(single_storage.to_unsafe + li, 1)
                      else
                        ps = pl.pos_ptr[pidx]
                        pos_lists << Slice.new(pl.extra_positions.to_unsafe + ps, tf)
                      end
                      li += 1
                    end
                    Fulltext.sloppy_phrase_match?(pos_lists, rel_offsets, slop)
                  end
        next unless matched

        # Score matching doc using precomputed IDFs
        dl = dlens_all[idoc]
        dl_norm = avgdl > 0.0 ? (one_minus_b + b_over_avgdl * dl.to_f64) : 1.0
        k1_dl = k1 * dl_norm
        score = 0.0
        if unique_tids.size == pcount
          # Common case: all phrase terms are distinct — we ALREADY have posting indices in fptr!
          li = 0
          while li < pcount
            tf = lptr[li].tfs_ptr[fptr[li]].to_f64
            score += u_idfs.to_unsafe[li] * (tf * k1_plus_1) / (tf + k1_dl)
            li += 1
          end
        else
          ui = 0
          ulen = u_lists.size
          while ui < ulen
            pidx = u_lists.to_unsafe[ui].find_idoc_index(idoc)
            if pidx >= 0
              tf = u_lists.to_unsafe[ui].tfs_ptr[pidx].to_f64
              score += u_idfs.to_unsafe[ui] * (tf * k1_plus_1) / (tf + k1_dl)
            end
            ui += 1
          end
        end

        did = dids_all[idoc]
        min_score = top_k_push(heap, limit, did, score, min_score)
      end

      top_k_finish(heap)
    end

    private def search_phrase_2_exact(
      tid0 : Int32,
      tid1 : Int32,
      rel_off : Int32,
      limit : Int32,
      corpus_stats : CorpusStats?,
    ) : Array({Int64, Float64})
      pl0 = @term_lists.to_unsafe[tid0]
      pl1 = @term_lists.to_unsafe[tid1]
      len0 = pl0.len
      len1 = pl1.len
      return [] of {Int64, Float64} if len0 == 0 || len1 == 0

      n = corpus_stats ? corpus_stats.doc_count : @live_doc_count.to_i64
      avgdl = corpus_stats ? corpus_stats.avgdl : (@total_doc_length.to_f64 / @live_doc_count.to_f64)
      df0 = corpus_stats ? (corpus_stats.df[@terms[tid0]]? || pl0.live_count.to_i64) : pl0.live_count.to_i64
      idf0_k1p1 = compute_idf(n, df0) * (@k1 + 1.0)
      same_tid = (tid0 == tid1)
      idf1_k1p1 = if same_tid
                    0.0
                  else
                    df1 = corpus_stats ? (corpus_stats.df[@terms[tid1]]? || pl1.live_count.to_i64) : pl1.live_count.to_i64
                    compute_idf(n, df1) * (@k1 + 1.0)
                  end

      one_minus_b = 1.0 - @b
      b_over_avgdl = avgdl > 0.0 ? (@b / avgdl) : 0.0
      k1 = @k1
      dl_limit, k1_dl_ptr, inv_tf1_ptr = ensure_dl_lut(avgdl)

      del = @idoc_deleted.to_unsafe
      no_del = !@has_deletions
      dids_all = @idoc_to_doc_id.to_unsafe
      dlens_all = @idoc_lengths.to_unsafe

      # Drive from shorter posting list
      if len0 <= len1
        drv_idocs = pl0.idocs_ptr
        drv_len = len0
        oth_idocs = pl1.idocs_ptr
        oth_len = len1
        swapped = false
      else
        drv_idocs = pl1.idocs_ptr
        drv_len = len1
        oth_idocs = pl0.idocs_ptr
        oth_len = len0
        swapped = true
      end

      tfs0 = pl0.tfs_ptr
      pos0 = pl0.pos_ptr
      tfs1 = pl1.tfs_ptr
      pos1 = pl1.pos_ptr

      heap = @top_heap
      heap.clear
      min_score = -Float64::INFINITY
      both_idf_k1p1 = same_tid ? idf0_k1p1 : (idf0_k1p1 + idf1_k1p1)

      if oth_len < drv_len * 4
        # Balanced posting lists: linear 2-way merge avoids galloping branch overhead
        i0 = 0
        i1 = 0
        while i0 < drv_len && i1 < oth_len
          d0 = drv_idocs[i0]
          d1 = oth_idocs[i1]
          if d0 < d1
            i0 += 1
          elsif d0 > d1
            i1 += 1
          else
            idoc = d0
            p0_idx = swapped ? i1 : i0
            p1_idx = swapped ? i0 : i1
            i0 += 1
            i1 += 1
            next unless no_del || !del[idoc]

            tf0 = tfs0[p0_idx]
            tf1 = tfs1[p1_idx]
            matched = if tf0 == 1 && tf1 == 1
                        pos0[p0_idx] + rel_off == pos1[p1_idx]
                      elsif tf0 == 1
                        pl1.has_position_at?(p1_idx, pos0[p0_idx] + rel_off)
                      else
                        ps0 = pos0[p0_idx]
                        ep0 = pl0.extra_positions.to_unsafe
                        found = false
                        k = 0
                        while k < tf0
                          if pl1.has_position_at?(p1_idx, ep0[ps0 + k] + rel_off)
                            found = true
                            break
                          end
                          k += 1
                        end
                        found
                      end
            next unless matched

            dl = dlens_all[idoc]
            score = if tf0 == 1 && tf1 == 1 && dl <= dl_limit
                      both_idf_k1p1 * inv_tf1_ptr[dl]
                    else
                      k1_dl = dl <= dl_limit ? k1_dl_ptr[dl] : (avgdl > 0.0 ? k1 * (one_minus_b + b_over_avgdl * dl.to_f64) : k1)
                      tf0_f = tf0.to_f64
                      sc = (idf0_k1p1 * tf0_f) / (tf0_f + k1_dl)
                      unless same_tid
                        tf1_f = tf1.to_f64
                        sc += (idf1_k1p1 * tf1_f) / (tf1_f + k1_dl)
                      end
                      sc
                    end
            if heap.size < limit || score >= min_score
              min_score = top_k_push(heap, limit, dids_all[idoc], score, min_score)
            end
          end
        end
        return top_k_finish(heap)
      end

      cur = 0
      di = 0
      while di < drv_len
        idoc = drv_idocs[di]
        drv_idx = di
        di += 1
        next unless no_del || !del[idoc]

        if cur < oth_len && oth_idocs[cur] < idoc
          step = 1
          while cur + step < oth_len && oth_idocs[cur + step] < idoc
            cur += step
            step <<= 1
          end
          lo = cur
          hi = Math.min(cur + step, oth_len - 1)
          while lo <= hi
            mid = lo + ((hi - lo) >> 1)
            if oth_idocs[mid] < idoc
              lo = mid + 1
            else
              hi = mid - 1
            end
          end
          cur = lo
        end
        break if cur >= oth_len
        next if oth_idocs[cur] != idoc

        p0_idx = swapped ? cur : drv_idx
        p1_idx = swapped ? drv_idx : cur

        tf0 = tfs0[p0_idx]
        tf1 = tfs1[p1_idx]
        matched = if tf0 == 1 && tf1 == 1
                    pos0[p0_idx] + rel_off == pos1[p1_idx]
                  elsif tf0 == 1
                    pl1.has_position_at?(p1_idx, pos0[p0_idx] + rel_off)
                  else
                    ps0 = pos0[p0_idx]
                    ep0 = pl0.extra_positions.to_unsafe
                    found = false
                    k = 0
                    while k < tf0
                      if pl1.has_position_at?(p1_idx, ep0[ps0 + k] + rel_off)
                        found = true
                        break
                      end
                      k += 1
                    end
                    found
                  end
        next unless matched

        dl = dlens_all[idoc]
        score = if tf0 == 1 && tf1 == 1 && dl <= dl_limit
                  both_idf_k1p1 * inv_tf1_ptr[dl]
                else
                  k1_dl = dl <= dl_limit ? k1_dl_ptr[dl] : (avgdl > 0.0 ? k1 * (one_minus_b + b_over_avgdl * dl.to_f64) : k1)
                  tf0_f = tf0.to_f64
                  sc = (idf0_k1p1 * tf0_f) / (tf0_f + k1_dl)
                  unless same_tid
                    tf1_f = tf1.to_f64
                    sc += (idf1_k1p1 * tf1_f) / (tf1_f + k1_dl)
                  end
                  sc
                end
        if heap.size < limit || score >= min_score
          min_score = top_k_push(heap, limit, dids_all[idoc], score, min_score)
        end
      end

      top_k_finish(heap)
    end

    @[AlwaysInline]
    private def ensure_sorted_terms! : Nil
      return unless @sorted_terms_dirty
      rebuild_sorted_terms!
    end

    @[NoInline]
    private def rebuild_sorted_terms! : Nil
      tn = @terms.size
      @sorted_term_ids.clear
      i = 0
      while i < tn
        @sorted_term_ids << i
        i += 1
      end
      tptr = @terms.to_unsafe
      @sorted_term_ids.sort! { |a, b| tptr[a] <=> tptr[b] }
      @sorted_terms_dirty = false
    end

    @[AlwaysInline]
    private def term_starts_with_bytes?(term : String, pfx_ptr : Pointer(UInt8), pfx_len : Int32) : Bool
      return false if term.bytesize < pfx_len
      pfx_len == 0 || term.to_unsafe.memcmp(pfx_ptr, pfx_len) == 0
    end

    @[AlwaysInline]
    private def compare_term_to_bytes(term : String, pfx_ptr : Pointer(UInt8), pfx_len : Int32) : Int32
      tlen = term.bytesize
      min_len = tlen < pfx_len ? tlen : pfx_len
      if min_len > 0
        c = term.to_unsafe.memcmp(pfx_ptr, min_len)
        return c if c != 0
      end
      tlen <=> pfx_len
    end

    private def collect_prefix_tids_unlocked(prefix : String, out_tids : Array(Int32)) : Nil
      out_tids.clear
      ensure_sorted_terms!
      sids = @sorted_term_ids.to_unsafe
      sn = @sorted_term_ids.size
      return if sn == 0

      tptr = @terms.to_unsafe
      aptr = @term_active.to_unsafe
      prefix_count = 0

      @analyzer.each_normalized_prefix_bytes(prefix) do |pfx|
        pfx_ptr = pfx.to_unsafe
        pfx_len = pfx.size
        next if pfx_len == 0

        # Binary search for first term >= pfx
        lo = 0
        hi = sn
        while lo < hi
          mid = lo + ((hi - lo) >> 1)
          if compare_term_to_bytes(tptr[sids[mid]], pfx_ptr, pfx_len) < 0
            lo = mid + 1
          else
            hi = mid
          end
        end

        idx = lo
        if prefix_count == 0
          while idx < sn
            tid = sids[idx]
            break unless term_starts_with_bytes?(tptr[tid], pfx_ptr, pfx_len)
            out_tids << tid if aptr[tid]
            idx += 1
          end
        else
          while idx < sn
            tid = sids[idx]
            break unless term_starts_with_bytes?(tptr[tid], pfx_ptr, pfx_len)
            if aptr[tid] && !out_tids.includes?(tid)
              out_tids << tid
            end
            idx += 1
          end
        end
        prefix_count += 1
      end
    end

    # Prefix search matching all indexed terms starting with each normalized
    # prefix token, ranked by BM25.
    def search_prefix(
      prefix : String,
      limit : Int32 = 10,
      corpus_stats : CorpusStats? = nil,
    ) : Array({Int64, Float64})
      return [] of {Int64, Float64} if limit <= 0

      @mutex.synchronize do
        return [] of {Int64, Float64} if @live_doc_count == 0

        matched_tids = @scratch_tids
        collect_prefix_tids_unlocked(prefix, matched_tids)
        return [] of {Int64, Float64} if matched_tids.empty?
        search_disjunctive_tids(matched_tids, limit, corpus_stats)
      end
    end

    private struct WandCursor
      property idocs : Pointer(Int32)
      property tfs : Pointer(Int32)
      property len : Int32
      property pos : Int32
      property cur_idoc : Int32
      property idf_k1p1 : Float64
      property ub : Float64
      property term_ord : Int32

      def initialize(@idocs, @tfs, @len, @idf_k1p1, @ub, @term_ord)
        @pos = 0
        @cur_idoc = @len > 0 ? @idocs[0] : Int32::MAX
      end

      @[AlwaysInline]
      def advance_one : Bool
        @pos += 1
        if @pos < @len
          @cur_idoc = @idocs[@pos]
          true
        else
          @cur_idoc = Int32::MAX
          false
        end
      end

      @[AlwaysInline]
      def advance_to(target : Int32) : Bool
        cur = @pos
        alen = @len
        arr = @idocs
        if cur < alen && arr[cur] < target
          step = 1
          while cur + step < alen && arr[cur + step] < target
            cur += step
            step <<= 1
          end
          lo = cur
          hi = Math.min(cur + step, alen - 1)
          while lo <= hi
            mid = lo + ((hi - lo) >> 1)
            if arr[mid] < target
              lo = mid + 1
            else
              hi = mid - 1
            end
          end
          @pos = lo
        end
        if @pos < alen
          @cur_idoc = arr[@pos]
          true
        else
          @cur_idoc = Int32::MAX
          false
        end
      end
    end

    private def search_disjunctive_tids(
      tids : Array(Int32),
      limit : Int32,
      corpus_stats : CorpusStats?,
      use_wand : Bool = true,
    ) : Array({Int64, Float64})
      n = corpus_stats ? corpus_stats.doc_count : @live_doc_count.to_i64
      avgdl = corpus_stats ? corpus_stats.avgdl : (@total_doc_length.to_f64 / @live_doc_count.to_f64)
      one_minus_b = 1.0 - @b
      b_over_avgdl = avgdl > 0.0 ? (@b / avgdl) : 0.0
      k1 = @k1
      k1_plus_1 = k1 + 1.0

      del = @idoc_deleted.to_unsafe
      no_del = !@has_deletions
      dids_all = @idoc_to_doc_id.to_unsafe
      dlens_all = @idoc_lengths.to_unsafe

      # Reuse cached BM25 length-normalization LUT (0 ns on steady-state queries!)
      dl_limit, k1_dl_ptr, inv_tf1_ptr = ensure_dl_lut(avgdl)

      # Single-term fast path: skip score accumulator array completely!
      if tids.size == 1
        tid = tids.to_unsafe[0]
        pl = @term_lists.to_unsafe[tid]
        df = corpus_stats ? (corpus_stats.df[@terms[tid]]? || pl.live_count.to_i64) : pl.live_count.to_i64
        idf = compute_idf(n, df)
        idf_k1p1 = idf * k1_plus_1

        heap = @top_heap
        heap.clear
        min_score = -Float64::INFINITY
        idocs = pl.idocs_ptr
        tfs = pl.tfs_ptr
        plen = pl.len
        if no_del && pl.max_tf == 1 && @max_doc_len <= 127
          i = 0
          while i < plen
            idoc = idocs[i]
            i += 1
            score = idf_k1p1 * inv_tf1_ptr[dlens_all[idoc]]
            if heap.size < limit || score >= min_score
              min_score = top_k_push(heap, limit, dids_all[idoc], score, min_score)
            end
          end
        elsif no_del && @max_doc_len <= 127
          i = 0
          while i < plen
            idoc = idocs[i]
            tf_i = tfs[i]
            i += 1
            dl = dlens_all[idoc]
            score = if tf_i == 1
                      idf_k1p1 * inv_tf1_ptr[dl]
                    else
                      tf = tf_i.to_f64
                      (idf_k1p1 * tf) / (tf + k1_dl_ptr[dl])
                    end
            if heap.size < limit || score >= min_score
              min_score = top_k_push(heap, limit, dids_all[idoc], score, min_score)
            end
          end
        else
          i = 0
          while i < plen
            idoc = idocs[i]
            tf_i = tfs[i]
            i += 1
            next unless no_del || !del[idoc]
            dl = dlens_all[idoc]
            score = if tf_i == 1 && dl <= dl_limit
                      idf_k1p1 * inv_tf1_ptr[dl]
                    else
                      tf = tf_i.to_f64
                      k1_dl = dl <= dl_limit ? k1_dl_ptr[dl] : (avgdl > 0.0 ? k1 * (one_minus_b + b_over_avgdl * dl.to_f64) : k1)
                      (idf_k1p1 * tf) / (tf + k1_dl)
                    end
            if heap.size < limit || score >= min_score
              min_score = top_k_push(heap, limit, dids_all[idoc], score, min_score)
            end
          end
        end
        return top_k_finish(heap)
      end

      # 2-term zero-allocation register WAND fast path
      if use_wand && tids.size == 2
        return search_disjunctive_wand_2(
          tids.to_unsafe[0], tids.to_unsafe[1], limit, corpus_stats,
          n, avgdl, one_minus_b, b_over_avgdl, k1, k1_plus_1,
          dl_limit, k1_dl_ptr, inv_tf1_ptr
        )
      end

      # For small-to-medium multi-term queries (3..8 terms), WAND with galloping
      # skips prunes long posting lists dramatically whenever total postings exceed
      # a modest threshold; for large prefix expansions (> 8 terms), TAAT avoids
      # O(M) cursor maintenance overhead unless total postings are huge.
      if use_wand && tids.size >= 3
        total_postings = 0
        tcnt = tids.size
        tids_ptr = tids.to_unsafe
        lists_ptr = @term_lists.to_unsafe
        ti = 0
        while ti < tcnt
          total_postings += lists_ptr[tids_ptr[ti]].len
          ti += 1
        end
        wand_threshold = tcnt <= 8 ? Math.max(limit * 16, 256) : 65_536
        if total_postings > wand_threshold
          return search_disjunctive_wand_tids(
            tids, limit, corpus_stats, n, avgdl, one_minus_b, b_over_avgdl, k1, k1_plus_1,
            dl_limit, k1_dl_ptr, inv_tf1_ptr
          )
        end
      end

      search_disjunctive_exhaustive_tids(
        tids, limit, corpus_stats, n, avgdl, one_minus_b, b_over_avgdl, k1, k1_plus_1,
        dl_limit, k1_dl_ptr, inv_tf1_ptr
      )
    end

    # Zero-allocation 2-term exact WAND keeping both cursors in registers.
    private def search_disjunctive_wand_2(
      tid0 : Int32,
      tid1 : Int32,
      limit : Int32,
      corpus_stats : CorpusStats?,
      n : Int64,
      avgdl : Float64,
      one_minus_b : Float64,
      b_over_avgdl : Float64,
      k1 : Float64,
      k1_plus_1 : Float64,
      dl_limit : Int32,
      k1_dl_ptr : Pointer(Float64),
      inv_tf1_ptr : Pointer(Float64),
    ) : Array({Int64, Float64})
      pl0 = @term_lists.to_unsafe[tid0]
      pl1 = @term_lists.to_unsafe[tid1]
      has0 = pl0.len > 0 && pl0.live_count > 0
      has1 = pl1.len > 0 && pl1.live_count > 0
      return [] of {Int64, Float64} unless has0 || has1

      del = @idoc_deleted.to_unsafe
      no_del = !@has_deletions
      dids_all = @idoc_to_doc_id.to_unsafe
      dlens_all = @idoc_lengths.to_unsafe

      heap = @top_heap
      heap.clear
      min_score = -Float64::INFINITY

      if !has0 || !has1
        tid = has0 ? tid0 : tid1
        pl = has0 ? pl0 : pl1
        df = corpus_stats ? (corpus_stats.df[@terms[tid]]? || pl.live_count.to_i64) : pl.live_count.to_i64
        idf_k1p1 = compute_idf(n, df) * k1_plus_1
        idocs = pl.idocs_ptr
        tfs = pl.tfs_ptr
        plen = pl.len
        i = 0
        while i < plen
          idoc = idocs[i]
          tf_i = tfs[i]
          i += 1
          next unless no_del || !del[idoc]
          dl = dlens_all[idoc]
          sc = if tf_i == 1 && dl <= dl_limit
                 idf_k1p1 * inv_tf1_ptr[dl]
               else
                 tf = tf_i.to_f64
                 k1_dl = dl <= dl_limit ? k1_dl_ptr[dl] : (avgdl > 0.0 ? k1 * (one_minus_b + b_over_avgdl * dl.to_f64) : k1)
                 (idf_k1p1 * tf) / (tf + k1_dl)
               end
          if heap.size < limit || sc >= min_score
            min_score = top_k_push(heap, limit, dids_all[idoc], sc, min_score)
          end
        end
        return top_k_finish(heap)
      end

      df0 = corpus_stats ? (corpus_stats.df[@terms[tid0]]? || pl0.live_count.to_i64) : pl0.live_count.to_i64
      idf0 = compute_idf(n, df0)
      idf0_k1p1 = idf0 * k1_plus_1
      mtf0 = pl0.max_tf.to_f64
      mdl0 = pl0.min_dl == Int32::MAX ? 0.0 : pl0.min_dl.to_f64
      ub0 = idf0 > 0.0 ? (idf0_k1p1 * mtf0) / (mtf0 + k1 * (avgdl > 0.0 ? (one_minus_b + b_over_avgdl * mdl0) : 1.0)) : 0.0

      df1 = corpus_stats ? (corpus_stats.df[@terms[tid1]]? || pl1.live_count.to_i64) : pl1.live_count.to_i64
      idf1 = compute_idf(n, df1)
      idf1_k1p1 = idf1 * k1_plus_1
      mtf1 = pl1.max_tf.to_f64
      mdl1 = pl1.min_dl == Int32::MAX ? 0.0 : pl1.min_dl.to_f64
      ub1 = idf1 > 0.0 ? (idf1_k1p1 * mtf1) / (mtf1 + k1 * (avgdl > 0.0 ? (one_minus_b + b_over_avgdl * mdl1) : 1.0)) : 0.0

      c0 = WandCursor.new(pl0.idocs_ptr, pl0.tfs_ptr, pl0.len, idf0_k1p1, ub0, 0)
      c1 = WandCursor.new(pl1.idocs_ptr, pl1.tfs_ptr, pl1.len, idf1_k1p1, ub1, 1)
      if c0.cur_idoc > c1.cur_idoc
        c0, c1 = c1, c0
      end

      both_ub = c0.ub + c1.ub

      loop do
        full = heap.size == limit
        threshold = full ? min_score - 1e-12 : -Float64::INFINITY
        break if full && both_ub < threshold

        d0 = c0.cur_idoc
        d1 = c1.cur_idoc

        if d0 == d1
          if no_del || !del[d0]
            dl = dlens_all[d0]
            tf0_i = c0.tfs[c0.pos]
            tf1_i = c1.tfs[c1.pos]
            score = if tf0_i == 1 && tf1_i == 1 && dl <= dl_limit
                      (c0.idf_k1p1 + c1.idf_k1p1) * inv_tf1_ptr[dl]
                    else
                      k1_dl = dl <= dl_limit ? k1_dl_ptr[dl] : (avgdl > 0.0 ? k1 * (one_minus_b + b_over_avgdl * dl.to_f64) : k1)
                      tf0 = tf0_i.to_f64
                      tf1 = tf1_i.to_f64
                      (c0.idf_k1p1 * tf0) / (tf0 + k1_dl) + (c1.idf_k1p1 * tf1) / (tf1 + k1_dl)
                    end
            if !full || score >= min_score
              min_score = top_k_push(heap, limit, dids_all[d0], score, min_score)
            end
          end

          ok0 = c0.advance_one
          ok1 = c1.advance_one
          if ok0 && ok1
            if c0.cur_idoc > c1.cur_idoc
              c0, c1 = c1, c0
            end
          elsif ok0 || ok1
            rem = ok0 ? c0 : c1
            drain_single_wand_cursor(rem, heap, limit, min_score, no_del, del, dids_all, dlens_all, avgdl, one_minus_b, b_over_avgdl, k1, dl_limit, k1_dl_ptr, inv_tf1_ptr)
            break
          else
            break
          end
        elsif !full || c0.ub >= threshold
          if no_del || !del[d0]
            dl = dlens_all[d0]
            tf0_i = c0.tfs[c0.pos]
            score = if tf0_i == 1 && dl <= dl_limit
                      c0.idf_k1p1 * inv_tf1_ptr[dl]
                    else
                      k1_dl = dl <= dl_limit ? k1_dl_ptr[dl] : (avgdl > 0.0 ? k1 * (one_minus_b + b_over_avgdl * dl.to_f64) : k1)
                      tf0 = tf0_i.to_f64
                      (c0.idf_k1p1 * tf0) / (tf0 + k1_dl)
                    end
            if !full || score >= min_score
              min_score = top_k_push(heap, limit, dids_all[d0], score, min_score)
            end
          end

          if c0.advance_one
            if c0.cur_idoc > c1.cur_idoc
              c0, c1 = c1, c0
            end
          else
            drain_single_wand_cursor(c1, heap, limit, min_score, no_del, del, dids_all, dlens_all, avgdl, one_minus_b, b_over_avgdl, k1, dl_limit, k1_dl_ptr, inv_tf1_ptr)
            break
          end
        else
          # c0 alone cannot beat threshold; gallop c0 to >= c1.cur_idoc
          if c0.advance_to(d1)
            if c0.cur_idoc > c1.cur_idoc
              c0, c1 = c1, c0
            end
          else
            drain_single_wand_cursor(c1, heap, limit, min_score, no_del, del, dids_all, dlens_all, avgdl, one_minus_b, b_over_avgdl, k1, dl_limit, k1_dl_ptr, inv_tf1_ptr)
            break
          end
        end
      end

      top_k_finish(heap)
    end

    @[AlwaysInline]
    private def drain_single_wand_cursor(
      c : WandCursor,
      heap : Array({Int64, Float64}),
      limit : Int32,
      min_score : Float64,
      no_del : Bool,
      del : Pointer(Bool),
      dids_all : Pointer(Int64),
      dlens_all : Pointer(Int32),
      avgdl : Float64,
      one_minus_b : Float64,
      b_over_avgdl : Float64,
      k1 : Float64,
      dl_limit : Int32,
      k1_dl_ptr : Pointer(Float64),
      inv_tf1_ptr : Pointer(Float64),
    ) : Nil
      return if heap.size == limit && c.ub < min_score - 1e-12
      pos = c.pos
      len = c.len
      idocs = c.idocs
      tfs = c.tfs
      idf_k1p1 = c.idf_k1p1
      ub = c.ub
      while pos < len
        break if heap.size == limit && ub < min_score - 1e-12
        idoc = idocs[pos]
        tf_i = tfs[pos]
        pos += 1
        next unless no_del || !del[idoc]
        dl = dlens_all[idoc]
        score = if tf_i == 1 && dl <= dl_limit
                  idf_k1p1 * inv_tf1_ptr[dl]
                else
                  k1_dl = dl <= dl_limit ? k1_dl_ptr[dl] : (avgdl > 0.0 ? k1 * (one_minus_b + b_over_avgdl * dl.to_f64) : k1)
                  tf = tf_i.to_f64
                  (idf_k1p1 * tf) / (tf + k1_dl)
                end
        if heap.size < limit || score >= min_score
          min_score = top_k_push(heap, limit, dids_all[idoc], score, min_score)
        end
      end
    end

    # Exact WAND (Broder et al. 2003) top-k disjunctive BM25 traversal with
    # index-based incremental cursor ordering (zero 48-byte struct copies) and
    # per-posting-list `max_tf` / `min_dl` upper bounds + galloping skips.
    private def search_disjunctive_wand_tids(
      tids : Array(Int32),
      limit : Int32,
      corpus_stats : CorpusStats?,
      n : Int64,
      avgdl : Float64,
      one_minus_b : Float64,
      b_over_avgdl : Float64,
      k1 : Float64,
      k1_plus_1 : Float64,
      dl_limit : Int32,
      k1_dl_ptr : Pointer(Float64),
      inv_tf1_ptr : Pointer(Float64),
    ) : Array({Int64, Float64})
      tcnt = tids.size
      cursors = @wand_cursors
      order = @wand_order
      cursors.clear
      order.clear
      ti = 0
      while ti < tcnt
        tid = tids.to_unsafe[ti]
        pl = @term_lists.to_unsafe[tid]
        if pl.len > 0 && pl.live_count > 0
          df = corpus_stats ? (corpus_stats.df[@terms[tid]]? || pl.live_count.to_i64) : pl.live_count.to_i64
          idf = compute_idf(n, df)
          idf_k1p1 = idf * k1_plus_1
          max_tf = pl.max_tf.to_f64
          min_dl = pl.min_dl == Int32::MAX ? 0.0 : pl.min_dl.to_f64
          min_dl_norm = avgdl > 0.0 ? (one_minus_b + b_over_avgdl * min_dl) : 1.0
          ub = idf > 0.0 ? (idf_k1p1 * max_tf) / (max_tf + k1 * min_dl_norm) : 0.0
          idx = cursors.size
          cursors << WandCursor.new(pl.idocs_ptr, pl.tfs_ptr, pl.len, idf_k1p1, ub, ti)
          order << idx
        end
        ti += 1
      end

      active = cursors.size
      return [] of {Int64, Float64} if active == 0

      cptr = cursors.to_unsafe
      optr = order.to_unsafe
      sort_wand_order(cptr, optr, active)

      del = @idoc_deleted.to_unsafe
      no_del = !@has_deletions
      dids_all = @idoc_to_doc_id.to_unsafe
      dlens_all = @idoc_lengths.to_unsafe

      heap = @top_heap
      heap.clear
      min_score = -Float64::INFINITY

      while active > 0
        full = heap.size == limit
        threshold = full ? min_score - 1e-12 : -Float64::INFINITY

        # Find pivot term index where cumulative upper bound reaches threshold
        sum_ub = 0.0
        p = 0
        while p < active
          sum_ub += cptr[optr[p]].ub
          break if !full || sum_ub >= threshold
          p += 1
        end
        break if p >= active # Early termination: no remaining doc can enter top-k!

        pivot = cptr[optr[p]].cur_idoc
        # Extend p to include all cursors currently positioned at `pivot`
        while p + 1 < active && cptr[optr[p + 1]].cur_idoc == pivot
          p += 1
        end

        if cptr[optr[0]].cur_idoc == pivot
          # All cursors 0..p are at `pivot`: evaluate exact BM25 score for `pivot`
          if no_del || !del[pivot]
            dl = dlens_all[pivot]
            k1_dl = dl <= dl_limit ? k1_dl_ptr[dl] : (avgdl > 0.0 ? k1 * (one_minus_b + b_over_avgdl * dl.to_f64) : k1)
            score = 0.0
            j = 0
            while j <= p
              ci = optr[j]
              tf_i = cptr[ci].tfs[cptr[ci].pos]
              if tf_i == 1 && dl <= dl_limit
                score += cptr[ci].idf_k1p1 * inv_tf1_ptr[dl]
              else
                tf = tf_i.to_f64
                score += (cptr[ci].idf_k1p1 * tf) / (tf + k1_dl)
              end
              j += 1
            end
            if !full || score >= min_score
              min_score = top_k_push(heap, limit, dids_all[pivot], score, min_score)
            end
          end

          # Advance all cursors 0..p by one posting and compact exhausted cursors
          if p == 0
            ci0 = optr[0]
            c0 = cptr[ci0]
            if c0.advance_one
              cptr[ci0] = c0
              bubble_wand_order_forward(cptr, optr, 0, active)
            else
              k = 0
              while k + 1 < active
                optr[k] = optr[k + 1]
                k += 1
              end
              active -= 1
            end
          else
            write_idx = 0
            j = 0
            while j <= p
              ci = optr[j]
              c = cptr[ci]
              if c.advance_one
                cptr[ci] = c
                optr[write_idx] = ci
                write_idx += 1
              end
              j += 1
            end
            moved = write_idx
            if write_idx <= p
              k = p + 1
              while k < active
                optr[write_idx] = optr[k]
                write_idx += 1
                k += 1
              end
              active = write_idx
            end
            sort_wand_order(cptr, optr, active) if moved > 0
          end
        else
          # Advance the cursor in 0...p with largest upper bound to >= pivot
          pick = 0
          best_ub = cptr[optr[0]].ub
          j = 1
          while j < p && cptr[optr[j]].cur_idoc < pivot
            u = cptr[optr[j]].ub
            if u > best_ub
              best_ub = u
              pick = j
            end
            j += 1
          end
          ci = optr[pick]
          c = cptr[ci]
          if c.advance_to(pivot)
            cptr[ci] = c
            bubble_wand_order_forward(cptr, optr, pick, active)
          else
            # Exhausted: remove `pick`
            k = pick
            while k + 1 < active
              optr[k] = optr[k + 1]
              k += 1
            end
            active -= 1
          end
        end
      end

      top_k_finish(heap)
    end

    @[AlwaysInline]
    private def bubble_wand_order_forward(cptr : Pointer(WandCursor), optr : Pointer(Int32), idx : Int32, n : Int32) : Nil
      ci = optr[idx]
      kd = cptr[ci].cur_idoc
      ko = cptr[ci].term_ord
      j = idx + 1
      while j < n
        nj = optr[j]
        nd = cptr[nj].cur_idoc
        break if nd > kd || (nd == kd && cptr[nj].term_ord > ko)
        optr[j - 1] = nj
        j += 1
      end
      optr[j - 1] = ci
    end

    @[AlwaysInline]
    private def sort_wand_order(cptr : Pointer(WandCursor), optr : Pointer(Int32), n : Int32) : Nil
      i = 1
      while i < n
        ci = optr[i]
        kd = cptr[ci].cur_idoc
        ko = cptr[ci].term_ord
        j = i - 1
        while j >= 0
          cj = optr[j]
          cd = cptr[cj].cur_idoc
          break unless cd > kd || (cd == kd && cptr[cj].term_ord > ko)
          optr[j + 1] = cj
          j -= 1
        end
        optr[j + 1] = ci
        i += 1
      end
    end

    private def search_disjunctive_exhaustive_tids(
      tids : Array(Int32),
      limit : Int32,
      corpus_stats : CorpusStats?,
      n : Int64,
      avgdl : Float64,
      one_minus_b : Float64,
      b_over_avgdl : Float64,
      k1 : Float64,
      k1_plus_1 : Float64,
      dl_limit : Int32,
      k1_dl_ptr : Pointer(Float64),
      inv_tf1_ptr : Pointer(Float64),
    ) : Array({Int64, Float64})
      del = @idoc_deleted.to_unsafe
      no_del = !@has_deletions
      dids_all = @idoc_to_doc_id.to_unsafe
      dlens_all = @idoc_lengths.to_unsafe

      # Multi-term disjunctive path using generation-stamped dense score array (ZERO Hash allocations!)
      @score_cur_epoch &+= 1_u32
      if @score_cur_epoch == 0_u32
        @score_epoch.fill(0_u32)
        @score_cur_epoch = 1_u32
      end
      epoch = @score_cur_epoch
      se_ptr = @score_epoch.to_unsafe
      sv_ptr = @score_vals.to_unsafe

      # Pre-size @touched_idocs to >= @idoc_to_doc_id.size so inner loop writes directly via pointer (zero resize checks!)
      max_idocs = @idoc_to_doc_id.size
      if @touched_idocs.size < max_idocs
        @touched_idocs = Array(Int32).new(max_idocs, 0)
      end
      tptr = @touched_idocs.to_unsafe
      tlen = 0

      all_dl_in_table = @max_doc_len <= dl_limit
      lists_ptr = @term_lists.to_unsafe
      tids_ptr = tids.to_unsafe
      tcnt = tids.size
      ti = 0
      while ti < tcnt
        tid = tids_ptr[ti]
        pl = lists_ptr[tid]
        plen = pl.len
        if plen > 0 && pl.live_count > 0
          df = corpus_stats ? (corpus_stats.df[@terms[tid]]? || pl.live_count.to_i64) : pl.live_count.to_i64
          idf = compute_idf(n, df)
          idf_k1p1 = idf * k1_plus_1

          idocs = pl.idocs_ptr
          if no_del && pl.max_tf == 1 && all_dl_in_table
            i = 0
            while i < plen
              idoc = idocs[i]
              i += 1
              term_score = idf_k1p1 * inv_tf1_ptr[dlens_all[idoc]]
              if se_ptr[idoc] == epoch
                sv_ptr[idoc] += term_score
              else
                se_ptr[idoc] = epoch
                sv_ptr[idoc] = term_score
                tptr[tlen] = idoc
                tlen += 1
              end
            end
          elsif no_del && all_dl_in_table
            tfs = pl.tfs_ptr
            i = 0
            while i < plen
              idoc = idocs[i]
              tf_i = tfs[i]
              i += 1
              dl = dlens_all[idoc]
              term_score = if tf_i == 1
                             idf_k1p1 * inv_tf1_ptr[dl]
                           else
                             tf = tf_i.to_f64
                             (idf_k1p1 * tf) / (tf + k1_dl_ptr[dl])
                           end
              if se_ptr[idoc] == epoch
                sv_ptr[idoc] += term_score
              else
                se_ptr[idoc] = epoch
                sv_ptr[idoc] = term_score
                tptr[tlen] = idoc
                tlen += 1
              end
            end
          else
            tfs = pl.tfs_ptr
            i = 0
            while i < plen
              idoc = idocs[i]
              tf_i = tfs[i]
              i += 1
              next unless no_del || !del[idoc]
              dl = dlens_all[idoc]
              term_score = if tf_i == 1 && dl <= dl_limit
                             idf_k1p1 * inv_tf1_ptr[dl]
                           else
                             tf = tf_i.to_f64
                             k1_dl = dl <= dl_limit ? k1_dl_ptr[dl] : (avgdl > 0.0 ? k1 * (one_minus_b + b_over_avgdl * dl.to_f64) : k1)
                             (idf_k1p1 * tf) / (tf + k1_dl)
                           end
              if se_ptr[idoc] == epoch
                sv_ptr[idoc] += term_score
              else
                se_ptr[idoc] = epoch
                sv_ptr[idoc] = term_score
                tptr[tlen] = idoc
                tlen += 1
              end
            end
          end
        end
        ti += 1
      end

      return [] of {Int64, Float64} if tlen == 0

      heap = @top_heap
      heap.clear
      min_score = -Float64::INFINITY
      i = 0
      while i < tlen
        idoc = tptr[i]
        sc = sv_ptr[idoc]
        i += 1
        if heap.size < limit || sc >= min_score
          min_score = top_k_push(heap, limit, dids_all[idoc], sc, min_score)
        end
      end
      top_k_finish(heap)
    end

    # Ensures the cached BM25 length-normalization LUT is valid for `avgdl`.
    @[AlwaysInline]
    private def ensure_dl_lut(avgdl : Float64) : {Int32, Pointer(Float64), Pointer(Float64)}
      dl_limit = @max_doc_len < 127 ? @max_doc_len : 127
      if @cached_dl_avgdl != avgdl || @cached_dl_limit < dl_limit
        rebuild_dl_lut(avgdl, dl_limit)
      end
      {dl_limit, @cached_k1_dl_tbl.to_unsafe, @cached_inv_tf1_tbl.to_unsafe}
    end

    @[NoInline]
    private def rebuild_dl_lut(avgdl : Float64, dl_limit : Int32) : Nil
      k1 = @k1
      one_minus_b = 1.0 - @b
      b_over_avgdl = avgdl > 0.0 ? (@b / avgdl) : 0.0
      k1_ptr = @cached_k1_dl_tbl.to_unsafe
      inv_ptr = @cached_inv_tf1_tbl.to_unsafe
      if avgdl > 0.0
        d = 0
        while d <= dl_limit
          v = k1 * (one_minus_b + b_over_avgdl * d.to_f64)
          k1_ptr[d] = v
          inv_ptr[d] = 1.0 / (1.0 + v)
          d += 1
        end
      else
        inv_k1 = 1.0 / (1.0 + k1)
        d = 0
        while d <= dl_limit
          k1_ptr[d] = k1
          inv_ptr[d] = inv_k1
          d += 1
        end
      end
      @cached_dl_avgdl = avgdl
      @cached_dl_limit = dl_limit
    end

    # Evaluates a structured `Query` AST and returns `{idoc, score}` pairs sorted
    # by strictly ascending internal `idoc`.
    private def evaluate_query_idocs(
      query : Query,
      corpus_stats : CorpusStats?,
    ) : Array({Int32, Float64})
      boost = query.boost
      raw = case query
            when TermQuery
              tids = Array(Int32).new(4)
              missing = collect_query_tids(query.term, tids)
              if missing || tids.empty?
                [] of {Int32, Float64}
              elsif tids.size == 1
                score_single_tid_idocs(tids.to_unsafe[0], corpus_stats, 1.0)
              else
                score_conjunctive_idocs(tids, corpus_stats)
              end
            when PhraseQuery
              phrase_idocs_unlocked(query.phrase, query.slop, corpus_stats)
            when PrefixQuery
              matched_tids = [] of Int32
              collect_prefix_tids_unlocked(query.prefix, matched_tids)
              score_tids_idocs(matched_tids, corpus_stats)
            when WildcardQuery
              pat = query.pattern.downcase
              if pat.empty?
                [] of {Int32, Float64}
              else
                matched_tids = [] of Int32
                tptr = @terms.to_unsafe
                aptr = @term_active.to_unsafe
                tn = @terms.size
                i = 0
                while i < tn
                  if aptr[i] && Fulltext.wildcard_match?(pat, tptr[i])
                    matched_tids << i
                  end
                  i += 1
                end
                score_tids_idocs(matched_tids, corpus_stats)
              end
            when FuzzyQuery
              evaluate_fuzzy_idocs(query, corpus_stats)
            when BooleanQuery
              evaluate_boolean_idocs(query, corpus_stats)
            else
              [] of {Int32, Float64}
            end

      if boost != 1.0 && !raw.empty?
        rptr = raw.to_unsafe
        rn = raw.size
        i = 0
        while i < rn
          idoc, sc = rptr[i]
          rptr[i] = {idoc, sc * boost}
          i += 1
        end
      end
      raw
    end

    private def evaluate_fuzzy_idocs(
      query : FuzzyQuery,
      corpus_stats : CorpusStats?,
    ) : Array({Int32, Float64})
      analyzed = @analyzer.tokenize(query.term)
      target = analyzed.first? || query.term.downcase
      raw_target = query.term.downcase
      max_d = query.max_edit_distance
      return [] of {Int32, Float64} if target.empty?

      matched_tids = [] of Int32
      matched_factors = [] of Float64
      tptr = @terms.to_unsafe
      aptr = @term_active.to_unsafe
      tn = @terms.size
      check_raw = raw_target != target
      denom = (max_d + 1).to_f64
      target_ascii = target.ascii_only?
      target_len = target.bytesize
      raw_ascii = raw_target.ascii_only?
      raw_len = raw_target.bytesize

      i = 0
      while i < tn
        if aptr[i]
          t = tptr[i]
          d = max_d + 1
          if !target_ascii || !t.ascii_only? || (target_len - t.bytesize).abs <= max_d
            d = Fulltext.damerau_levenshtein(target, t, max_d)
          end
          if d > max_d && check_raw
            if !raw_ascii || !t.ascii_only? || (raw_len - t.bytesize).abs <= max_d
              d = Fulltext.damerau_levenshtein(raw_target, t, max_d)
            end
          end
          if d <= max_d
            matched_tids << i
            matched_factors << (1.0 - d.to_f64 / denom)
          end
        end
        i += 1
      end

      return [] of {Int32, Float64} if matched_tids.empty?
      if matched_tids.size == 1
        return score_single_tid_idocs(matched_tids.to_unsafe[0], corpus_stats, matched_factors.to_unsafe[0])
      end
      score_weighted_tids_idocs(matched_tids, matched_factors, corpus_stats)
    end

    # Resolves a single-term TermQuery directly to its active tid if possible (-1 otherwise).
    @[AlwaysInline]
    private def single_term_query_tid(q : Query) : Int32
      return -1 unless q.is_a?(TermQuery)
      tids = @scratch_tids
      missing = collect_query_tids(q.term, tids)
      return -1 if missing || tids.size != 1
      tids.to_unsafe[0]
    end

    private def evaluate_boolean_idocs(
      bq : BooleanQuery,
      corpus_stats : CorpusStats?,
    ) : Array({Int32, Float64})
      musts = [] of Query
      shoulds = [] of Query
      must_nots = [] of Query
      bq.clauses.each do |c|
        case c.occur
        when .must?     then musts << c.query
        when .should?   then shoulds << c.query
        when .must_not? then must_nots << c.query
        end
      end

      acc = if !musts.empty?
              cur : Array({Int32, Float64})? = nil
              if musts.size == 2 && musts[0].is_a?(TermQuery) && musts[1].is_a?(TermQuery) &&
                 musts[0].boost == 1.0 && musts[1].boost == 1.0
                t0 = single_term_query_tid(musts[0])
                t1 = single_term_query_tid(musts[1])
                if t0 >= 0 && t1 >= 0
                  cur = score_conjunctive_2_idocs(t0, t1, corpus_stats)
                end
              end
              if cur.nil?
                c0 = evaluate_query_idocs(musts[0], corpus_stats)
                mi = 1
                while mi < musts.size && !c0.empty?
                  nxt = evaluate_query_idocs(musts[mi], corpus_stats)
                  c0 = intersect_sorted_idocs(c0, nxt)
                  mi += 1
                end
                cur = c0
              end

              unless cur.empty? || shoulds.empty?
                shoulds.each do |sq|
                  s_scores = evaluate_query_idocs(sq, corpus_stats)
                  add_sorted_idocs_into!(cur, s_scores) unless s_scores.empty?
                end
              end
              cur
            elsif !shoulds.empty?
              if shoulds.size == 1
                evaluate_query_idocs(shoulds[0], corpus_stats)
              else
                union = evaluate_query_idocs(shoulds[0], corpus_stats)
                si = 1
                while si < shoulds.size
                  s_scores = evaluate_query_idocs(shoulds[si], corpus_stats)
                  union = union_sorted_idocs(union, s_scores) unless s_scores.empty?
                  si += 1
                end
                union
              end
            elsif !must_nots.empty?
              all_live = Array({Int32, Float64}).new(@live_doc_count)
              del = @idoc_deleted.to_unsafe
              total = @idoc_to_doc_id.size
              idoc = 0
              while idoc < total
                all_live << {idoc, 1.0} unless del[idoc]
                idoc += 1
              end
              all_live
            else
              [] of {Int32, Float64}
            end

      unless acc.empty? || must_nots.empty?
        must_nots.each do |mnq|
          break if acc.empty?
          # Fast path for negative single TermQuery: filter acc in-place via binary search
          # without scoring or materializing the excluded posting list!
          if mnq.is_a?(TermQuery)
            tid = single_term_query_tid(mnq)
            if tid >= 0
              pl = @term_lists.to_unsafe[tid]
              if pl.len > 0
                acc = subtract_posting_list_idocs(acc, pl)
              end
              next
            end
          end
          excluded = evaluate_query_idocs(mnq, corpus_stats)
          acc = subtract_sorted_idocs(acc, excluded) unless excluded.empty?
        end
      end

      acc
    end

    # Linear merge intersection of two ascending-idoc arrays, summing scores.
    private def intersect_sorted_idocs(
      a : Array({Int32, Float64}),
      b : Array({Int32, Float64}),
    ) : Array({Int32, Float64})
      an = a.size
      bn = b.size
      return [] of {Int32, Float64} if an == 0 || bn == 0
      ap = a.to_unsafe
      bp = b.to_unsafe
      out = Array({Int32, Float64}).new(Math.min(an, bn))
      i = 0
      j = 0
      while i < an && j < bn
        ai = ap[i][0]
        bj = bp[j][0]
        if ai == bj
          out << {ai, ap[i][1] + bp[j][1]}
          i += 1
          j += 1
        elsif ai < bj
          i += 1
        else
          j += 1
        end
      end
      out
    end

    # Linear merge union of two ascending-idoc arrays, summing overlapping scores.
    private def union_sorted_idocs(
      a : Array({Int32, Float64}),
      b : Array({Int32, Float64}),
    ) : Array({Int32, Float64})
      an = a.size
      bn = b.size
      return b if an == 0
      return a if bn == 0
      ap = a.to_unsafe
      bp = b.to_unsafe
      out = Array({Int32, Float64}).new(an + bn)
      i = 0
      j = 0
      while i < an && j < bn
        ai = ap[i][0]
        bj = bp[j][0]
        if ai == bj
          out << {ai, ap[i][1] + bp[j][1]}
          i += 1
          j += 1
        elsif ai < bj
          out << ap[i]
          i += 1
        else
          out << bp[j]
          j += 1
        end
      end
      while i < an
        out << ap[i]
        i += 1
      end
      while j < bn
        out << bp[j]
        j += 1
      end
      out
    end

    # Adds scores from sorted `b` into matching idocs of sorted `a` in-place.
    private def add_sorted_idocs_into!(
      a : Array({Int32, Float64}),
      b : Array({Int32, Float64}),
    ) : Nil
      an = a.size
      bn = b.size
      ap = a.to_unsafe
      bp = b.to_unsafe
      i = 0
      j = 0
      while i < an && j < bn
        ai = ap[i][0]
        bj = bp[j][0]
        if ai == bj
          ap[i] = {ai, ap[i][1] + bp[j][1]}
          i += 1
          j += 1
        elsif ai < bj
          i += 1
        else
          j += 1
        end
      end
    end

    # Subtracts sorted `excluded` from sorted `a`.
    private def subtract_sorted_idocs(
      a : Array({Int32, Float64}),
      excluded : Array({Int32, Float64}),
    ) : Array({Int32, Float64})
      an = a.size
      en = excluded.size
      ap = a.to_unsafe
      ep = excluded.to_unsafe
      out = Array({Int32, Float64}).new(an)
      i = 0
      j = 0
      while i < an
        ai = ap[i][0]
        while j < en && ep[j][0] < ai
          j += 1
        end
        if j >= en || ep[j][0] != ai
          out << ap[i]
        end
        i += 1
      end
      out
    end

    # Subtracts a posting list from sorted `a` using galloping advance (no scoring!).
    private def subtract_posting_list_idocs(
      a : Array({Int32, Float64}),
      pl : TermPostingList,
    ) : Array({Int32, Float64})
      an = a.size
      ap = a.to_unsafe
      p_idocs = pl.idocs_ptr
      plen = pl.len
      out = Array({Int32, Float64}).new(an)
      cur = 0
      i = 0
      while i < an
        ai = ap[i][0]
        if cur < plen && p_idocs[cur] < ai
          step = 1
          while cur + step < plen && p_idocs[cur + step] < ai
            cur += step
            step <<= 1
          end
          lo = cur
          hi = Math.min(cur + step, plen - 1)
          while lo <= hi
            mid = lo + ((hi - lo) >> 1)
            if p_idocs[mid] < ai
              lo = mid + 1
            else
              hi = mid - 1
            end
          end
          cur = lo
        end
        if cur >= plen || p_idocs[cur] != ai
          out << ap[i]
        end
        i += 1
      end
      out
    end

    private def score_single_tid_idocs(
      tid : Int32,
      corpus_stats : CorpusStats?,
      factor : Float64,
    ) : Array({Int32, Float64})
      pl = @term_lists.to_unsafe[tid]
      plen = pl.len
      return [] of {Int32, Float64} if plen == 0 || pl.live_count == 0

      n = corpus_stats ? corpus_stats.doc_count : @live_doc_count.to_i64
      avgdl = corpus_stats ? corpus_stats.avgdl : (@total_doc_length.to_f64 / @live_doc_count.to_f64)
      one_minus_b = 1.0 - @b
      b_over_avgdl = avgdl > 0.0 ? (@b / avgdl) : 0.0
      k1 = @k1
      df = corpus_stats ? (corpus_stats.df[@terms[tid]]? || pl.live_count.to_i64) : pl.live_count.to_i64
      idf_k1p1 = compute_idf(n, df) * (k1 + 1.0) * factor
      dl_limit, k1_dl_ptr, inv_tf1_ptr = ensure_dl_lut(avgdl)

      del = @idoc_deleted.to_unsafe
      no_del = !@has_deletions
      dlens_all = @idoc_lengths.to_unsafe
      idocs = pl.idocs_ptr
      tfs = pl.tfs_ptr

      out = Array({Int32, Float64}).new(pl.live_count)
      if no_del && pl.max_tf == 1 && @max_doc_len <= dl_limit
        i = 0
        while i < plen
          idoc = idocs[i]
          out << {idoc, idf_k1p1 * inv_tf1_ptr[dlens_all[idoc]]}
          i += 1
        end
      else
        i = 0
        while i < plen
          idoc = idocs[i]
          tf_i = tfs[i]
          i += 1
          next unless no_del || !del[idoc]
          dl = dlens_all[idoc]
          sc = if tf_i == 1 && dl <= dl_limit
                 idf_k1p1 * inv_tf1_ptr[dl]
               else
                 tf = tf_i.to_f64
                 k1_dl = dl <= dl_limit ? k1_dl_ptr[dl] : (avgdl > 0.0 ? k1 * (one_minus_b + b_over_avgdl * dl.to_f64) : k1)
                 (idf_k1p1 * tf) / (tf + k1_dl)
               end
          out << {idoc, sc}
        end
      end
      out
    end

    private def score_tids_idocs(
      tids : Array(Int32),
      corpus_stats : CorpusStats?,
    ) : Array({Int32, Float64})
      return [] of {Int32, Float64} if tids.empty?
      return score_single_tid_idocs(tids.to_unsafe[0], corpus_stats, 1.0) if tids.size == 1

      factors = Array(Float64).new(tids.size, 1.0)
      score_weighted_tids_idocs(tids, factors, corpus_stats)
    end

    private def score_weighted_tids_idocs(
      tids : Array(Int32),
      factors : Array(Float64),
      corpus_stats : CorpusStats?,
    ) : Array({Int32, Float64})
      n = corpus_stats ? corpus_stats.doc_count : @live_doc_count.to_i64
      avgdl = corpus_stats ? corpus_stats.avgdl : (@total_doc_length.to_f64 / @live_doc_count.to_f64)
      one_minus_b = 1.0 - @b
      b_over_avgdl = avgdl > 0.0 ? (@b / avgdl) : 0.0
      k1 = @k1
      k1_plus_1 = k1 + 1.0
      dl_limit, k1_dl_ptr, inv_tf1_ptr = ensure_dl_lut(avgdl)

      del = @idoc_deleted.to_unsafe
      no_del = !@has_deletions
      dlens_all = @idoc_lengths.to_unsafe

      @score_cur_epoch &+= 1_u32
      if @score_cur_epoch == 0_u32
        @score_epoch.fill(0_u32)
        @score_cur_epoch = 1_u32
      end
      epoch = @score_cur_epoch
      se_ptr = @score_epoch.to_unsafe
      sv_ptr = @score_vals.to_unsafe

      max_idocs = @idoc_to_doc_id.size
      if @touched_idocs.size < max_idocs
        @touched_idocs = Array(Int32).new(max_idocs, 0)
      end
      tptr = @touched_idocs.to_unsafe
      tlen = 0

      tcnt = tids.size
      tids_ptr = tids.to_unsafe
      fptr = factors.to_unsafe
      lists_ptr = @term_lists.to_unsafe

      ti = 0
      while ti < tcnt
        tid = tids_ptr[ti]
        pl = lists_ptr[tid]
        plen = pl.len
        if plen > 0 && pl.live_count > 0
          df = corpus_stats ? (corpus_stats.df[@terms[tid]]? || pl.live_count.to_i64) : pl.live_count.to_i64
          idf_k1p1 = compute_idf(n, df) * k1_plus_1 * fptr[ti]
          idocs = pl.idocs_ptr
          tfs = pl.tfs_ptr
          i = 0
          while i < plen
            idoc = idocs[i]
            tf_i = tfs[i]
            i += 1
            next unless no_del || !del[idoc]
            dl = dlens_all[idoc]
            sc = if tf_i == 1 && dl <= dl_limit
                   idf_k1p1 * inv_tf1_ptr[dl]
                 else
                   tf = tf_i.to_f64
                   k1_dl = dl <= dl_limit ? k1_dl_ptr[dl] : (avgdl > 0.0 ? k1 * (one_minus_b + b_over_avgdl * dl.to_f64) : k1)
                   (idf_k1p1 * tf) / (tf + k1_dl)
                 end
            if se_ptr[idoc] == epoch
              sv_ptr[idoc] += sc
            else
              se_ptr[idoc] = epoch
              sv_ptr[idoc] = sc
              tptr[tlen] = idoc
              tlen += 1
            end
          end
        end
        ti += 1
      end

      return [] of {Int32, Float64} if tlen == 0
      out = Array({Int32, Float64}).new(tlen)
      i = 0
      while i < tlen
        idoc = tptr[i]
        out << {idoc, sv_ptr[idoc]}
        i += 1
      end
      out.sort! { |a, b| a[0] <=> b[0] }
      out
    end

    private def score_conjunctive_2_idocs(
      tid0 : Int32,
      tid1 : Int32,
      corpus_stats : CorpusStats?,
    ) : Array({Int32, Float64})
      pl0 = @term_lists.to_unsafe[tid0]
      pl1 = @term_lists.to_unsafe[tid1]
      if pl0.len > pl1.len
        tid0, tid1 = tid1, tid0
        pl0, pl1 = pl1, pl0
      end
      d_len = pl0.len
      o_len = pl1.len
      return [] of {Int32, Float64} if d_len == 0 || o_len == 0

      n = corpus_stats ? corpus_stats.doc_count : @live_doc_count.to_i64
      avgdl = corpus_stats ? corpus_stats.avgdl : (@total_doc_length.to_f64 / @live_doc_count.to_f64)
      one_minus_b = 1.0 - @b
      b_over_avgdl = avgdl > 0.0 ? (@b / avgdl) : 0.0
      k1 = @k1
      k1_plus_1 = k1 + 1.0
      dl_limit, k1_dl_ptr, inv_tf1_ptr = ensure_dl_lut(avgdl)

      df0 = corpus_stats ? (corpus_stats.df[@terms[tid0]]? || pl0.live_count.to_i64) : pl0.live_count.to_i64
      df1 = corpus_stats ? (corpus_stats.df[@terms[tid1]]? || pl1.live_count.to_i64) : pl1.live_count.to_i64
      idf0_k1p1 = compute_idf(n, df0) * k1_plus_1
      idf1_k1p1 = compute_idf(n, df1) * k1_plus_1
      both_idf = idf0_k1p1 + idf1_k1p1

      del = @idoc_deleted.to_unsafe
      no_del = !@has_deletions
      dlens_all = @idoc_lengths.to_unsafe
      d_idocs = pl0.idocs_ptr
      d_tfs = pl0.tfs_ptr
      o_idocs = pl1.idocs_ptr
      o_tfs = pl1.tfs_ptr

      out = Array({Int32, Float64}).new(Math.min(d_len, 64))
      cur = 0
      di = 0
      while di < d_len
        idoc = d_idocs[di]
        tf0_i = d_tfs[di]
        di += 1
        next unless no_del || !del[idoc]

        if cur < o_len && o_idocs[cur] < idoc
          step = 1
          while cur + step < o_len && o_idocs[cur + step] < idoc
            cur += step
            step <<= 1
          end
          lo = cur
          hi = Math.min(cur + step, o_len - 1)
          while lo <= hi
            mid = lo + ((hi - lo) >> 1)
            if o_idocs[mid] < idoc
              lo = mid + 1
            else
              hi = mid - 1
            end
          end
          cur = lo
        end
        break if cur >= o_len
        next if o_idocs[cur] != idoc

        tf1_i = o_tfs[cur]
        dl = dlens_all[idoc]
        sc = if tf0_i == 1 && tf1_i == 1 && dl <= dl_limit
               both_idf * inv_tf1_ptr[dl]
             else
               k1_dl = dl <= dl_limit ? k1_dl_ptr[dl] : (avgdl > 0.0 ? k1 * (one_minus_b + b_over_avgdl * dl.to_f64) : k1)
               tf0 = tf0_i.to_f64
               tf1 = tf1_i.to_f64
               (idf0_k1p1 * tf0) / (tf0 + k1_dl) + (idf1_k1p1 * tf1) / (tf1 + k1_dl)
             end
        out << {idoc, sc}
      end
      out
    end

    private def score_conjunctive_idocs(
      tids : Array(Int32),
      corpus_stats : CorpusStats?,
    ) : Array({Int32, Float64})
      return score_conjunctive_2_idocs(tids.to_unsafe[0], tids.to_unsafe[1], corpus_stats) if tids.size == 2
      cur = score_single_tid_idocs(tids.to_unsafe[0], corpus_stats, 1.0)
      i = 1
      while i < tids.size && !cur.empty?
        nxt = score_single_tid_idocs(tids.to_unsafe[i], corpus_stats, 1.0)
        cur = intersect_sorted_idocs(cur, nxt)
        i += 1
      end
      cur
    end

    # Direct ascending-idoc phrase evaluator for structured PhraseQuery (zero top_k heap / Hash!).
    private def phrase_idocs_unlocked(
      phrase : String,
      slop : Int32,
      corpus_stats : CorpusStats?,
    ) : Array({Int32, Float64})
      phrase_tids = Array(Int32).new(4)
      phrase_positions = Array(Int32).new(4)
      missing = collect_phrase_tokens(phrase, phrase_tids, phrase_positions)
      return [] of {Int32, Float64} if missing || phrase_tids.empty?

      pcount = phrase_tids.size
      if pcount == 1
        return score_single_tid_idocs(phrase_tids.to_unsafe[0], corpus_stats, 1.0)
      end

      # Fast zero-allocation path for 2-term phrases (both exact slop == 0 and sloppy slop > 0)
      if pcount == 2
        return phrase_2_idocs(
          phrase_tids.to_unsafe[0],
          phrase_tids.to_unsafe[1],
          phrase_positions.to_unsafe[1] - phrase_positions.to_unsafe[0],
          slop,
          corpus_stats,
        )
      end

      # General multi-term phrase fallback
      hits = search_phrase_unlocked(phrase, @live_doc_count, slop, corpus_stats)
      out = Array({Int32, Float64}).new(hits.size)
      hits.each do |did, sc|
        if idoc = @doc_id_to_idoc[did]?
          out << {idoc, sc}
        end
      end
      out.sort! { |a, b| a[0] <=> b[0] }
      out
    end

    private def phrase_2_idocs(
      tid0 : Int32,
      tid1 : Int32,
      rel_off : Int32,
      slop : Int32,
      corpus_stats : CorpusStats?,
    ) : Array({Int32, Float64})
      pl0 = @term_lists.to_unsafe[tid0]
      pl1 = @term_lists.to_unsafe[tid1]
      len0 = pl0.len
      len1 = pl1.len
      return [] of {Int32, Float64} if len0 == 0 || len1 == 0

      n = corpus_stats ? corpus_stats.doc_count : @live_doc_count.to_i64
      avgdl = corpus_stats ? corpus_stats.avgdl : (@total_doc_length.to_f64 / @live_doc_count.to_f64)
      df0 = corpus_stats ? (corpus_stats.df[@terms[tid0]]? || pl0.live_count.to_i64) : pl0.live_count.to_i64
      idf0_k1p1 = compute_idf(n, df0) * (@k1 + 1.0)
      same_tid = (tid0 == tid1)
      idf1_k1p1 = if same_tid
                    0.0
                  else
                    df1 = corpus_stats ? (corpus_stats.df[@terms[tid1]]? || pl1.live_count.to_i64) : pl1.live_count.to_i64
                    compute_idf(n, df1) * (@k1 + 1.0)
                  end
      both_idf = same_tid ? idf0_k1p1 : (idf0_k1p1 + idf1_k1p1)

      one_minus_b = 1.0 - @b
      b_over_avgdl = avgdl > 0.0 ? (@b / avgdl) : 0.0
      k1 = @k1
      dl_limit, k1_dl_ptr, inv_tf1_ptr = ensure_dl_lut(avgdl)

      del = @idoc_deleted.to_unsafe
      no_del = !@has_deletions
      dlens_all = @idoc_lengths.to_unsafe

      if len0 <= len1
        drv_idocs = pl0.idocs_ptr; drv_len = len0
        oth_idocs = pl1.idocs_ptr; oth_len = len1
        swapped = false
      else
        drv_idocs = pl1.idocs_ptr; drv_len = len1
        oth_idocs = pl0.idocs_ptr; oth_len = len0
        swapped = true
      end

      tfs0 = pl0.tfs_ptr; pos0 = pl0.pos_ptr
      tfs1 = pl1.tfs_ptr; pos1 = pl1.pos_ptr
      out = Array({Int32, Float64}).new(Math.min(drv_len, 64))

      cur = 0
      di = 0
      while di < drv_len
        idoc = drv_idocs[di]
        drv_idx = di
        di += 1
        next unless no_del || !del[idoc]

        if cur < oth_len && oth_idocs[cur] < idoc
          step = 1
          while cur + step < oth_len && oth_idocs[cur + step] < idoc
            cur += step
            step <<= 1
          end
          lo = cur
          hi = Math.min(cur + step, oth_len - 1)
          while lo <= hi
            mid = lo + ((hi - lo) >> 1)
            if oth_idocs[mid] < idoc
              lo = mid + 1
            else
              hi = mid - 1
            end
          end
          cur = lo
        end
        break if cur >= oth_len
        next if oth_idocs[cur] != idoc

        p0_idx = swapped ? cur : drv_idx
        p1_idx = swapped ? drv_idx : cur

        tf0 = tfs0[p0_idx]
        tf1 = tfs1[p1_idx]
        matched = if slop == 0
                    if tf0 == 1 && tf1 == 1
                      pos0[p0_idx] + rel_off == pos1[p1_idx]
                    elsif tf0 == 1
                      pl1.has_position_at?(p1_idx, pos0[p0_idx] + rel_off)
                    else
                      ps0 = pos0[p0_idx]
                      ep0 = pl0.extra_positions.to_unsafe
                      found = false
                      k = 0
                      while k < tf0
                        if pl1.has_position_at?(p1_idx, ep0[ps0 + k] + rel_off)
                          found = true
                          break
                        end
                        k += 1
                      end
                      found
                    end
                  else
                    if tf0 == 1 && tf1 == 1
                      p0_v = pos0[p0_idx]
                      p1_v = pos1[p1_idx]
                      p0_v != p1_v && ((p1_v - rel_off) - p0_v).abs <= slop
                    else
                      s0 = uninitialized StaticArray(Int32, 1)
                      s1 = uninitialized StaticArray(Int32, 1)
                      sl0 = if tf0 == 1
                              s0[0] = pos0[p0_idx]
                              Slice.new(s0.to_unsafe, 1)
                            else
                              Slice.new(pl0.extra_positions.to_unsafe + pos0[p0_idx], tf0)
                            end
                      sl1 = if tf1 == 1
                              s1[0] = pos1[p1_idx]
                              Slice.new(s1.to_unsafe, 1)
                            else
                              Slice.new(pl1.extra_positions.to_unsafe + pos1[p1_idx], tf1)
                            end
                      Fulltext.sloppy_phrase_match?([sl0, sl1], [0, rel_off], slop)
                    end
                  end
        next unless matched

        dl = dlens_all[idoc]
        sc = if tf0 == 1 && tf1 == 1 && dl <= dl_limit
               both_idf * inv_tf1_ptr[dl]
             else
               k1_dl = dl <= dl_limit ? k1_dl_ptr[dl] : (avgdl > 0.0 ? k1 * (one_minus_b + b_over_avgdl * dl.to_f64) : k1)
               tf0_f = tf0.to_f64
               v = (idf0_k1p1 * tf0_f) / (tf0_f + k1_dl)
               unless same_tid
                 tf1_f = tf1.to_f64
                 v += (idf1_k1p1 * tf1_f) / (tf1_f + k1_dl)
               end
               v
             end
        out << {idoc, sc}
      end
      out
    end

    private def search_conjunctive_tids(
      tids : Array(Int32),
      limit : Int32,
      corpus_stats : CorpusStats?,
    ) : Array({Int64, Float64})
      tcnt = tids.size
      if tcnt == 1
        return search_disjunctive_tids(tids, limit, corpus_stats)
      end

      if tcnt == 2
        return search_conjunctive_2(tids.to_unsafe[0], tids.to_unsafe[1], limit, corpus_stats)
      end

      n = corpus_stats ? corpus_stats.doc_count : @live_doc_count.to_i64
      avgdl = corpus_stats ? corpus_stats.avgdl : (@total_doc_length.to_f64 / @live_doc_count.to_f64)
      one_minus_b = 1.0 - @b
      b_over_avgdl = avgdl > 0.0 ? (@b / avgdl) : 0.0
      k1 = @k1
      k1_plus_1 = k1 + 1.0
      dl_limit, k1_dl_ptr, inv_tf1_ptr = ensure_dl_lut(avgdl)

      del = @idoc_deleted.to_unsafe
      no_del = !@has_deletions
      dids_all = @idoc_to_doc_id.to_unsafe
      dlens_all = @idoc_lengths.to_unsafe
      all_lists = @term_lists.to_unsafe
      tids_ptr = tids.to_unsafe

      # Zero-allocation stack path for typical queries (<= 16 terms)
      if tcnt <= 16
        s_tids = uninitialized StaticArray(Int32, 16)
        s_lists = uninitialized StaticArray(TermPostingList, 16)
        s_idfs = uninitialized StaticArray(Float64, 16)
        s_curs = uninitialized StaticArray(Int32, 16)

        st = s_tids.to_unsafe
        sl = s_lists.to_unsafe
        si = s_idfs.to_unsafe
        sc = s_curs.to_unsafe

        # Insertion sort terms by ascending posting list length
        i = 0
        while i < tcnt
          tid = tids_ptr[i]
          pl = all_lists[tid]
          return [] of {Int64, Float64} if pl.len == 0
          plen = pl.len
          j = i
          while j > 0 && sl[j - 1].len > plen
            sl[j] = sl[j - 1]
            st[j] = st[j - 1]
            j -= 1
          end
          sl[j] = pl
          st[j] = tid
          sc[i] = 0
          i += 1
        end

        sum_idf_k1p1 = 0.0
        all_max_tf1 = true
        i = 0
        while i < tcnt
          tid = st[i]
          pl = sl[i]
          df = corpus_stats ? (corpus_stats.df[@terms[tid]]? || pl.live_count.to_i64) : pl.live_count.to_i64
          v = compute_idf(n, df) * k1_plus_1
          si[i] = v
          sum_idf_k1p1 += v
          all_max_tf1 = false if pl.max_tf > 1
          i += 1
        end

        driver = sl[0]
        d_idocs = driver.idocs_ptr
        d_tfs = driver.tfs_ptr
        d_len = driver.len

        heap = @top_heap
        heap.clear
        min_score = -Float64::INFINITY
        fast_tf1 = all_max_tf1 && @max_doc_len <= dl_limit

        di = 0
        while di < d_len
          idoc = d_idocs[di]
          tf0_i = d_tfs[di]
          di += 1
          next unless no_del || !del[idoc]

          all_have = true
          li = 1
          while li < tcnt
            pl = sl[li]
            arr = pl.idocs_ptr
            alen = pl.len
            cur = sc[li]
            if cur < alen && arr[cur] < idoc
              step = 1
              while cur + step < alen && arr[cur + step] < idoc
                cur += step
                step <<= 1
              end
              lo = cur
              hi = Math.min(cur + step, alen - 1)
              while lo <= hi
                mid = lo + ((hi - lo) >> 1)
                if arr[mid] < idoc
                  lo = mid + 1
                else
                  hi = mid - 1
                end
              end
              cur = lo
              sc[li] = cur
            end
            if cur >= alen || arr[cur] != idoc
              all_have = false
              break
            end
            li += 1
          end
          next unless all_have

          dl = dlens_all[idoc]
          score = if fast_tf1
                    sum_idf_k1p1 * inv_tf1_ptr[dl]
                  else
                    k1_dl = dl <= dl_limit ? k1_dl_ptr[dl] : (avgdl > 0.0 ? k1 * (one_minus_b + b_over_avgdl * dl.to_f64) : k1)
                    tf0 = tf0_i.to_f64
                    acc_s = (si[0] * tf0) / (tf0 + k1_dl)
                    li = 1
                    while li < tcnt
                      tfi = sl[li].tfs_ptr[sc[li]].to_f64
                      acc_s += (si[li] * tfi) / (tfi + k1_dl)
                      li += 1
                    end
                    acc_s
                  end

          if heap.size < limit || score >= min_score
            min_score = top_k_push(heap, limit, dids_all[idoc], score, min_score)
          end
        end

        return top_k_finish(heap)
      end

      # Fallback for > 16 terms
      lists = Array(TermPostingList).new(tcnt) { |i| @term_lists[tids[i]] }
      order = Array(Int32).new(tcnt) { |i| i }
      order.sort! { |a, b| lists[a].len <=> lists[b].len }

      sorted_lists = Array(TermPostingList).new(tcnt) { |i| lists[order[i]] }
      idfs = Array(Float64).new(tcnt) do |i|
        tid = tids[order[i]]
        pl = sorted_lists[i]
        df = corpus_stats ? (corpus_stats.df[@terms[tid]]? || pl.live_count.to_i64) : pl.live_count.to_i64
        compute_idf(n, df) * k1_plus_1
      end

      lptr = sorted_lists.to_unsafe
      idf_ptr = idfs.to_unsafe
      cursors = Array(Int32).new(tcnt, 0)
      cptr = cursors.to_unsafe

      driver = sorted_lists[0]
      d_idocs = driver.idocs_ptr
      d_tfs = driver.tfs_ptr
      d_len = driver.len

      heap = @top_heap
      heap.clear
      min_score = -Float64::INFINITY

      di = 0
      while di < d_len
        idoc = d_idocs[di]
        tf0 = d_tfs[di].to_f64
        di += 1
        next unless no_del || !del[idoc]

        all_have = true
        li = 1
        while li < tcnt
          pl = lptr[li]
          arr = pl.idocs_ptr
          alen = pl.len
          cur = cptr[li]
          if cur < alen && arr[cur] < idoc
            step = 1
            while cur + step < alen && arr[cur + step] < idoc
              cur += step
              step <<= 1
            end
            lo = cur
            hi = Math.min(cur + step, alen - 1)
            while lo <= hi
              mid = lo + ((hi - lo) >> 1)
              if arr[mid] < idoc
                lo = mid + 1
              else
                hi = mid - 1
              end
            end
            cur = lo
            cptr[li] = cur
          end
          if cur >= alen || arr[cur] != idoc
            all_have = false
            break
          end
          li += 1
        end
        next unless all_have

        dl = dlens_all[idoc]
        k1_dl = dl <= dl_limit ? k1_dl_ptr[dl] : (avgdl > 0.0 ? k1 * (one_minus_b + b_over_avgdl * dl.to_f64) : k1)

        score = (idf_ptr[0] * tf0) / (tf0 + k1_dl)
        li = 1
        while li < tcnt
          tfi = lptr[li].tfs_ptr[cptr[li]].to_f64
          score += (idf_ptr[li] * tfi) / (tfi + k1_dl)
          li += 1
        end

        min_score = top_k_push(heap, limit, dids_all[idoc], score, min_score)
      end

      top_k_finish(heap)
    end

    # Zero-allocation 2-term conjunctive (AND) register fast path.
    private def search_conjunctive_2(
      tid0 : Int32,
      tid1 : Int32,
      limit : Int32,
      corpus_stats : CorpusStats?,
    ) : Array({Int64, Float64})
      pl0 = @term_lists.to_unsafe[tid0]
      pl1 = @term_lists.to_unsafe[tid1]
      if pl0.len > pl1.len
        tid0, tid1 = tid1, tid0
        pl0, pl1 = pl1, pl0
      end
      d_len = pl0.len
      o_len = pl1.len
      return [] of {Int64, Float64} if d_len == 0 || o_len == 0

      n = corpus_stats ? corpus_stats.doc_count : @live_doc_count.to_i64
      avgdl = corpus_stats ? corpus_stats.avgdl : (@total_doc_length.to_f64 / @live_doc_count.to_f64)
      one_minus_b = 1.0 - @b
      b_over_avgdl = avgdl > 0.0 ? (@b / avgdl) : 0.0
      k1 = @k1
      k1_plus_1 = k1 + 1.0
      dl_limit, k1_dl_ptr, inv_tf1_ptr = ensure_dl_lut(avgdl)

      df0 = corpus_stats ? (corpus_stats.df[@terms[tid0]]? || pl0.live_count.to_i64) : pl0.live_count.to_i64
      df1 = corpus_stats ? (corpus_stats.df[@terms[tid1]]? || pl1.live_count.to_i64) : pl1.live_count.to_i64
      idf0_k1p1 = compute_idf(n, df0) * k1_plus_1
      idf1_k1p1 = compute_idf(n, df1) * k1_plus_1
      both_idf = idf0_k1p1 + idf1_k1p1

      del = @idoc_deleted.to_unsafe
      no_del = !@has_deletions
      dids_all = @idoc_to_doc_id.to_unsafe
      dlens_all = @idoc_lengths.to_unsafe

      d_idocs = pl0.idocs_ptr
      d_tfs = pl0.tfs_ptr
      o_idocs = pl1.idocs_ptr
      o_tfs = pl1.tfs_ptr

      heap = @top_heap
      heap.clear
      min_score = -Float64::INFINITY

      cur = 0
      di = 0
      while di < d_len
        idoc = d_idocs[di]
        tf0_i = d_tfs[di]
        di += 1
        next unless no_del || !del[idoc]

        if cur < o_len && o_idocs[cur] < idoc
          step = 1
          while cur + step < o_len && o_idocs[cur + step] < idoc
            cur += step
            step <<= 1
          end
          lo = cur
          hi = Math.min(cur + step, o_len - 1)
          while lo <= hi
            mid = lo + ((hi - lo) >> 1)
            if o_idocs[mid] < idoc
              lo = mid + 1
            else
              hi = mid - 1
            end
          end
          cur = lo
        end
        break if cur >= o_len
        next if o_idocs[cur] != idoc

        tf1_i = o_tfs[cur]
        dl = dlens_all[idoc]
        score = if tf0_i == 1 && tf1_i == 1 && dl <= dl_limit
                  both_idf * inv_tf1_ptr[dl]
                else
                  k1_dl = dl <= dl_limit ? k1_dl_ptr[dl] : (avgdl > 0.0 ? k1 * (one_minus_b + b_over_avgdl * dl.to_f64) : k1)
                  tf0 = tf0_i.to_f64
                  tf1 = tf1_i.to_f64
                  (idf0_k1p1 * tf0) / (tf0 + k1_dl) + (idf1_k1p1 * tf1) / (tf1 + k1_dl)
                end
        if heap.size < limit || score >= min_score
          min_score = top_k_push(heap, limit, dids_all[idoc], score, min_score)
        end
      end

      top_k_finish(heap)
    end

    # Zero-allocation Bytes lookup in the term dictionary; returns term_id >= 0 if active, else -1.
    @[AlwaysInline]
    private def lookup_term_id_bytes(bytes : Bytes) : Int32
      bptr = @term_buckets.to_unsafe
      hptr = @term_hashes.to_unsafe
      tptr = @terms.to_unsafe
      aptr = @term_active.to_unsafe
      mask = @term_mask
      ptr = bytes.to_unsafe
      len = bytes.size
      h = hash_term_bytes(ptr, len)
      slot = (h & mask.to_u64).to_i32

      loop do
        entry = bptr[slot]
        return -1 if entry == 0
        tid = entry - 1
        if hptr[tid] == h
          s = tptr[tid]
          if s.bytesize == len && (len == 0 || fast_bytes_eq?(s.to_unsafe, ptr, len))
            return aptr[tid] ? tid : -1
          end
        end
        slot = (slot + 1) & mask
      end
    end

    # Looks up `bytes` in the dictionary without allocating a `String`; only allocates
    # a `String` when inserting a genuinely new term. Returns `-1` if dropped by `max_terms`.
    @[AlwaysInline]
    private def get_or_insert_term_id(bytes : Bytes, max_terms : Int64?) : Int32
      bptr = @term_buckets.to_unsafe
      hptr = @term_hashes.to_unsafe
      tptr = @terms.to_unsafe
      aptr = @term_active.to_unsafe
      mask = @term_mask
      ptr = bytes.to_unsafe
      len = bytes.size
      h = hash_term_bytes(ptr, len)
      slot = (h & mask.to_u64).to_i32

      loop do
        entry = bptr[slot]
        if entry == 0
          if tcap = max_terms
            if @active_term_count.to_i64 >= tcap
              @dropped_terms_count += 1_i64
              return -1
            end
          end

          tid = @terms.size
          @terms << String.new(bytes)
          @term_lists << TermPostingList.new
          @term_active << true
          @term_hashes << h
          @add_term_epoch << 0_u32
          @add_term_slot << 0
          @active_term_count += 1
          @sorted_terms_dirty = true
          bptr[slot] = tid + 1

          if @terms.size * 10 >= @term_buckets.size * 6
            rehash_terms(@term_buckets.size << 1)
          end
          return tid
        end

        tid = entry - 1
        if hptr[tid] == h
          s = tptr[tid]
          if s.bytesize == len && (len == 0 || fast_bytes_eq?(s.to_unsafe, ptr, len))
            unless aptr[tid]
              if tcap = max_terms
                if @active_term_count.to_i64 >= tcap
                  @dropped_terms_count += 1_i64
                  return -1
                end
              end
              aptr[tid] = true
              @active_term_count += 1
            end
            return tid
          end
        end

        slot = (slot + 1) & mask
      end
    end

    @[AlwaysInline]
    private def fast_bytes_eq?(a : Pointer(UInt8), b : Pointer(UInt8), len : Int32) : Bool
      i = 0
      while i + 8 <= len
        return false if (a + i).as(Pointer(UInt64)).value != (b + i).as(Pointer(UInt64)).value
        i += 8
      end
      if i + 4 <= len
        return false if (a + i).as(Pointer(UInt32)).value != (b + i).as(Pointer(UInt32)).value
        i += 4
      end
      while i < len
        return false if a[i] != b[i]
        i += 1
      end
      true
    end

    private def rehash_terms(new_cap : Int32) : Nil
      new_buckets = Array(Int32).new(new_cap, 0)
      bptr = new_buckets.to_unsafe
      hptr = @term_hashes.to_unsafe
      mask = new_cap - 1
      n = @terms.size
      i = 0
      while i < n
        slot = (hptr[i] & mask.to_u64).to_i32
        while bptr[slot] != 0
          slot = (slot + 1) & mask
        end
        bptr[slot] = i + 1
        i += 1
      end
      @term_buckets = new_buckets
      @term_mask = mask
    end

    @[AlwaysInline]
    private def hash_term_bytes(ptr : Pointer(UInt8), len : Int32) : UInt64
      h = 0xcbf29ce484222325_u64 ^ len.to_u64
      i = 0
      while i + 8 <= len
        w = (ptr + i).as(Pointer(UInt64)).value
        h = (h ^ w) &* 0xbf58476d1ce4e5b9_u64
        h ^= h >> 31
        i += 8
      end
      if i + 4 <= len
        w4 = (ptr + i).as(Pointer(UInt32)).value.to_u64
        h = (h ^ w4) &* 0xbf58476d1ce4e5b9_u64
        h ^= h >> 31
        i += 4
      end
      while i < len
        h = (h ^ ptr[i].to_u64) &* 0x100000001b3_u64
        i += 1
      end
      h ^= h >> 33
      h &*= 0xff51afd7ed558ccd_u64
      h ^= h >> 33
      h
    end

    @[AlwaysInline]
    private def compute_idf(n : Int64, df : Int64) : Float64
      Math.log(1.0 + (n - df + 0.5) / (df + 0.5))
    end

    # Returns true if `a` is WORSE than `b` (min-heap puts worst element at index 0).
    # Ranking order: higher score is better; on tie, smaller doc_id is better.
    @[AlwaysInline]
    private def worse_hit?(a : {Int64, Float64}, b : {Int64, Float64}) : Bool
      a[1] < b[1] || (a[1] == b[1] && a[0] > b[0])
    end

    @[AlwaysInline]
    private def top_k_push(
      heap : Array({Int64, Float64}),
      limit : Int32,
      doc_id : Int64,
      score : Float64,
      min_score : Float64,
    ) : Float64
      if heap.size < limit
        item = {doc_id, score}
        heap << item
        ptr = heap.to_unsafe
        idx = heap.size - 1
        while idx > 0
          parent = (idx - 1) >> 1
          p_item = ptr[parent]
          if worse_hit?(item, p_item)
            ptr[idx] = p_item
            idx = parent
          else
            break
          end
        end
        ptr[idx] = item
        return heap.size == limit ? ptr[0][1] : min_score
      end

      return min_score if score < min_score
      ptr = heap.to_unsafe
      top = ptr[0]
      item = {doc_id, score}
      return min_score unless worse_hit?(top, item)

      # Replace worst element at root and sift down
      n = heap.size
      idx = 0
      half = n >> 1
      while idx < half
        left = (idx << 1) + 1
        right = left + 1
        worst = left
        worst_item = ptr[left]
        if right < n
          r_item = ptr[right]
          if worse_hit?(r_item, worst_item)
            worst = right
            worst_item = r_item
          end
        end
        if worse_hit?(worst_item, item)
          ptr[idx] = worst_item
          idx = worst
        else
          break
        end
      end
      ptr[idx] = item
      ptr[0][1]
    end

    private def top_k_finish(heap : Array({Int64, Float64})) : Array({Int64, Float64})
      n = heap.size
      return [] of {Int64, Float64} if n == 0
      out = Array({Int64, Float64}).new(n) { |i| heap.to_unsafe[i] }
      out.sort! do |a, b|
        cmp = b[1] <=> a[1]
        cmp != 0 ? cmp : (a[0] <=> b[0])
      end
      out
    end
  end
end
