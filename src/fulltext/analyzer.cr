module Fulltext
  # Text analyzer performing Unicode lowercase normalization, alphanumeric
  # tokenization, optional English stop-word filtering, minimum token length
  # filtering, and lightweight Porter-inspired English suffix stemming.
  #
  # Uses a zero-allocation ASCII fast path and falls back automatically to full
  # Unicode handling when non-ASCII bytes are encountered. Token positions
  # preserve gaps across removed stop words and short tokens so positional
  # phrase queries remain accurate.
  #
  # ```
  # analyzer = Fulltext::Analyzer.new
  # analyzer.tokenize("The quick brown foxes are jumping")
  # # => ["quick", "brown", "fox", "jump"]
  #
  # analyzer.tokenize_with_positions("The fast streaming engine in Crystal")
  # # => [{"fast", 1}, {"stream", 2}, {"engin", 3}, {"crystal", 5}]
  # ```
  class Analyzer
    # Standard English stop words excluded when `remove_stopwords` is enabled.
    DEFAULT_STOPWORDS = Set{
      "a", "about", "above", "after", "again", "against", "all", "am", "an",
      "and", "any", "are", "as", "at", "be", "because", "been", "before",
      "being", "below", "between", "both", "but", "by", "can", "did", "do",
      "does", "doing", "down", "during", "each", "few", "for", "from",
      "further", "had", "has", "have", "having", "he", "her", "here", "hers",
      "herself", "him", "himself", "his", "how", "i", "if", "in", "into",
      "is", "it", "its", "itself", "just", "me", "more", "most", "my",
      "myself", "no", "nor", "not", "now", "of", "off", "on", "once", "only",
      "or", "other", "our", "ours", "ourselves", "out", "over", "own", "same",
      "she", "should", "so", "some", "such", "than", "that", "the", "their",
      "theirs", "them", "themselves", "then", "there", "these", "they",
      "this", "those", "through", "to", "too", "under", "until", "up", "very",
      "was", "we", "were", "what", "when", "where", "which", "while", "who",
      "whom", "why", "will", "with", "you", "your", "yours", "yourself",
      "yourselves",
    }

    # Compact zero-allocation byte-slice lookup table for stop words.
    private class StopwordTable
      getter max_len : Int32

      @entries : Array(Bytes)
      @hashes : Array(UInt64)
      @buckets : Array(Int32)
      @mask : Int32

      def initialize(words : Set(String))
        @entries = Array(Bytes).new(words.size)
        @hashes = Array(UInt64).new(words.size)
        max_l = 0
        words.each do |w|
          b = w.to_slice
          @entries << b
          @hashes << StopwordTable.hash_bytes(b.to_unsafe, b.size)
          max_l = b.size if b.size > max_l
        end
        @max_len = max_l

        cap = 16
        while cap < words.size * 3
          cap <<= 1
        end
        @buckets = Array(Int32).new(cap, 0)
        @mask = cap - 1
        bptr = @buckets.to_unsafe
        hptr = @hashes.to_unsafe
        i = 0
        n = @entries.size
        while i < n
          slot = (hptr[i] & @mask.to_u64).to_i32
          while bptr[slot] != 0
            slot = (slot + 1) & @mask
          end
          bptr[slot] = i + 1
          i += 1
        end
      end

      @[AlwaysInline]
      def includes_bytes?(ptr : Pointer(UInt8), len : Int32) : Bool
        return false if len == 0 || len > @max_len
        h = StopwordTable.hash_bytes(ptr, len)
        bptr = @buckets.to_unsafe
        hptr = @hashes.to_unsafe
        eptr = @entries.to_unsafe
        mask = @mask
        slot = (h & mask.to_u64).to_i32
        loop do
          entry = bptr[slot]
          return false if entry == 0
          idx = entry - 1
          if hptr[idx] == h
            eb = eptr[idx]
            return true if eb.size == len && eb.to_unsafe.memcmp(ptr, len) == 0
          end
          slot = (slot + 1) & mask
        end
      end

      @[AlwaysInline]
      def self.hash_bytes(ptr : Pointer(UInt8), len : Int32) : UInt64
        h = 0xcbf29ce484222325_u64 ^ len.to_u64
        i = 0
        while i < len
          h = (h ^ ptr[i].to_u64) &* 0x100000001b3_u64
          i += 1
        end
        h ^= h >> 33
        h &*= 0xff51afd7ed558ccd_u64
        h ^= h >> 33
        h
      end
    end

    private DEFAULT_STOPWORD_TABLE = StopwordTable.new(DEFAULT_STOPWORDS)

    # 256-byte ASCII character class table:
    #   0 = delimiter / non-alnum
    #   1 = lowercase a-z or digit 0-9
    #   2 = uppercase A-Z
    private ASCII_CLASS = Slice(UInt8).new(256) do |i|
      if (i >= 0x61 && i <= 0x7A) || (i >= 0x30 && i <= 0x39)
        1_u8
      elsif i >= 0x41 && i <= 0x5A
        2_u8
      else
        0_u8
      end
    end

    # Returns `true` if stop words in `#stopwords` are filtered out during analysis.
    getter? remove_stopwords : Bool

    # Returns `true` if English suffix stemming is applied during analysis.
    getter? stem : Bool

    # Set of lowercased stop words excluded when `#remove_stopwords?` is `true`.
    getter stopwords : Set(String)

    # Minimum token length (in bytes for ASCII, characters for Unicode) required
    # for a token to be emitted.
    getter min_token_length : Int32

    @sw_table : StopwordTable

    # Creates a new `Analyzer` with configurable normalization pipeline stages.
    #
    # - `remove_stopwords`: omit tokens present in `stopwords` (default: `true`).
    # - `stem`: apply Porter-inspired English suffix stemming (default: `true`).
    # - `stopwords`: stop-word set to filter when `remove_stopwords` is `true`
    #   (default: `DEFAULT_STOPWORDS`).
    # - `min_token_length`: minimum token length to retain (default: `1`).
    def initialize(
      @remove_stopwords : Bool = true,
      @stem : Bool = true,
      @stopwords : Set(String) = DEFAULT_STOPWORDS,
      @min_token_length : Int32 = 1,
    )
      @sw_table = @stopwords.same?(DEFAULT_STOPWORDS) ? DEFAULT_STOPWORD_TABLE : StopwordTable.new(@stopwords)
    end

    # :nodoc:
    protected def each_raw_ascii_token_bytes(text : String, & : Bytes, Int32 ->) : Nil
      src = text.to_unsafe
      slen = text.bytesize
      cls = ASCII_CLASS.to_unsafe
      stack_buf = uninitialized UInt8[256]
      heap_buf : Bytes? = nil
      buf_ptr = stack_buf.to_unsafe
      buf_cap = 256

      pos = 0
      i = 0
      while i < slen
        c = cls[src[i]]
        if c == 0_u8
          i += 1
          next
        end

        start = i
        has_upper = c
        i += 1
        while i < slen
          c2 = cls[src[i]]
          break if c2 == 0_u8
          has_upper |= c2
          i += 1
        end

        tlen = i - start
        if (has_upper & 2_u8) == 0_u8
          yield Slice.new(src + start, tlen), pos
        else
          if tlen > buf_cap
            new_cap = buf_cap * 2
            new_cap = tlen if new_cap < tlen
            nb = Bytes.new(new_cap)
            heap_buf = nb
            buf_ptr = nb.to_unsafe
            buf_cap = new_cap
          end
          j = 0
          while j < tlen
            ch = src[start + j]
            buf_ptr[j] = (ch &- 0x41_u8) <= 25_u8 ? (ch | 0x20_u8) : ch
            j += 1
          end
          yield Slice.new(buf_ptr, tlen), pos
        end
        pos += 1
      end
    end

    # :nodoc:
    @[AlwaysInline]
    protected def stopword_bytes?(ptr : Pointer(UInt8), len : Int32) : Bool
      @remove_stopwords && @sw_table.includes_bytes?(ptr, len)
    end

    # Zero-allocation single-pass analyzer yielding `(term_bytes, original_pos)`
    # where `term_bytes` is a temporary slice valid for the duration of the block.
    # Uses a fast byte-scanning ASCII path and falls back to full Unicode handling
    # when non-ASCII bytes are encountered.
    def each_analyzed_term_bytes(text : String, & : Bytes, Int32 ->) : Nil
      if text.ascii_only?
        each_analyzed_ascii_ptr(text.to_unsafe, text.bytesize) { |b, pos| yield b, pos }
      else
        each_raw_token_unicode(text) do |raw, pos|
          next if raw.size < @min_token_length
          next if @remove_stopwords && @stopwords.includes?(raw)
          term = @stem ? stem_word(raw) : raw
          yield term.to_slice, pos unless term.empty?
        end
      end
    end

    # Zero-allocation overload operating directly on UTF-8 `Bytes` (avoids
    # allocating a `String` per row when indexing raw byte buffers).
    def each_analyzed_term_bytes(bytes : Bytes, & : Bytes, Int32 ->) : Nil
      ptr = bytes.to_unsafe
      slen = bytes.size
      ascii = true
      i = 0
      while i < slen
        if (ptr[i] & 0x80_u8) != 0_u8
          ascii = false
          break
        end
        i += 1
      end
      if ascii
        each_analyzed_ascii_ptr(ptr, slen) { |b, pos| yield b, pos }
      else
        each_analyzed_term_bytes(String.new(bytes)) { |b, pos| yield b, pos }
      end
    end

    # Zero-allocation ASCII fast path: scans raw bytes in a single pass,
    # lowercasing into a stack buffer, filtering stop words without allocating,
    # and stemming in-place.
    @[AlwaysInline]
    private def each_analyzed_ascii_ptr(src : Pointer(UInt8), slen : Int32, & : Bytes, Int32 ->) : Nil
      stack_buf = uninitialized UInt8[256]
      heap_buf : Bytes? = nil
      buf_ptr = stack_buf.to_unsafe
      buf_cap = 256

      pos = 0
      i = 0
      min_len = @min_token_length
      rem_sw = @remove_stopwords
      do_stem = @stem
      sw = @sw_table

      while i < slen
        # Skip non-alphanumeric bytes
        b = src[i]
        unless ascii_alnum?(b)
          i += 1
          next
        end

        # Scan alphanumeric token; avoid copying when already lowercase and not stemming
        start = i
        has_upper = false
        while i < slen
          ch = src[i]
          if (ch >= 0x61_u8 && ch <= 0x7A_u8) || (ch >= 0x30_u8 && ch <= 0x39_u8)
            i += 1
          elsif ch >= 0x41_u8 && ch <= 0x5A_u8
            has_upper = true
            i += 1
          else
            break
          end
        end

        tlen = i - start
        tok_pos = pos
        pos += 1

        next if tlen < min_len

        if !has_upper && !do_stem
          tok_ptr = src + start
          next if rem_sw && sw.includes_bytes?(tok_ptr, tlen)
          yield Slice.new(tok_ptr, tlen), tok_pos
        else
          if tlen > buf_cap
            new_cap = buf_cap * 2
            new_cap = tlen if new_cap < tlen
            nb = Bytes.new(new_cap)
            heap_buf = nb
            buf_ptr = nb.to_unsafe
            buf_cap = new_cap
          end
          if has_upper
            j = 0
            while j < tlen
              c = src[start + j]
              buf_ptr[j] = (c >= 0x41_u8 && c <= 0x5A_u8) ? (c | 0x20_u8) : c
              j += 1
            end
          else
            buf_ptr.copy_from(src + start, tlen)
          end
          next if rem_sw && sw.includes_bytes?(buf_ptr, tlen)
          final_len = do_stem ? stem_bytes_in_place(buf_ptr, tlen) : tlen
          if final_len > 0
            yield Slice.new(buf_ptr, final_len), tok_pos
          end
        end
      end
    end

    # Analyzes `text` and returns the sequence of normalized terms.
    def tokenize(text : String) : Array(String)
      tokens = [] of String
      each_analyzed_term_bytes(text) do |term_bytes, _pos|
        tokens << String.new(term_bytes)
      end
      tokens
    end

    # Analyzes `text` and returns `{term, position}` pairs where `position` is
    # the zero-based original token index (preserving gaps across removed stop
    # words for accurate positional phrase matching).
    def tokenize_with_positions(text : String) : Array({String, Int32})
      tokens = [] of {String, Int32}
      each_analyzed_term_bytes(text) do |term_bytes, pos|
        tokens << {String.new(term_bytes), pos}
      end
      tokens
    end

    # :nodoc:
    protected def each_normalized_prefix_bytes(text : String, & : Bytes ->) : Nil
      if text.ascii_only?
        src = text.to_unsafe
        slen = text.bytesize
        stack_buf = uninitialized UInt8[256]
        heap_buf : Bytes? = nil
        buf_ptr = stack_buf.to_unsafe
        buf_cap = 256
        i = 0
        while i < slen
          unless ascii_alnum?(src[i])
            i += 1
            next
          end
          start = i
          has_upper = false
          while i < slen
            ch = src[i]
            if (ch >= 0x61_u8 && ch <= 0x7A_u8) || (ch >= 0x30_u8 && ch <= 0x39_u8)
              i += 1
            elsif ch >= 0x41_u8 && ch <= 0x5A_u8
              has_upper = true
              i += 1
            else
              break
            end
          end
          tlen = i - start
          if !has_upper
            yield Slice.new(src + start, tlen)
          else
            if tlen > buf_cap
              new_cap = buf_cap * 2
              new_cap = tlen if new_cap < tlen
              nb = Bytes.new(new_cap)
              heap_buf = nb
              buf_ptr = nb.to_unsafe
              buf_cap = new_cap
            end
            j = 0
            while j < tlen
              c = src[start + j]
              buf_ptr[j] = (c >= 0x41_u8 && c <= 0x5A_u8) ? (c | 0x20_u8) : c
              j += 1
            end
            yield Slice.new(buf_ptr, tlen)
          end
        end
      else
        each_raw_token_unicode(text) do |raw, _pos|
          yield raw.to_slice unless raw.empty?
        end
      end
    end

    # Splits and lowercases `text` into alphanumeric prefix tokens without
    # stemming or stop-word removal (used for prefix queries).
    def normalize_prefixes(text : String) : Array(String)
      prefixes = [] of String
      if text.ascii_only?
        src = text.to_unsafe
        slen = text.bytesize
        stack_buf = uninitialized UInt8[256]
        i = 0
        while i < slen
          unless ascii_alnum?(src[i])
            i += 1
            next
          end
          start = i
          while i < slen && ascii_alnum?(src[i])
            i += 1
          end
          tlen = i - start
          if tlen <= 256
            j = 0
            while j < tlen
              c = src[start + j]
              stack_buf[j] = (c >= 0x41_u8 && c <= 0x5A_u8) ? (c | 0x20_u8) : c
              j += 1
            end
            prefixes << String.new(Slice.new(stack_buf.to_unsafe, tlen))
          else
            prefixes << text.byte_slice(start, tlen).downcase
          end
        end
      else
        each_raw_token_unicode(text) do |raw, _pos|
          prefixes << raw unless raw.empty?
        end
      end
      prefixes
    end

    # Lightweight Porter-inspired English suffix stemmer.
    def stem_word(word : String) : String
      return word if word.size <= 2
      if word.ascii_only?
        len = word.bytesize
        if len <= 256
          buf = uninitialized UInt8[256]
          buf.to_unsafe.copy_from(word.to_unsafe, len)
          new_len = stem_bytes_in_place(buf.to_unsafe, len)
          if new_len == len && buf.to_unsafe.memcmp(word.to_unsafe, len) == 0
            return word
          end
          return String.new(Slice.new(buf.to_unsafe, new_len))
        else
          heap_buf = Bytes.new(len)
          heap_buf.to_unsafe.copy_from(word.to_unsafe, len)
          new_len = stem_bytes_in_place(heap_buf.to_unsafe, len)
          return String.new(heap_buf[0, new_len])
        end
      end

      stem_word_unicode(word)
    end

    @[AlwaysInline]
    private def ascii_alnum?(b : UInt8) : Bool
      (b >= 0x61_u8 && b <= 0x7A_u8) ||
        (b >= 0x41_u8 && b <= 0x5A_u8) ||
        (b >= 0x30_u8 && b <= 0x39_u8)
    end

    @[AlwaysInline]
    private def ends_with2?(buf : Pointer(UInt8), len : Int32, c0 : UInt8, c1 : UInt8) : Bool
      len >= 2 && buf[len - 2] == c0 && buf[len - 1] == c1
    end

    @[AlwaysInline]
    private def ends_with3?(buf : Pointer(UInt8), len : Int32, c0 : UInt8, c1 : UInt8, c2 : UInt8) : Bool
      len >= 3 && buf[len - 3] == c0 && buf[len - 2] == c1 && buf[len - 1] == c2
    end

    @[AlwaysInline]
    private def ends_with4?(buf : Pointer(UInt8), len : Int32, c0 : UInt8, c1 : UInt8, c2 : UInt8, c3 : UInt8) : Bool
      len >= 4 && buf[len - 4] == c0 && buf[len - 3] == c1 && buf[len - 2] == c2 && buf[len - 1] == c3
    end

    @[AlwaysInline]
    private def contains_vowel_bytes?(buf : Pointer(UInt8), len : Int32) : Bool
      i = 0
      while i < len
        b = buf[i]
        return true if b == 0x61_u8 || b == 0x65_u8 || b == 0x69_u8 || b == 0x6F_u8 || b == 0x75_u8
        return true if b == 0x79_u8 && i > 0
        i += 1
      end
      false
    end

    @[AlwaysInline]
    private def ascii_consonant?(b : UInt8) : Bool
      b >= 0x61_u8 && b <= 0x7A_u8 &&
        b != 0x61_u8 && b != 0x65_u8 && b != 0x69_u8 && b != 0x6F_u8 && b != 0x75_u8
    end

    @[AlwaysInline]
    private def reduce_double_consonant_bytes(buf : Pointer(UInt8), len : Int32) : Int32
      return len if len < 4
      last = buf[len - 1]
      if last == buf[len - 2] && ascii_consonant?(last) && last != 0x6C_u8 && last != 0x73_u8 && last != 0x7A_u8
        len - 1
      else
        len
      end
    end

    # :nodoc:
    protected def stem_bytes_in_place(buf : Pointer(UInt8), len : Int32) : Int32
      return len if len <= 2

      # Step 1a: Plurals
      if buf[len - 1] == 0x73_u8                                                # 's'
        if len > 4 && ends_with4?(buf, len, 0x73_u8, 0x73_u8, 0x65_u8, 0x73_u8) # "sses"
          len -= 2
        elsif len > 3 && ends_with3?(buf, len, 0x69_u8, 0x65_u8, 0x73_u8) # "ies"
          len -= 2
        elsif len > 4 && buf[len - 2] == 0x65_u8 && (
                buf[len - 3] == 0x78_u8 ||                                                        # "xes"
                buf[len - 3] == 0x7A_u8 ||                                                        # "zes"
                (buf[len - 3] == 0x68_u8 && (buf[len - 4] == 0x63_u8 || buf[len - 4] == 0x73_u8)) # "ches"/"shes"
              )
          len -= 2
        elsif len > 3
          prev = buf[len - 2]
          if prev != 0x73_u8 && prev != 0x75_u8 && prev != 0x69_u8 # !ss, !us, !is
            len -= 1
          end
        end
      end

      # Step 1b: Past tense / progressive (-eed, -ed, -ing)
      last = buf[len - 1]
      if last == 0x64_u8                                    # 'd'
        if ends_with3?(buf, len, 0x65_u8, 0x65_u8, 0x64_u8) # "eed"
          base_len = len - 3
          len -= 1 if base_len >= 2 && contains_vowel_bytes?(buf, base_len)
        elsif ends_with2?(buf, len, 0x65_u8, 0x64_u8) # "ed"
          base_len = len - 2
          if base_len >= 2 && contains_vowel_bytes?(buf, base_len)
            len = reduce_double_consonant_bytes(buf, base_len)
          end
        end
      elsif last == 0x67_u8 && ends_with3?(buf, len, 0x69_u8, 0x6E_u8, 0x67_u8) # "ing"
        base_len = len - 3
        if base_len >= 2 && contains_vowel_bytes?(buf, base_len)
          len = reduce_double_consonant_bytes(buf, base_len)
        end
      end

      # Step 2: Common derivational suffixes (dispatched on trailing byte)
      if len >= 6
        case buf[len - 1]
        when 0x6C_u8 # 'l' -> "ational"
          if len >= 10 &&
             buf[len - 7] == 0x61_u8 && buf[len - 6] == 0x74_u8 && buf[len - 5] == 0x69_u8 &&
             buf[len - 4] == 0x6F_u8 && buf[len - 3] == 0x6E_u8 && buf[len - 2] == 0x61_u8
            len -= 5 if contains_vowel_bytes?(buf, len - 7)
          end
        when 0x6E_u8 # 'n' -> "ization" | "ation"
          if len >= 10 &&
             buf[len - 7] == 0x69_u8 && buf[len - 6] == 0x7A_u8 && buf[len - 5] == 0x61_u8 &&
             buf[len - 4] == 0x74_u8 && buf[len - 3] == 0x69_u8 && buf[len - 2] == 0x6F_u8
            len -= 5 if contains_vowel_bytes?(buf, len - 7)
          elsif len >= 8 &&
                buf[len - 5] == 0x61_u8 && buf[len - 4] == 0x74_u8 && buf[len - 3] == 0x69_u8 &&
                buf[len - 2] == 0x6F_u8
            len -= 3 if contains_vowel_bytes?(buf, len - 5)
          end
        when 0x73_u8                                                                                      # 's' -> "fulness" | "ousness" | "iveness" | "ness"
          if len >= 7 && ends_with4?(buf, len, 0x6E_u8, 0x65_u8, 0x73_u8, 0x73_u8)                        # "ness"
            if len >= 10 && buf[len - 7] == 0x66_u8 && buf[len - 6] == 0x75_u8 && buf[len - 5] == 0x6C_u8 # "fulness"
              len -= 4 if contains_vowel_bytes?(buf, len - 7)
            elsif len >= 10 && buf[len - 7] == 0x6F_u8 && buf[len - 6] == 0x75_u8 && buf[len - 5] == 0x73_u8 # "ousness"
              len -= 4 if contains_vowel_bytes?(buf, len - 7)
            elsif len >= 10 && buf[len - 7] == 0x69_u8 && buf[len - 6] == 0x76_u8 && buf[len - 5] == 0x65_u8 # "iveness"
              len -= 5 if contains_vowel_bytes?(buf, len - 7)
            else
              len -= 4 if contains_vowel_bytes?(buf, len - 4)
            end
          end
        when 0x74_u8 # 't' -> "ment"
          if len >= 8 && ends_with4?(buf, len, 0x6D_u8, 0x65_u8, 0x6E_u8, 0x74_u8)
            len -= 4 if contains_vowel_bytes?(buf, len - 4)
          end
        when 0x65_u8 # 'e' -> "able" | "ible"
          if len >= 8 && buf[len - 3] == 0x62_u8 && buf[len - 2] == 0x6C_u8 &&
             (buf[len - 4] == 0x61_u8 || buf[len - 4] == 0x69_u8)
            len -= 4 if contains_vowel_bytes?(buf, len - 4)
          end
        when 0x79_u8 # 'y' -> "ally" | "ly"
          if len >= 7 && ends_with4?(buf, len, 0x61_u8, 0x6C_u8, 0x6C_u8, 0x79_u8)
            len -= 4 if contains_vowel_bytes?(buf, len - 4)
          elsif buf[len - 2] == 0x6C_u8
            len -= 2 if contains_vowel_bytes?(buf, len - 2)
          end
        end
      end

      # Step 3: Trailing 'y' -> 'i'
      if len >= 4 && buf[len - 1] == 0x79_u8 # 'y'
        if contains_vowel_bytes?(buf, len - 1)
          buf[len - 1] = 0x69_u8 # 'i'
        end
      end

      # Step 4: Trailing silent 'e'
      if len >= 5 && buf[len - 1] == 0x65_u8 && buf[len - 2] != 0x65_u8
        if contains_vowel_bytes?(buf, len - 1)
          len -= 1
        end
      end

      len
    end

    private def stem_word_unicode(word : String) : String
      w = word

      # Step 1a: Plurals
      if w.ends_with?("sses") && w.size > 4
        w = w[0...-2]
      elsif w.ends_with?("ies") && w.size > 3
        w = w[0...-2]
      elsif (w.ends_with?("xes") || w.ends_with?("ches") || w.ends_with?("shes") || w.ends_with?("zes")) && w.size > 4
        w = w[0...-2]
      elsif w.ends_with?('s') && w.size > 3 && !w.ends_with?("ss") && !w.ends_with?("us") && !w.ends_with?("is")
        w = w[0...-1]
      end

      # Step 1b: Past tense / progressive (-eed, -ed, -ing)
      if w.ends_with?("eed")
        base = w[0...-3]
        w = w[0...-1] if base.size >= 2 && contains_vowel?(base)
      elsif w.ends_with?("ed")
        base = w[0...-2]
        if base.size >= 2 && contains_vowel?(base)
          w = reduce_double_consonant(base)
        end
      elsif w.ends_with?("ing")
        base = w[0...-3]
        if base.size >= 2 && contains_vowel?(base)
          w = reduce_double_consonant(base)
        end
      end

      # Step 2: Common derivational suffixes
      w = strip_derivational_suffix(w)

      # Step 3: Trailing 'y' -> 'i'
      if w.ends_with?('y') && w.size >= 4
        base = w[0...-1]
        w = "#{base}i" if contains_vowel?(base)
      end

      # Step 4: Trailing silent 'e'
      if w.ends_with?('e') && w.size >= 5 && !w.ends_with?("ee")
        base = w[0...-1]
        w = base if contains_vowel?(base)
      end

      w
    end

    private def each_raw_token_unicode(text : String, & : String, Int32 ->) : Nil
      downcased = text.downcase
      pos = 0
      buf = String::Builder.new

      downcased.each_char do |ch|
        if ch.alphanumeric?
          buf << ch
        elsif !buf.empty?
          yield buf.to_s, pos
          buf = String::Builder.new
          pos += 1
        end
      end

      unless buf.empty?
        yield buf.to_s, pos
      end
    end

    private def contains_vowel?(s : String) : Bool
      s.each_char_with_index do |ch, idx|
        return true if ch == 'a' || ch == 'e' || ch == 'i' || ch == 'o' || ch == 'u'
        return true if ch == 'y' && idx > 0
      end
      false
    end

    private def consonant?(ch : Char) : Bool
      ch.ascii_letter? && ch != 'a' && ch != 'e' && ch != 'i' && ch != 'o' && ch != 'u'
    end

    private def reduce_double_consonant(stem : String) : String
      return stem if stem.size < 4
      last = stem[stem.size - 1]
      prev = stem[stem.size - 2]
      if last == prev && consonant?(last) && last != 'l' && last != 's' && last != 'z'
        stem[0...-1]
      else
        stem
      end
    end

    private def strip_derivational_suffix(w : String) : String
      if w.ends_with?("ational") && w.size >= 10
        base = w[0...-7]
        return "#{base}at" if contains_vowel?(base)
      elsif w.ends_with?("ization") && w.size >= 10
        base = w[0...-7]
        return "#{base}iz" if contains_vowel?(base)
      elsif w.ends_with?("fulness") && w.size >= 10
        base = w[0...-7]
        return "#{base}ful" if contains_vowel?(base)
      elsif w.ends_with?("ousness") && w.size >= 10
        base = w[0...-7]
        return "#{base}ous" if contains_vowel?(base)
      elsif w.ends_with?("iveness") && w.size >= 10
        base = w[0...-7]
        return "#{base}iv" if contains_vowel?(base)
      elsif w.ends_with?("ation") && w.size >= 8
        base = w[0...-5]
        return "#{base}at" if contains_vowel?(base)
      elsif w.ends_with?("ment") && w.size >= 8
        base = w[0...-4]
        return base if contains_vowel?(base)
      elsif w.ends_with?("ness") && w.size >= 7
        base = w[0...-4]
        return base if contains_vowel?(base)
      elsif w.ends_with?("able") && w.size >= 8
        base = w[0...-4]
        return base if contains_vowel?(base)
      elsif w.ends_with?("ible") && w.size >= 8
        base = w[0...-4]
        return base if contains_vowel?(base)
      elsif w.ends_with?("ally") && w.size >= 7
        base = w[0...-4]
        return base if contains_vowel?(base)
      elsif w.ends_with?("ly") && w.size >= 6
        base = w[0...-2]
        return base if contains_vowel?(base)
      end
      w
    end
  end
end
