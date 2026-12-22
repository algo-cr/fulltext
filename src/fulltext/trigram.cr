require "./errors"

module Fulltext
  # Adaptive power-of-2 bitset (8 KiB .. 128 KiB) indexing lowercase 3-byte
  # trigrams for fast substring and LIKE skip-filtering.
  class TrigramIndex
    BIT_COUNT      = 65_536 # default 8 KiB
    BYTE_COUNT     = BIT_COUNT // 8
    MIN_BYTE_COUNT =         64
    MAX_BYTE_COUNT =    131_072 # 128 KiB (1 Mbit)
    BIT_MASK       = 0xFFFF_u64

    private FNV_OFFSET_BASIS = 0xcbf29ce484222325_u64
    private FNV_PRIME        = 0x00000100000001b3_u64

    getter bits : Bytes
    getter bit_count : Int32
    @bit_mask : UInt64

    # Allocates a `TrigramIndex` sized adaptively for `row_count` documents.
    def self.for_rows(row_count : Int32) : TrigramIndex
      byte_len = if row_count <= 2_000
                   BYTE_COUNT # 8 KiB (64 Kbit)
                 elsif row_count <= 16_000
                   32_768 # 32 KiB (256 Kbit)
                 elsif row_count <= 65_536
                   65_536 # 64 KiB (512 Kbit)
                 else
                   MAX_BYTE_COUNT # 128 KiB (1 Mbit)
                 end
      new(Bytes.new(byte_len, 0_u8))
    end

    def initialize(@bits : Bytes = Bytes.new(BYTE_COUNT, 0_u8))
      sz = @bits.size
      if sz < MIN_BYTE_COUNT || (sz & (sz - 1)) != 0
        raise ArgumentError.new("TrigramIndex requires a power-of-2 byte size >= #{MIN_BYTE_COUNT}, got #{sz}")
      end
      @bit_count = sz * 8
      @bit_mask = (@bit_count - 1).to_u64
    end

    def clear : Nil
      @bits.fill(0_u8)
    end

    def merge!(other : TrigramIndex) : self
      if @bits.size != other.bits.size
        raise ArgumentError.new("TrigramIndex size mismatch: #{@bits.size} vs #{other.bits.size}")
      end
      dst = @bits.to_unsafe
      src = other.bits.to_unsafe
      n = @bits.size
      i = 0
      while i < n
        dst[i] |= src[i]
        i += 1
      end
      self
    end

    def add_text(text : String) : Nil
      add_utf8_ptr(text.to_unsafe, text.bytesize)
    end

    def add_bytes(bytes : Bytes) : Nil
      add_bytes_ptr(bytes.to_unsafe, bytes.size)
    end

    # Zero-allocation ASCII fast path for UTF-8 text; falls back to full Unicode
    # `.downcase` only if a non-ASCII byte (>= 0x80) is encountered.
    @[AlwaysInline]
    def add_utf8_ptr(ptr : Pointer(UInt8), size : Int32) : Nil
      return if size < 3
      has_non_ascii = false
      i = 0
      while i < size
        if ptr[i] >= 0x80_u8
          has_non_ascii = true
          break
        end
        i += 1
      end
      if has_non_ascii
        lower = String.new(Bytes.new(ptr, size)).downcase
        add_bytes_ptr(lower.to_unsafe, lower.bytesize)
      else
        add_bytes_ptr(ptr, size)
      end
    end

    def add_bytes_ptr(ptr : Pointer(UInt8), size : Int32) : Nil
      return if size < 3
      bits_ptr = @bits.to_unsafe
      mask = @bit_mask
      b0 = ascii_lower(ptr[0])
      b1 = ascii_lower(ptr[1])
      i = 2
      while i < size
        b2 = ascii_lower(ptr[i])
        h1 = TrigramIndex.fnv1a_trigram(b0, b1, b2)
        h2 = TrigramIndex.splitmix64(h1)
        p1 = (h1 & mask).to_i32
        p2 = (h2 & mask).to_i32
        bits_ptr[p1 >> 3] |= (1_u8 << (p1 & 7))
        bits_ptr[p2 >> 3] |= (1_u8 << (p2 & 7))
        b0 = b1
        b1 = b2
        i += 1
      end
    end

    # Precomputes `{h1, h2}` double-hash pairs for all trigrams in `substring`
    # so the same probe can be evaluated against many indexes without re-hashing.
    def self.precompute_hashes(substring : String) : Array({UInt64, UInt64})
      bytes = substring.downcase.to_slice
      return [] of {UInt64, UInt64} if bytes.size < 3
      limit = bytes.size - 2
      out = Array({UInt64, UInt64}).new(limit)
      i = 0
      while i < limit
        b0 = bytes[i]
        b1 = bytes[i + 1]
        b2 = bytes[i + 2]
        b0 = (b0 >= 65_u8 && b0 <= 90_u8) ? (b0 + 32_u8) : b0
        b1 = (b1 >= 65_u8 && b1 <= 90_u8) ? (b1 + 32_u8) : b1
        b2 = (b2 >= 65_u8 && b2 <= 90_u8) ? (b2 + 32_u8) : b2
        h1 = fnv1a_trigram(b0, b1, b2)
        h2 = splitmix64(h1)
        out << {h1, h2}
        i += 1
      end
      out
    end

    @[AlwaysInline]
    def might_contain_hashes?(hashes : Array({UInt64, UInt64})) : Bool
      return true if hashes.empty?
      bits_ptr = @bits.to_unsafe
      mask = @bit_mask
      i = 0
      len = hashes.size
      while i < len
        h1, h2 = hashes[i]
        p1 = (h1 & mask).to_i32
        return false if (bits_ptr[p1 >> 3] & (1_u8 << (p1 & 7))) == 0_u8
        p2 = (h2 & mask).to_i32
        return false if (bits_ptr[p2 >> 3] & (1_u8 << (p2 & 7))) == 0_u8
        i += 1
      end
      true
    end

    def might_contain?(substring : String) : Bool
      bytes = substring.downcase.to_slice
      return true if bytes.size < 3
      limit = bytes.size - 2
      i = 0
      while i < limit
        b0 = ascii_lower(bytes[i])
        b1 = ascii_lower(bytes[i + 1])
        b2 = ascii_lower(bytes[i + 2])
        h1 = TrigramIndex.fnv1a_trigram(b0, b1, b2)
        h2 = TrigramIndex.splitmix64(h1)
        return false unless bit_set?((h1 & @bit_mask).to_i32)
        return false unless bit_set?((h2 & @bit_mask).to_i32)
        i += 1
      end
      true
    end

    def write_to(io : IO) : Nil
      io.write_bytes(@bits.size.to_u32, IO::ByteFormat::LittleEndian)
      io.write(@bits)
    end

    def to_bytes : Bytes
      io = IO::Memory.new(4 + @bits.size)
      write_to(io)
      io.to_slice
    end

    def self.read_from(io : IO) : TrigramIndex
      byte_len_u = begin
        io.read_bytes(UInt32, IO::ByteFormat::LittleEndian)
      rescue IO::EOFError
        raise Error.new("Unexpected EOF reading TrigramIndex length")
      end
      if byte_len_u < MIN_BYTE_COUNT.to_u32 || byte_len_u > MAX_BYTE_COUNT.to_u32 || (byte_len_u & (byte_len_u - 1_u32)) != 0_u32
        raise Error.new("Corrupted TrigramIndex byte length: #{byte_len_u}")
      end
      byte_len = byte_len_u.to_i32
      bits = Bytes.new(byte_len)
      begin
        io.read_fully(bits)
      rescue IO::EOFError
        raise Error.new("Unexpected EOF reading TrigramIndex bitmap (#{byte_len} bytes expected)")
      end
      new(bits)
    end

    def self.from_bytes(bytes : Bytes) : TrigramIndex
      read_from(IO::Memory.new(bytes, writable: false))
    end

    @[AlwaysInline]
    protected def self.fnv1a_trigram(b0 : UInt8, b1 : UInt8, b2 : UInt8) : UInt64
      h = FNV_OFFSET_BASIS
      h ^= b0.to_u64
      h &*= FNV_PRIME
      h ^= b1.to_u64
      h &*= FNV_PRIME
      h ^= b2.to_u64
      h &*= FNV_PRIME
      h
    end

    @[AlwaysInline]
    protected def self.splitmix64(x : UInt64) : UInt64
      z = x &+ 0x9e3779b97f4a7c15_u64
      z = (z ^ (z >> 30)) &* 0xbf58476d1ce4e5b9_u64
      z = (z ^ (z >> 27)) &* 0x94d049bb133111eb_u64
      z ^ (z >> 31)
    end

    @[AlwaysInline]
    private def ascii_lower(b : UInt8) : UInt8
      (b >= 65_u8 && b <= 90_u8) ? (b + 32_u8) : b
    end

    @[AlwaysInline]
    private def bit_set?(pos : Int32) : Bool
      (@bits[pos >> 3] & (1_u8 << (pos & 7))) != 0_u8
    end
  end
end
