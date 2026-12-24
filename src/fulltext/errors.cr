module Fulltext
  # Base exception raised for full-text index, segment, and serialization errors,
  # such as CRC32 checksum mismatches, truncated payloads, corrupted counts, or
  # unsupported segment format versions.
  class Error < Exception
  end
end
