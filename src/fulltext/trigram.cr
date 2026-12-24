require "trigram"

module Fulltext
  # Backwards-compatible alias for `::Trigram::Index` (from `algo-cr/trigram`).
  #
  # Provides an adaptive power-of-2 bitset skip-index over lowercased 3-byte
  # trigrams for fast substring candidate pruning prior to full scans.
  #
  # ```
  # trigram = Fulltext::TrigramIndex.for_rows(1_000)
  # trigram.add_text("connection timeout on upstream cluster")
  # trigram.might_contain?("timeout")  # => true
  # trigram.might_contain?("deadlock") # => false
  # ```
  alias TrigramIndex = ::Trigram::Index
end
