require "./fulltext/errors"
require "./fulltext/analyzer"
require "./fulltext/trigram"
require "./fulltext/query"
require "./fulltext/segment"
require "./fulltext/inverted_index"

# Pure-Crystal full-text and trigram search engine.
#
# `Fulltext` provides:
# - **Text analysis (`Fulltext::Analyzer`)**: Unicode lowercase normalization,
#   alphanumeric tokenization, configurable stop-word filtering, Porter-inspired
#   English suffix stemming, and position-gap preservation.
# - **In-memory inverted index (`Fulltext::InvertedIndex`)**: thread-safe
#   positional inverted index with Okapi BM25 ranking, exact WAND top-k pruning,
#   incremental updates/deletions, `compact!`, stored fields, and cardinality caps.
# - **Structured query AST & parser (`Fulltext::Query`, `Fulltext::QueryParser`)**:
#   Lucene-style boolean, phrase+slop, prefix, wildcard, fuzzy, and boosted queries,
#   plus standalone snippet highlighting (`Fulltext.highlight`).
# - **Immutable binary segments (`Fulltext::InvertedIndexSegment` / `Fulltext::Segment`)**:
#   deterministic delta-varint serialization with IEEE CRC32 verification,
#   streaming `Builder`, and cross-segment `CorpusStats.merge` BM25 normalization.
# - **Trigram skip-index (`Fulltext::TrigramIndex`)**: alias for `::Trigram::Index`
#   from `algo-cr/trigram`.
#
# ```
# require "fulltext"
#
# index = Fulltext::InvertedIndex.new
# index.add_document(1_i64, "Crystal streaming search engine for fast analytics")
# index.add_document(2_i64, "Distributed columnar storage with immutable segments")
#
# hits = index.search("streaming search", limit: 5)
# hits.first[0] # => 1_i64
#
# q_hits = index.search_query(%((crytsal~1 OR columnar) AND -unused))
# snippet = index.highlight("Crystal streaming search engine", %("streaming search"))
# # => "Crystal <b>streaming</b> <b>search</b> engine"
#
# segment = Fulltext::Segment.from_bytes(index.to_segment.to_bytes)
# segment.search("streaming search", limit: 5).first[0] # => 1_i64
# ```
module Fulltext
  # Current semantic version of the `fulltext` shard.
  VERSION = "1.0.0"
end
