# fulltext

Pure-Crystal full-text and trigram search engine providing Unicode text analysis, Porter stemming, Okapi BM25 ranking with exact WAND top-k pruning, Lucene-style query parsing, snippet highlighting, adaptive trigram skip-indexing (via `algo-cr/trigram`), and CRC32-verified immutable binary segments.

## Features

- **Text analysis (`Fulltext::Analyzer`):** Zero-allocation ASCII fast path with full Unicode fallback, alphanumeric tokenization, configurable stop-word filtering, minimum token length filtering, Porter-inspired English suffix stemming, and position-gap preservation across removed stop words.
- **In-memory inverted index (`Fulltext::InvertedIndex`):** Thread-safe (`Sync::Mutex`) positional inverted index with Okapi BM25 ranking, exact WAND (Weak-AND) early termination for top-k disjunctive search, incremental `add_document`/`update_document`/`delete_document`, tombstone `compact!`, stored document fields, cardinality caps (`max_terms`/`max_docs`), exact & sloppy phrase search, and prefix search.
- **Structured query engine & parser (`Fulltext::QueryParser` & `Fulltext::Query`):** Lucene-style syntax supporting boolean operators (`AND`, `OR`, `NOT`, `+`, `-`, grouping), quoted phrases with slop (`"streaming engine"~2`), prefix (`datab*`), wildcard (`c?yst*l`), Damerau-Levenshtein fuzzy (`crytsal~1`), clause boosts (`^2.5`), and standalone snippet highlighting (`Fulltext.highlight`).
- **Immutable binary segments (`Fulltext::InvertedIndexSegment` / `Fulltext::Segment`):** Deterministic delta-varint compressed term dictionary & posting lists with optional positions, custom stop-word persistence (v2 with v1 compatibility), IEEE CRC32 integrity verification, streaming `Builder`, and cross-segment `CorpusStats.merge` BM25 normalization.
- **Adaptive trigram skip-index (`Fulltext::TrigramIndex` -> `Trigram::Index`):** Powered by `algo-cr/trigram` — power-of-2 bitset (8 KiB..128 KiB) indexing lowercase 3-byte trigrams with FNV-1a + SplitMix64 double hashing, precomputed query hashes, and compact binary serialization.

## Installation

Add this to your application's `shard.yml`:

```yaml
dependencies:
  fulltext:
    github: algo-cr/fulltext
    version: ~> 1.0.0
```

Depends on [`algo-cr/trigram`](https://github.com/algo-cr/trigram) and Crystal stdlib (`sync`, `digest/crc32`).

## Quick Example

```crystal
require "fulltext"

index = Fulltext::InvertedIndex.new
index.add_document(1_i64, "Crystal streaming search engine for fast analytics", fields: {"title" => "Doc 1"})
index.add_document(2_i64, "Distributed columnar storage with immutable segments", fields: {"title" => "Doc 2"})

# BM25 ranked search (with WAND top-k pruning)
hits = index.search("streaming search", limit: 5)
puts hits # => [{1_i64, ...}]

# Lucene query syntax (boolean, phrase+slop, fuzzy, wildcard, boost)
q_hits = index.search_query(%((crytsal~1 OR columnar) AND -unused))

# Highlighted snippets
puts index.highlight("Crystal streaming search engine", %("streaming search"))
# => "Crystal <b>streaming</b> <b>search</b> engine"

# Freeze to a CRC32-verified binary segment
seg = index.to_segment
bytes = seg.to_bytes
restored = Fulltext::Segment.from_bytes(bytes)
puts restored.search("streaming search", limit: 5)

# Adaptive trigram skip filter
trigram = Fulltext::TrigramIndex.for_rows(1_000)
trigram.add_text("connection timeout on upstream cluster")
puts trigram.might_contain?("timeout")  # => true
puts trigram.might_contain?("deadlock") # => false
```

## Testing & Benchmarking

```bash
crystal tool format --check src spec bench
crystal spec
crystal spec -Dexecution_context
crystal run --release -Dexecution_context bench/benchmark.cr
crystal run --release -Dexecution_context bench/benchmark.cr -- --json
```

## License

MIT License. See [LICENSE](LICENSE) for details.
