require "./spec_helper"

include Fulltext

describe Fulltext::InvertedIndex do
  it "ranks documents accurately using Okapi BM25" do
    index = InvertedIndex.new
    index.add_document(1_i64, "Crystal streaming engine for fast analytics", fields: {"title" => "Doc 1"})
    index.add_document(2_i64, "Streaming crystal queries with crystal streaming pipelines and crystal memory", fields: {"title" => "Doc 2"})
    index.add_document(3_i64, "Python batch processing and relational tables", fields: {"title" => "Doc 3"})
    index.add_document(4_i64, "Crystal streaming", fields: {"title" => "Doc 4"})

    index.doc_count.should eq(4_i64)
    index.avg_doc_length.should be > 0.0
    index.stored_field(2_i64, "title").should eq("Doc 2")

    hits = index.search("streaming crystal", limit: 10)
    hits.map(&.[0]).should_not contain(3_i64)
    hits.size.should eq(3)
    hits[0][1].should be >= hits[1][1]
    hits[1][1].should be >= hits[2][1]
    doc4_score = hits.find! { |id, _| id == 4_i64 }[1]
    doc1_score = hits.find! { |id, _| id == 1_i64 }[1]
    doc4_score.should be > doc1_score

    # Conjunctive (match_all) search requires all terms
    all_hits = index.search("crystal pipelines", limit: 10, match_all: true)
    all_hits.map(&.[0]).should eq([2_i64])

    # Limit caps results
    top1 = index.search("crystal", limit: 1)
    top1.size.should eq(1)
  end

  it "supports incremental delete_document and update_document" do
    index = InvertedIndex.new
    index.add_document(10_i64, "Rust query engine", fields: {"lang" => "rust"})
    index.add_document(20_i64, "Crystal streaming database", fields: {"lang" => "crystal"})

    index.doc_count.should eq(2_i64)
    index.search("rust").map(&.[0]).should eq([10_i64])

    # Delete doc 10
    index.delete_document(10_i64).should be_true
    index.delete_document(999_i64).should be_false
    index.doc_count.should eq(1_i64)
    index.has_document?(10_i64).should be_false
    index.stored_fields(10_i64).should be_nil
    index.search("rust").should be_empty

    # Update doc 20
    index.update_document(20_i64, "Vectorized columnar file reader", fields: {"lang" => "crystal-v2"})
    index.doc_count.should eq(1_i64)
    index.stored_field(20_i64, "lang").should eq("crystal-v2")
    index.search("streaming").should be_empty
    index.search("file columnar").map(&.[0]).should eq([20_i64])
  end

  it "supports exact and sloppy positional phrase search" do
    index = InvertedIndex.new
    index.add_document(1_i64, "Building a streaming analytics engine in Crystal")
    index.add_document(2_i64, "Crystal analytics for distributed streaming workloads")
    index.add_document(3_i64, "Fast streaming analytics with zero-copy buffers")
    index.add_document(4_i64, "Analytics streaming reversed order")

    # Consecutive phrase "streaming analytics" matches docs 1 and 3, not 2 or 4
    phrase_hits = index.search_phrase("streaming analytics", limit: 10)
    phrase_hits.map(&.[0]).sort.should eq([1_i64, 3_i64])
    phrase_hits[0][0].should eq(1_i64)

    # Phrase with internal stop word preserves position gap
    gap_hits = index.search_phrase("engine in crystal", limit: 10)
    gap_hits.map(&.[0]).should eq([1_i64])

    # Missing stop word gap should not falsely match non-adjacent terms
    index.search_phrase("engine crystal", limit: 10).should be_empty

    # Sloppy phrase matching & transposed order
    slop_idx = InvertedIndex.new
    slop_idx.add_document(1_i64, "Crystal streaming engine for fast analytics")
    slop_idx.add_document(2_i64, "Crystal fast distributed streaming engine")
    slop_idx.add_document(3_i64, "Engine streaming reversed order in Rust")

    slop_idx.search_phrase("crystal streaming", slop: 0).map(&.[0]).should eq([1_i64])
    slop_idx.search_phrase("crystal streaming", slop: 1).map(&.[0]).should eq([1_i64])
    slop_idx.search_phrase("crystal streaming", slop: 2).map(&.[0]).sort.should eq([1_i64, 2_i64])

    slop_idx.search_phrase("streaming engine", slop: 0).map(&.[0]).sort.should eq([1_i64, 2_i64])
    slop_idx.search_phrase("streaming engine", slop: 2).map(&.[0]).sort.should eq([1_i64, 2_i64, 3_i64])

    # Repeated-term sloppy phrase collision handling
    rep_idx = InvertedIndex.new
    rep_idx.add_document(1_i64, "beta alpha alpha")
    rep_idx.add_document(2_i64, "beta alpha alpha alpha")
    rep_idx.search_phrase("alpha alpha beta", slop: 2).should be_empty
    rep_idx.search_phrase("alpha alpha beta", slop: 3).map(&.[0]).sort.should eq([1_i64, 2_i64])
    rep_idx.search_phrase("alpha alpha alpha beta", slop: 4).map(&.[0]).should eq([2_i64])
  end

  it "supports prefix search ranked by BM25" do
    index = InvertedIndex.new
    index.add_document(1_i64, "Databases and datasets for analytics")
    index.add_document(2_i64, "Database indexing")
    index.add_document(3_i64, "Streaming queries in Crystal")

    hits = index.search_prefix("datab", limit: 10)
    hits.map(&.[0]).sort.should eq([1_i64, 2_i64])
    hits[0][0].should eq(2_i64)

    stream_hits = index.search_prefix("crys", limit: 10)
    stream_hits.map(&.[0]).should eq([3_i64])

    index.search_prefix("zzzz", limit: 10).should be_empty
  end

  it "supports Lucene QueryParser queries (Boolean, Phrase+Slop, Prefix, Wildcard, Fuzzy, Boost) and highlighting" do
    idx = InvertedIndex.new
    idx.add_document(1_i64, "Crystal streaming engine for fast analytics")
    idx.add_document(2_i64, "Crystal fast distributed streaming engine")
    idx.add_document(3_i64, "Engine streaming reversed order in Rust")
    idx.add_document(4_i64, "Python batch processing with pandas")
    idx.add_document(5_i64, "Database indexing and columnar compression")

    idx.search_query("crystal AND -distributed").map(&.[0]).should eq([1_i64])
    idx.search_query("(crystal OR rust) AND streaming").map(&.[0]).sort.should eq([1_i64, 2_i64, 3_i64])
    idx.search_query(%("crystal streaming"~2)).map(&.[0]).sort.should eq([1_i64, 2_i64])
    idx.search_query("datab*").map(&.[0]).should eq([5_i64])
    idx.search_query("c?yst*l").map(&.[0]).sort.should eq([1_i64, 2_i64])
    idx.search_query("crytsal~1").map(&.[0]).sort.should eq([1_i64, 2_i64])
    idx.search_query("pthon~1").map(&.[0]).should eq([4_i64])
    idx.search_query("pythxx~2").map(&.[0]).should eq([4_i64])

    boosted = idx.search_query("python^10.0 OR crystal^1.0")
    boosted.first[0].should eq(4_i64)

    snippet = idx.highlight(
      "Crystal streaming engine for fast real-time analytics workloads",
      %("streaming engine" OR analytics),
      pre_tag: "<mark>",
      post_tag: "</mark>",
    )
    snippet.should contain("<mark>streaming</mark>")
    snippet.should contain("<mark>engine</mark>")
    snippet.should contain("<mark>analytics</mark>")
  end

  it "enforces max_terms and max_docs cardinality caps and is thread-safe under concurrent fibers" do
    capped_terms = InvertedIndex.new(max_terms: 5_i64)
    20.times do |i|
      capped_terms.add_document(i.to_i64, "shared uuid#{i}abc#{i * 17}")
    end
    capped_terms.term_count.should eq(5)
    capped_terms.dropped_terms_count.should be > 0_i64
    capped_terms.search("shared", limit: 30).size.should eq(20)

    capped_docs = InvertedIndex.new(max_docs: 3_i64)
    5.times { |i| capped_docs.add_document(i.to_i64, "doc body #{i}") }
    capped_docs.doc_count.should eq(3_i64)
    capped_docs.dropped_docs_count.should eq(2_i64)
    capped_docs.update_document(1_i64, "updated document alpha")
    capped_docs.doc_count.should eq(3_i64)
    capped_docs.search("alpha").map(&.[0]).should eq([1_i64])

    # Concurrent multi-fiber writers + readers
    concurrent = InvertedIndex.new
    done = Channel(Nil).new
    4.times do |worker|
      spawn do
        25.times do |j|
          did = (worker * 100 + j).to_i64
          concurrent.add_document(did, "worker#{worker} crystal streaming error #{j}")
          concurrent.search("crystal streaming", limit: 5)
          concurrent.search_prefix("work", limit: 5)
          concurrent.search_query("crystal AND worker#{worker}", limit: 5)
          if j % 5 == 0
            concurrent.delete_document(did)
          end
        end
        done.send(nil)
      end
    end
    4.times { done.receive }
    concurrent.doc_count.should eq(80_i64)
  end

  it "compacts deleted tombstones via compact! and matches exhaustive BM25 exactly with WAND" do
    idx = InvertedIndex.new
    vocab = ["crystal", "rust", "streaming", "columnar", "storage", "segment", "engine", "query", "vector", "search", "index", "cache"]
    rng = Random.new(42)

    400.times do |i|
      words = Array(String).new(4 + rng.rand(12)) { vocab[rng.rand(vocab.size)] }
      idx.add_document(i.to_i64, words.join(' '))
    end

    # Delete 150 documents so tombstones exist before compaction
    150.times { |i| idx.delete_document((i * 2).to_i64) }
    idx.doc_count.should eq(250_i64)

    queries = [
      "crystal streaming engine",
      "rust storage vector search",
      "columnar query index cache",
      "segment crystal",
      "streaming search vector query",
    ]

    # Verify WAND == exhaustive BM25 BEFORE compact!
    queries.each do |q|
      [1, 5, 10, 25].each do |lim|
        wand_hits = idx.search(q, limit: lim, match_all: false, wand: true)
        exh_hits = idx.search(q, limit: lim, match_all: false, wand: false)
        wand_hits.map(&.[0]).should eq(exh_hits.map(&.[0]))
        wand_hits.each_with_index do |(_, sc), k|
          sc.should be_close(exh_hits[k][1], 1e-12)
        end
      end
    end

    before_hits = idx.search("crystal streaming engine", limit: 15)
    idx.compact!
    idx.doc_count.should eq(250_i64)

    # Verify identical rankings AFTER compact!
    after_wand = idx.search("crystal streaming engine", limit: 15, wand: true)
    after_exh = idx.search("crystal streaming engine", limit: 15, wand: false)
    after_wand.map(&.[0]).should eq(before_hits.map(&.[0]))
    after_exh.map(&.[0]).should eq(before_hits.map(&.[0]))
    after_wand.each_with_index { |(_, sc), k| sc.should be_close(before_hits[k][1], 1e-12) }

    # Verify subsequent inserts & deletes work cleanly after compact!
    idx.add_document(9999_i64, "unique_post_compact_token crystal")
    idx.search("unique_post_compact_token").map(&.[0]).should eq([9999_i64])
    idx.delete_document(9999_i64).should be_true
    idx.search("unique_post_compact_token").should be_empty
  end
end
