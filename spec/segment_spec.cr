require "file_utils"
require "./spec_helper"

include Fulltext

describe Fulltext::InvertedIndexSegment do
  it "serializes and deserializes deterministically with lookup, phrase, prefix, and CRC32 verification" do
    idx = InvertedIndex.new
    idx.add_document(10_i64, "Building a streaming analytics engine in Crystal")
    idx.add_document(20_i64, "Crystal analytics for distributed streaming workloads")
    idx.add_document(30_i64, "Fast streaming analytics with zero-copy buffers")
    idx.add_document(40_i64, "Databases and datasets for columnar storage")

    seg = idx.to_segment
    bytes1 = seg.to_bytes
    bytes2 = seg.to_bytes
    bytes1.should eq(bytes2) # deterministic!

    # Round-trip via write_to / read_from
    io = IO::Memory.new
    seg.write_to(io)
    io.rewind
    restored = Segment.read_from(io)

    restored.doc_count.should eq(4_i64)
    restored.term_count.should eq(idx.term_count)
    restored.has_positions?.should be_true

    # Exact term lookup & sorted doc-id lists
    restored.doc_ids_for("crystal").should eq([10_i64, 20_i64])
    restored.match_doc_ids("streaming analytics", match_all: true).should eq([10_i64, 20_i64, 30_i64])
    restored.match_doc_ids("crystal buffers", match_all: false).should eq([10_i64, 20_i64, 30_i64])
    restored.might_match_query?("streaming crystal", match_all: true).should be_true
    restored.might_match_query?("crystal databases", match_all: true).should be_false

    # BM25 search parity with in-memory InvertedIndex
    mem_hits = idx.search("streaming crystal", limit: 10)
    seg_hits = restored.search("streaming crystal", limit: 10)
    seg_hits.map(&.[0]).should eq(mem_hits.map(&.[0]))
    seg_hits.each_with_index { |(_, sc), i| sc.should be_close(mem_hits[i][1], 1e-12) }

    # Exact and sloppy positional phrase search
    restored.search_phrase("streaming analytics", limit: 10).map(&.[0]).sort.should eq([10_i64, 30_i64])
    restored.search_phrase("engine in crystal", limit: 10).map(&.[0]).should eq([10_i64])
    restored.search_phrase("engine crystal", limit: 10).should be_empty

    # Prefix search over sorted dictionary
    restored.search_prefix("datab", limit: 10).map(&.[0]).should eq([40_i64])
    restored.search_prefix("crys", limit: 10).map(&.[0]).sort.should eq([10_i64, 20_i64])

    # File persistence round-trip
    tmp = File.tempname("fulltext_seg", ".fts")
    begin
      seg.write_file(tmp)
      from_disk = Segment.from_file(tmp)
      from_disk.doc_count.should eq(4_i64)
      from_disk.search("streaming crystal", limit: 10).map(&.[0]).should eq(mem_hits.map(&.[0]))
    ensure
      File.delete?(tmp)
    end

    # CRC32 tamper detection
    tampered = Bytes.new(bytes1.size)
    bytes1.copy_to(tampered)
    tampered[bytes1.size // 2] ^= 0xFF_u8
    expect_raises(Fulltext::Error, /CRC32/) do
      InvertedIndexSegment.from_bytes(tampered)
    end
  end

  it "supports streaming InvertedIndexSegment::Builder with strictly increasing doc_ids" do
    builder = InvertedIndexSegment::Builder.new
    builder.empty?.should be_true
    builder.add_text(1_i64, "Crystal streaming search engine")
    builder.add_bytes(5_i64, "Fast columnar storage engine".to_slice)
    builder.add_text(9_i64, "Distributed consensus protocol")
    builder.empty?.should be_false

    expect_raises(ArgumentError) do
      builder.add_text(5_i64, "duplicate doc id")
    end

    seg = builder.finish
    seg.doc_count.should eq(3_i64)
    seg.doc_ids_for("engin").should eq([1_i64, 5_i64])
    seg.search_phrase("streaming search", limit: 5).map(&.[0]).should eq([1_i64])
  end

  it "produces identical BM25 scores across split segments when merged CorpusStats are provided" do
    docs = [
      {0_i64, "Crystal streaming engine with vectorized execution"},
      {1_i64, "Distributed observability storage engine for logs"},
      {2_i64, "Crystal columnar database and streaming pipelines"},
      {3_i64, "Unrelated document about weather forecasting"},
    ]

    full_idx = InvertedIndex.new
    docs.each { |id, txt| full_idx.add_document(id, txt) }
    full_hits = full_idx.search("crystal streaming", limit: 10).to_h

    seg_a = InvertedIndexSegment.build(docs[0, 2])
    seg_b = InvertedIndexSegment.build(docs[2, 2])
    merged_stats = CorpusStats.merge([seg_a.corpus_stats, seg_b.corpus_stats])

    split_hits = {} of Int64 => Float64
    seg_a.search("crystal streaming", limit: 10, corpus_stats: merged_stats).each { |id, sc| split_hits[id] = sc }
    seg_b.search("crystal streaming", limit: 10, corpus_stats: merged_stats).each { |id, sc| split_hits[id] = sc }

    split_hits.keys.sort.should eq(full_hits.keys.sort)
    full_hits.each do |id, expected_score|
      split_hits[id].should be_close(expected_score, 1e-12)
    end
  end

  it "persists custom stopwords in v2, stays backward-compatible with v1, deduplicates doc_ids, handles Int64 extremes, and rejects corrupt lengths" do
    # 1. Custom stopwords round-trip (v2)
    custom_sw = Set{"foo", "bar", "customstop"}
    analyzer = Analyzer.new(remove_stopwords: true, stem: false, stopwords: custom_sw)
    seg = InvertedIndexSegment.build([
      {1_i64, "the foo crystal engine"},
      {2_i64, "the bar rust engine customstop"},
    ], analyzer: analyzer)

    restored = InvertedIndexSegment.from_bytes(seg.to_bytes)
    restored.analyzer.stopwords.should eq(custom_sw)
    restored.doc_ids_for("the").should eq([1_i64, 2_i64])
    restored.doc_ids_for("foo").should be_empty
    restored.search("the foo crystal", limit: 10).map(&.[0]).should contain(1_i64)

    # 2. v1 backward compatibility
    default_seg = InvertedIndexSegment.build([{1_i64, "crystal streaming"}], analyzer: Analyzer.new)
    v2_bytes = default_seg.to_bytes
    v1_body = Bytes.new(v2_bytes.size - 4)
    v2_bytes[0, v2_bytes.size - 4].copy_to(v1_body)
    v1_body[4] = 1_u8
    v1_body[5] = 0_u8
    v1_crc = Digest::CRC32.checksum(v1_body)
    v1_full = Bytes.new(v1_body.size + 4)
    v1_body.copy_to(v1_full)
    IO::ByteFormat::LittleEndian.encode(v1_crc, v1_full[v1_body.size, 4])
    v1_restored = InvertedIndexSegment.from_bytes(v1_full)
    v1_restored.doc_count.should eq(1_i64)
    v1_restored.doc_ids_for("crystal").should eq([1_i64])

    # 3. Duplicate doc_id in build removes old ghost postings
    dedup_seg = InvertedIndexSegment.build([
      {10_i64, "ghostalpha legacyterm common"},
      {20_i64, "otherdoc common"},
      {10_i64, "freshbeta common"},
    ])
    dedup_seg.doc_count.should eq(2_i64)
    dedup_seg.doc_ids_for("ghostalpha").should be_empty
    dedup_seg.doc_ids_for("legacyterm").should be_empty
    dedup_seg.doc_ids_for("freshbeta").should eq([10_i64])
    dedup_seg.doc_ids_for("common").should eq([10_i64, 20_i64])

    # 4. Extreme signed Int64 doc_id range (no signed delta overflow)
    extreme_ids = [Int64::MIN, -5_000_000_000_000_000_000_i64, 0_i64, 5_000_000_000_000_000_000_i64, Int64::MAX]
    extreme_seg = InvertedIndexSegment.build(extreme_ids.map { |id| {id, "crystal vector"} })
    extreme_restored = InvertedIndexSegment.from_bytes(extreme_seg.to_bytes)
    extreme_restored.doc_count.should eq(5_i64)
    extreme_restored.doc_ids_for("crystal").should eq(extreme_ids)

    # 5. Bounds check rejects forged doc_table_count without OOM
    forged = IO::Memory.new
    forged.write(InvertedIndexSegment::MAGIC)
    forged.write_bytes(2_u16, IO::ByteFormat::LittleEndian)
    forged.write_bytes(0_u16, IO::ByteFormat::LittleEndian)
    forged.write_bytes(0_u64, IO::ByteFormat::LittleEndian)
    forged.write_bytes(0_u64, IO::ByteFormat::LittleEndian)
    forged.write_bytes(1.2_f64, IO::ByteFormat::LittleEndian)
    forged.write_bytes(0.75_f64, IO::ByteFormat::LittleEndian)
    forged.write_byte(0_u8)
    forged.write_byte(1_u8)
    forged.write_bytes(0x7FFF_FFFF_u32, IO::ByteFormat::LittleEndian)
    body = forged.to_slice
    crc = Digest::CRC32.checksum(body)
    pkt = Bytes.new(body.size + 4)
    body.copy_to(pkt)
    IO::ByteFormat::LittleEndian.encode(crc, pkt[body.size, 4])
    expect_raises(Fulltext::Error, /Corrupted segment/) do
      InvertedIndexSegment.from_bytes(pkt)
    end
  end
end
