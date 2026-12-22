require "./spec_helper"

include Fulltext

describe Fulltext::TrigramIndex do
  it "scales bitmap size adaptively with row count" do
    TrigramIndex.for_rows(500).bits.size.should eq(8_192)
    TrigramIndex.for_rows(5_000).bits.size.should eq(32_768)
    TrigramIndex.for_rows(30_000).bits.size.should eq(65_536)
    TrigramIndex.for_rows(100_000).bits.size.should eq(131_072)
  end

  it "rejects invalid non-power-of-two or undersized bitsets" do
    expect_raises(ArgumentError) { TrigramIndex.new(Bytes.new(32)) }
    expect_raises(ArgumentError) { TrigramIndex.new(Bytes.new(100)) }
  end

  it "indexes ASCII and Unicode text case-insensitively and prunes absent substrings" do
    ti = TrigramIndex.for_rows(128)
    ti.add_text("Connection Reset By Peer in Café-ÜBER")

    ti.might_contain?("connection").should be_true
    ti.might_contain?("RESET BY PEER").should be_true
    ti.might_contain?("café-über").should be_true
    ti.might_contain?("ab").should be_true # < 3 bytes always passes conservatively
    ti.might_contain?("deadlock").should be_false
    ti.might_contain?("nonexistent").should be_false
  end

  it "supports precomputed hashes for fast multi-index probing" do
    ti1 = TrigramIndex.for_rows(128)
    ti1.add_text("upstream redis timeout during handshake")
    ti2 = TrigramIndex.for_rows(128)
    ti2.add_text("payment invoice settled cleanly")

    hashes = TrigramIndex.precompute_hashes("TIMEOUT")
    hashes.should_not be_empty
    ti1.might_contain_hashes?(hashes).should be_true
    ti2.might_contain_hashes?(hashes).should be_false

    short_hashes = TrigramIndex.precompute_hashes("ok")
    short_hashes.should be_empty
    ti2.might_contain_hashes?(short_hashes).should be_true
  end

  it "supports merge! and clear" do
    a = TrigramIndex.new(Bytes.new(256, 0_u8))
    b = TrigramIndex.new(Bytes.new(256, 0_u8))
    a.add_text("crystal search")
    b.add_text("trigram filter")

    a.might_contain?("trigram").should be_false
    a.merge!(b)
    a.might_contain?("crystal").should be_true
    a.might_contain?("trigram").should be_true

    a.clear
    a.might_contain?("crystal").should be_false

    expect_raises(ArgumentError) { a.merge!(TrigramIndex.new(Bytes.new(512, 0_u8))) }
  end

  it "round-trips through binary serialization and rejects corrupt payloads" do
    ti = TrigramIndex.for_rows(128)
    ti.add_bytes("vectorized columnar engine".to_slice)

    raw = ti.to_bytes
    restored = TrigramIndex.from_bytes(raw)
    restored.bit_count.should eq(ti.bit_count)
    restored.might_contain?("columnar").should be_true
    restored.might_contain?("deadlock").should be_false

    # Truncated header
    expect_raises(Fulltext::Error, /EOF/) do
      TrigramIndex.from_bytes(Bytes[1_u8, 2_u8])
    end

    # Corrupted non-power-of-two length
    bad_len = Bytes.new(4)
    IO::ByteFormat::LittleEndian.encode(1234_u32, bad_len)
    expect_raises(Fulltext::Error, /Corrupted/) do
      TrigramIndex.from_bytes(bad_len)
    end

    # Truncated bitmap body
    trunc = Bytes.new(10, 0_u8)
    IO::ByteFormat::LittleEndian.encode(64_u32, trunc[0, 4])
    expect_raises(Fulltext::Error, /EOF/) do
      TrigramIndex.from_bytes(trunc)
    end
  end
end
