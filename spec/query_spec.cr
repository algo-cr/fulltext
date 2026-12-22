require "./spec_helper"

include Fulltext

describe Fulltext::QueryParser do
  it "parses terms, phrases, slop, prefix, wildcard, fuzzy, boosts, and boolean operators" do
    q1 = QueryParser.parse("crystal")
    q1.should be_a(TermQuery)
    q1.as(TermQuery).term.should eq("crystal")

    q2 = QueryParser.parse(%("streaming engine"~2^3.5))
    q2.should be_a(PhraseQuery)
    pq = q2.as(PhraseQuery)
    pq.phrase.should eq("streaming engine")
    pq.slop.should eq(2)
    pq.boost.should eq(3.5)

    q3 = QueryParser.parse("datab*")
    q3.should be_a(PrefixQuery)
    q3.as(PrefixQuery).prefix.should eq("datab")

    q4 = QueryParser.parse("c?yst*l")
    q4.should be_a(WildcardQuery)
    q4.as(WildcardQuery).pattern.should eq("c?yst*l")

    q5 = QueryParser.parse("crytsal~1^2.0")
    q5.should be_a(FuzzyQuery)
    fq = q5.as(FuzzyQuery)
    fq.term.should eq("crytsal")
    fq.max_edit_distance.should eq(1)
    fq.boost.should eq(2.0)

    q6 = QueryParser.parse("(crystal OR rust) AND -python")
    q6.should be_a(BooleanQuery)
    q6.matches_text?("Crystal streaming engine").should be_true
    q6.matches_text?("Rust streaming engine").should be_true
    q6.matches_text?("Crystal with Python bindings").should be_false
    q6.matches_text?("Go streaming engine").should be_false
  end

  it "evaluates Query#matches_text? across all query AST nodes" do
    q = QueryParser.parse(%((crytsal~1 OR rust) AND "streaming engine" -python))
    q.matches_text?("Crystal streaming engine for analytics").should be_true
    q.matches_text?("Rust streaming engine with compression").should be_true
    q.matches_text?("Python batch script").should be_false
    q.matches_text?("Crystal streaming engine in Python").should be_false
  end

  it "rejects malformed syntax and invalid query parameters" do
    expect_raises(ArgumentError) { QueryParser.parse("(crystal OR rust") }
    expect_raises(ArgumentError) { QueryParser.parse(%("unterminated phrase)) }
    expect_raises(ArgumentError) { QueryParser.parse("crystal^") }
    expect_raises(ArgumentError) { PhraseQuery.new("a b", slop: -1) }
    expect_raises(ArgumentError) { FuzzyQuery.new("crystal", max_edit_distance: 3) }
  end
end

describe "Fulltext matching and highlighting helpers" do
  it "matches glob wildcards with * and ?" do
    Fulltext.wildcard_match?("c?yst*l", "crystal").should be_true
    Fulltext.wildcard_match?("c?yst*l", "crystl").should be_true
    Fulltext.wildcard_match?("c?yst*l", "cystal").should be_false
    Fulltext.wildcard_match?("*engine*", "streaming_engine_v2").should be_true
    Fulltext.wildcard_match?("exact", "exact").should be_true
    Fulltext.wildcard_match?("exact", "exacts").should be_false
  end

  it "computes Damerau-Levenshtein edit distance with transpositions and early cutoff" do
    Fulltext.damerau_levenshtein("crystal", "crystal", 2).should eq(0)
    Fulltext.damerau_levenshtein("crytsal", "crystal", 2).should eq(1) # adjacent transposition
    Fulltext.damerau_levenshtein("café", "cafe", 2).should eq(1)
    Fulltext.damerau_levenshtein("abcdef", "xyz", 1).should eq(2) # cutoff at max_dist + 1
  end

  it "generates highlighted snippets with custom tags and windowing" do
    snippet = Fulltext.highlight(
      "Crystal streaming engine for fast real-time analytics workloads",
      %("streaming engine" OR analytics),
      pre_tag: "<mark>",
      post_tag: "</mark>",
      max_len: 160,
    )
    snippet.should contain("<mark>streaming</mark>")
    snippet.should contain("<mark>engine</mark>")
    snippet.should contain("<mark>analytics</mark>")

    long_text = ("prefix filler words " * 20) + "Crystal streaming engine" + (" suffix filler words" * 20)
    short_snip = Fulltext.highlight(long_text, "crystal streaming", max_len: 50)
    short_snip.should contain("<b>Crystal</b>")
    short_snip.should contain("<b>streaming</b>")
    short_snip.starts_with?("...").should be_true
    short_snip.ends_with?("...").should be_true
  end
end
