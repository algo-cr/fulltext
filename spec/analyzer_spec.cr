require "./spec_helper"

include Fulltext

describe Fulltext::Analyzer do
  it "performs Unicode lowercase normalization and alphanumeric splitting" do
    analyzer = Analyzer.new(remove_stopwords: false, stem: false)
    analyzer.tokenize("Hello, WORLD! Café-ÜBER 2026_v1.").should eq([
      "hello", "world", "café", "über", "2026", "v1",
    ])
  end

  it "filters English stop words when configured" do
    with_sw = Analyzer.new(remove_stopwords: true, stem: false)
    without_sw = Analyzer.new(remove_stopwords: false, stem: false)

    with_sw.tokenize("The quick brown fox jumps over the lazy dog").should eq([
      "quick", "brown", "fox", "jumps", "lazy", "dog",
    ])
    without_sw.tokenize("The quick brown fox").should eq([
      "the", "quick", "brown", "fox",
    ])
  end

  it "supports custom stop words and min_token_length" do
    analyzer = Analyzer.new(
      remove_stopwords: true,
      stem: false,
      stopwords: Set{"foo", "bar"},
      min_token_length: 3,
    )
    analyzer.tokenize("a an the foo bar baz crystal go").should eq([
      "the", "baz", "crystal",
    ])
  end

  it "stems common English suffixes cleanly" do
    analyzer = Analyzer.new(remove_stopwords: true, stem: true)

    analyzer.stem_word("running").should eq("run")
    analyzer.stem_word("databases").should eq("databas")
    analyzer.stem_word("database").should eq("databas")
    analyzer.stem_word("queries").should eq("queri")
    analyzer.stem_word("query").should eq("queri")
    analyzer.stem_word("indexed").should eq("index")
    analyzer.stem_word("indexing").should eq("index")
    analyzer.stem_word("indexes").should eq("index")
    analyzer.stem_word("streaming").should eq("stream")
    analyzer.stem_word("streamed").should eq("stream")
    analyzer.stem_word("streams").should eq("stream")
    analyzer.stem_word("string").should eq("string")
    analyzer.stem_word("class").should eq("class")

    analyzer.tokenize("Running streaming queries against indexed databases").should eq([
      "run", "stream", "queri", "index", "databas",
    ])
  end

  it "preserves original token positions across removed stop words" do
    analyzer = Analyzer.new(remove_stopwords: true, stem: true)
    analyzer.tokenize_with_positions("The fast streaming engine in Crystal").should eq([
      {"fast", 1},
      {"stream", 2},
      {"engin", 3},
      {"crystal", 5},
    ])
  end

  it "supports zero-allocation Bytes analysis matching String analysis" do
    analyzer = Analyzer.new(remove_stopwords: true, stem: true)
    samples = [
      "The Quick BROWN Fox Jumps Over 123 Lazy Dogs!",
      "Café über streaming databases in 2026",
    ]
    samples.each do |text|
      from_str = analyzer.tokenize_with_positions(text)
      from_bytes = [] of {String, Int32}
      analyzer.each_analyzed_term_bytes(text.to_slice) do |term_bytes, pos|
        from_bytes << {String.new(term_bytes), pos}
      end
      from_bytes.should eq(from_str)
    end
  end

  it "normalizes prefix tokens without stemming or stop-word removal" do
    analyzer = Analyzer.new(remove_stopwords: true, stem: true)
    analyzer.normalize_prefixes("The DataB-123 Café").should eq(["the", "datab", "123", "café"])
  end
end
