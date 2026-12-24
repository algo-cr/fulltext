require "./analyzer"

module Fulltext
  # Evaluates Lucene/Tantivy-style sloppy phrase matching over sorted per-term
  # position slices `pos_lists` with query relative offsets `rel_offsets`.
  #
  # Uses shifted positions `s_i = p_i - rel_offsets[i]`: a match succeeds with
  # `slop >= 0` iff there exist positions `p_0, ..., p_{m-1}` (distinct when
  # two phrase slots share the same document position) such that
  # `max_i(s_i) - min_i(s_i) <= slop`.
  def self.sloppy_phrase_match?(
    pos_lists : Array(Slice(Int32)),
    rel_offsets : Array(Int32),
    slop : Int32,
  ) : Bool
    m = pos_lists.size
    return true if m <= 1
    return false if pos_lists.any?(&.empty?)

    cursors = Array(Int32).new(m, 0)
    loop do
      min_s = Int32::MAX
      max_s = Int32::MIN
      min_idx = 0

      i = 0
      while i < m
        p = pos_lists[i].to_unsafe[cursors[i]]
        s = p - rel_offsets[i]
        if s < min_s
          min_s = s
          min_idx = i
        end
        max_s = s if s > max_s
        i += 1
      end

      if max_s - min_s <= slop
        # Ensure no two phrase slots consume the exact same document position.
        # When slots `a < b` collide (`p_a == p_b`), advance the colliding slot
        # with the smaller shifted position rather than an unrelated `min_idx`.
        collide_idx = -1
        a = 0
        while a < m && collide_idx < 0
          pa = pos_lists[a].to_unsafe[cursors[a]]
          b = a + 1
          while b < m
            pb = pos_lists[b].to_unsafe[cursors[b]]
            if pa == pb
              collide_idx = (pb - rel_offsets[b]) <= (pa - rel_offsets[a]) ? b : a
              break
            end
            b += 1
          end
          a += 1
        end
        return true if collide_idx < 0

        cursors[collide_idx] += 1
        return false if cursors[collide_idx] >= pos_lists[collide_idx].size
        next
      end

      # Advance the slot with the smallest shifted position
      cursors[min_idx] += 1
      return false if cursors[min_idx] >= pos_lists[min_idx].size
    end
  end

  # Exact glob wildcard matcher supporting `*` (0 or more chars) and `?` (1 char).
  # Zero-allocation byte-scanning fast path for ASCII inputs.
  def self.wildcard_match?(pattern : String, text : String) : Bool
    if pattern.ascii_only? && text.ascii_only?
      pptr = pattern.to_unsafe
      tptr = text.to_unsafe
      pn = pattern.bytesize
      tn = text.bytesize
      pi = 0
      ti = 0
      star_pi = -1
      star_ti = 0

      while ti < tn
        if pi < pn && (pptr[pi] == '?'.ord.to_u8 || pptr[pi] == tptr[ti])
          pi += 1
          ti += 1
        elsif pi < pn && pptr[pi] == '*'.ord.to_u8
          star_pi = pi
          star_ti = ti
          pi += 1
        elsif star_pi >= 0
          pi = star_pi + 1
          star_ti += 1
          ti = star_ti
        else
          return false
        end
      end

      while pi < pn && pptr[pi] == '*'.ord.to_u8
        pi += 1
      end
      return pi == pn
    end

    p_chars = pattern.chars
    t_chars = text.chars
    pn = p_chars.size
    tn = t_chars.size
    pi = 0
    ti = 0
    star_pi = -1
    star_ti = 0

    while ti < tn
      if pi < pn && (p_chars[pi] == '?' || p_chars[pi] == t_chars[ti])
        pi += 1
        ti += 1
      elsif pi < pn && p_chars[pi] == '*'
        star_pi = pi
        star_ti = ti
        pi += 1
      elsif star_pi >= 0
        pi = star_pi + 1
        star_ti += 1
        ti = star_ti
      else
        return false
      end
    end

    while pi < pn && p_chars[pi] == '*'
      pi += 1
    end
    pi == pn
  end

  # Computes Damerau-Levenshtein (Optimal String Alignment) edit distance with
  # early cutoff when distance exceeds `max_dist`. Returns `max_dist + 1` if exceeded.
  def self.damerau_levenshtein(a : String, b : String, max_dist : Int32 = 2) : Int32
    return 0 if a == b
    return max_dist + 1 if max_dist < 0

    if a.ascii_only? && b.ascii_only?
      return damerau_levenshtein_bytes(a.to_slice, b.to_slice, max_dist)
    end

    ac = a.chars
    bc = b.chars
    m = ac.size
    n = bc.size
    return max_dist + 1 if (m - n).abs > max_dist
    return n if m == 0
    return m if n == 0

    prev2 = Array(Int32).new(n + 1, 0)
    prev1 = Array(Int32).new(n + 1) { |j| j }
    curr = Array(Int32).new(n + 1, 0)

    (1..m).each do |i|
      curr[0] = i
      row_min = i
      (1..n).each do |j|
        cost = ac[i - 1] == bc[j - 1] ? 0 : 1
        del = prev1[j] + 1
        ins = curr[j - 1] + 1
        sub = prev1[j - 1] + cost
        best = del < ins ? del : ins
        best = sub if sub < best
        if i > 1 && j > 1 && ac[i - 1] == bc[j - 2] && ac[i - 2] == bc[j - 1]
          trans = prev2[j - 2] + 1
          best = trans if trans < best
        end
        curr[j] = best
        row_min = best if best < row_min
      end
      return max_dist + 1 if row_min > max_dist
      prev2, prev1, curr = prev1, curr, prev2
    end

    prev1[n]
  end

  private def self.damerau_levenshtein_bytes(a : Bytes, b : Bytes, max_dist : Int32) : Int32
    m = a.size
    n = b.size
    return max_dist + 1 if (m - n).abs > max_dist
    return n if m == 0
    return m if n == 0

    ap = a.to_unsafe
    bp = b.to_unsafe

    if n <= 64
      buf0 = uninitialized StaticArray(Int32, 65)
      buf1 = uninitialized StaticArray(Int32, 65)
      buf2 = uninitialized StaticArray(Int32, 65)
      p2 = buf0.to_unsafe
      p1 = buf1.to_unsafe
      cu = buf2.to_unsafe

      j = 0
      while j <= n
        p2[j] = 0
        p1[j] = j
        j += 1
      end

      i = 1
      while i <= m
        cu[0] = i
        row_min = i
        ai = ap[i - 1]
        j = 1
        while j <= n
          bj = bp[j - 1]
          cost = ai == bj ? 0 : 1
          del = p1[j] + 1
          ins = cu[j - 1] + 1
          sub = p1[j - 1] + cost
          best = del < ins ? del : ins
          best = sub if sub < best
          if i > 1 && j > 1 && ai == bp[j - 2] && ap[i - 2] == bj
            trans = p2[j - 2] + 1
            best = trans if trans < best
          end
          cu[j] = best
          row_min = best if best < row_min
          j += 1
        end
        return max_dist + 1 if row_min > max_dist
        p2, p1, cu = p1, cu, p2
        i += 1
      end

      return p1[n]
    end

    prev2 = Array(Int32).new(n + 1, 0)
    prev1 = Array(Int32).new(n + 1) { |j| j }
    curr = Array(Int32).new(n + 1, 0)

    (1..m).each do |i|
      curr[0] = i
      row_min = i
      ai = ap[i - 1]
      (1..n).each do |j|
        bj = bp[j - 1]
        cost = ai == bj ? 0 : 1
        del = prev1[j] + 1
        ins = curr[j - 1] + 1
        sub = prev1[j - 1] + cost
        best = del < ins ? del : ins
        best = sub if sub < best
        if i > 1 && j > 1 && ai == bp[j - 2] && ap[i - 2] == bj
          trans = prev2[j - 2] + 1
          best = trans if trans < best
        end
        curr[j] = best
        row_min = best if best < row_min
      end
      return max_dist + 1 if row_min > max_dist
      prev2, prev1, curr = prev1, curr, prev2
    end

    prev1[n]
  end

  # Occurrence requirement for a clause inside a `BooleanQuery`.
  enum Occur : UInt8
    # The clause must match (`+` / `AND`).
    Must
    # The clause should match (`OR`); at least one `Should` clause must match
    # when no `Must` clauses are present.
    Should
    # The clause must not match (`-` / `NOT`).
    MustNot
  end

  # Single weighted clause inside a `BooleanQuery`, pairing a sub-query with an
  # `Occur` requirement.
  struct BooleanClause
    # Sub-query evaluated for this clause.
    getter query : Query

    # Occurrence requirement (`Occur::Must`, `Occur::Should`, or `Occur::MustNot`).
    getter occur : Occur

    # Creates a new `BooleanClause` wrapping `query` with occurrence `occur`.
    def initialize(@query : Query, @occur : Occur = Occur::Should)
    end
  end

  # Base AST node for Lucene/Tantivy-style structured queries.
  #
  # Concrete subclasses include `TermQuery`, `PhraseQuery`, `PrefixQuery`,
  # `WildcardQuery`, `FuzzyQuery`, and `BooleanQuery`. Queries can be built
  # programmatically or parsed from Lucene syntax via `QueryParser.parse`, and
  # executed against an `InvertedIndex` (`InvertedIndex#search(Query)`) or
  # directly against standalone text (`#matches_text?`).
  abstract class Query
    # Multiplicative score boost applied to this query node (default: `1.0`).
    property boost : Float64

    # Initializes the query with the given score `boost`.
    def initialize(@boost : Float64 = 1.0)
    end

    # Evaluates whether `text` matches this query directly without requiring an index.
    def matches_text?(text : String, analyzer : Analyzer = Analyzer.new) : Bool
      tokens = analyzer.tokenize_with_positions(text)
      term_positions = {} of String => Array(Int32)
      tokens.each do |term, pos|
        list = term_positions[term]?
        if list
          list << pos
        else
          term_positions[term] = [pos]
        end
      end
      matches_analyzed?(term_positions, analyzer)
    end

    # :nodoc:
    protected abstract def matches_analyzed?(
      term_positions : Hash(String, Array(Int32)),
      analyzer : Analyzer,
    ) : Bool
  end

  # Matches documents containing a single term (analyzed via the index's `Analyzer`).
  class TermQuery < Query
    # Raw (unanalyzed) term string matched by this query.
    getter term : String

    # Creates a `TermQuery` matching `term` with optional score `boost`.
    def initialize(@term : String, boost : Float64 = 1.0)
      super(boost)
    end

    # :nodoc:
    protected def matches_analyzed?(
      term_positions : Hash(String, Array(Int32)),
      analyzer : Analyzer,
    ) : Bool
      analyzed = analyzer.tokenize(@term)
      return false if analyzed.empty?
      analyzed.all? { |t| term_positions.has_key?(t) }
    end
  end

  # Matches documents containing a phrase of terms within positional `slop`.
  class PhraseQuery < Query
    # Raw phrase text whose analyzed tokens must appear within `#slop` positions.
    getter phrase : String

    # Maximum allowed positional edit slop (`0` requires an exact consecutive phrase).
    getter slop : Int32

    # Creates a `PhraseQuery` from a phrase string with optional `slop` and `boost`.
    #
    # Raises `ArgumentError` if `slop < 0`.
    def initialize(@phrase : String, @slop : Int32 = 0, boost : Float64 = 1.0)
      raise ArgumentError.new("PhraseQuery slop must be >= 0, got #{@slop}") if @slop < 0
      super(boost)
    end

    # Creates a `PhraseQuery` by joining `terms` with spaces, with optional `slop` and `boost`.
    #
    # Raises `ArgumentError` if `slop < 0`.
    def initialize(terms : Array(String), @slop : Int32 = 0, boost : Float64 = 1.0)
      raise ArgumentError.new("PhraseQuery slop must be >= 0, got #{@slop}") if @slop < 0
      @phrase = terms.join(' ')
      super(boost)
    end

    # :nodoc:
    protected def matches_analyzed?(
      term_positions : Hash(String, Array(Int32)),
      analyzer : Analyzer,
    ) : Bool
      ptoks = analyzer.tokenize_with_positions(@phrase)
      return false if ptoks.empty?
      if ptoks.size == 1
        return term_positions.has_key?(ptoks[0][0])
      end

      first_pos = ptoks[0][1]
      pos_lists = Array(Slice(Int32)).new(ptoks.size)
      rel_offsets = Array(Int32).new(ptoks.size)
      ptoks.each do |term, pos|
        plist = term_positions[term]?
        return false unless plist
        pos_lists << Slice.new(plist.to_unsafe, plist.size)
        rel_offsets << (pos - first_pos)
      end
      Fulltext.sloppy_phrase_match?(pos_lists, rel_offsets, @slop)
    end
  end

  # Matches documents containing any term starting with normalized `prefix`.
  class PrefixQuery < Query
    # Unnormalized prefix string expanded against the term dictionary.
    getter prefix : String

    # Creates a `PrefixQuery` matching terms starting with `prefix` and optional score `boost`.
    def initialize(@prefix : String, boost : Float64 = 1.0)
      super(boost)
    end

    # :nodoc:
    protected def matches_analyzed?(
      term_positions : Hash(String, Array(Int32)),
      analyzer : Analyzer,
    ) : Bool
      prefs = analyzer.normalize_prefixes(@prefix)
      return false if prefs.empty?
      prefs.any? do |pref|
        term_positions.each_key.any?(&.starts_with?(pref))
      end
    end
  end

  # Matches documents containing any indexed term matching a glob `pattern` (`*`, `?`).
  class WildcardQuery < Query
    # Glob pattern (`*` for zero or more characters, `?` for any single character).
    getter pattern : String

    # Creates a `WildcardQuery` matching `pattern` with optional score `boost`.
    def initialize(@pattern : String, boost : Float64 = 1.0)
      super(boost)
    end

    # :nodoc:
    protected def matches_analyzed?(
      term_positions : Hash(String, Array(Int32)),
      analyzer : Analyzer,
    ) : Bool
      pat = @pattern.downcase
      return false if pat.empty?
      term_positions.each_key.any? { |t| Fulltext.wildcard_match?(pat, t) }
    end
  end

  # Matches documents containing any indexed term within Damerau-Levenshtein
  # `max_edit_distance` (1 or 2) of `term`.
  class FuzzyQuery < Query
    # Target term compared against indexed dictionary terms.
    getter term : String

    # Maximum Damerau-Levenshtein edit distance (`1` or `2`).
    getter max_edit_distance : Int32

    # Creates a `FuzzyQuery` matching terms within `max_edit_distance` edits of `term`.
    #
    # Raises `ArgumentError` unless `max_edit_distance` is `1` or `2`.
    def initialize(@term : String, max_edit_distance : Int32 = 2, boost : Float64 = 1.0)
      raise ArgumentError.new("FuzzyQuery max_edit_distance must be 1 or 2, got #{max_edit_distance}") unless max_edit_distance == 1 || max_edit_distance == 2
      @max_edit_distance = max_edit_distance
      super(boost)
    end

    # :nodoc:
    protected def matches_analyzed?(
      term_positions : Hash(String, Array(Int32)),
      analyzer : Analyzer,
    ) : Bool
      analyzed = analyzer.tokenize(@term)
      target = analyzed.first? || @term.downcase
      return false if target.empty?
      raw_target = @term.downcase
      term_positions.each_key.any? do |t|
        Fulltext.damerau_levenshtein(target, t, @max_edit_distance) <= @max_edit_distance ||
          (raw_target != target && Fulltext.damerau_levenshtein(raw_target, t, @max_edit_distance) <= @max_edit_distance)
      end
    end
  end

  # Boolean combination of sub-queries with `Occur::Must` (`+` / `AND`),
  # `Occur::Should` (`OR`), and `Occur::MustNot` (`-` / `NOT`) clauses.
  #
  # ```
  # query = Fulltext::BooleanQuery.new
  #   .add(Fulltext::TermQuery.new("crystal", boost: 2.0), Fulltext::Occur::Must)
  #   .add(Fulltext::PhraseQuery.new("streaming engine", slop: 1), Fulltext::Occur::Should)
  #   .add(Fulltext::TermQuery.new("deprecated"), Fulltext::Occur::MustNot)
  #
  # query.matches_text?("Crystal streaming engine") # => true
  # ```
  class BooleanQuery < Query
    # Ordered list of `BooleanClause` entries in this boolean query.
    getter clauses : Array(BooleanClause)

    # Creates a `BooleanQuery` from `clauses` with optional score `boost`.
    def initialize(@clauses : Array(BooleanClause) = [] of BooleanClause, boost : Float64 = 1.0)
      super(boost)
    end

    # Appends a new `BooleanClause` for `query` with occurrence `occur` and returns `self`.
    def add(query : Query, occur : Occur = Occur::Should) : self
      @clauses << BooleanClause.new(query, occur)
      self
    end

    # :nodoc:
    protected def matches_analyzed?(
      term_positions : Hash(String, Array(Int32)),
      analyzer : Analyzer,
    ) : Bool
      return false if @clauses.empty?
      has_positive = false
      has_should = false
      should_matched = false

      @clauses.each do |clause|
        case clause.occur
        when .must_not?
          return false if clause.query.matches_analyzed?(term_positions, analyzer)
        when .must?
          has_positive = true
          return false unless clause.query.matches_analyzed?(term_positions, analyzer)
        when .should?
          has_should = true
          should_matched = true if !should_matched && clause.query.matches_analyzed?(term_positions, analyzer)
        end
      end

      if has_positive
        true
      elsif has_should
        should_matched
      else
        # Pure-negation query: matches everything that wasn't excluded by MustNot
        true
      end
    end
  end

  # Lucene-style recursive-descent query parser supporting:
  # - Terms: `crystal`
  # - Quoted phrases & slop: `"streaming engine"`, `"streaming engine"~2`
  # - Prefix & wildcard: `datab*`, `c?yst*l`
  # - Fuzzy edit distance: `crytsal~`, `crytsal~1`, `crytsal~2`
  # - Clause boosts: `crystal^2.5`, `"streaming engine"^3`, `(a OR b)^2`
  # - Unary operators: `+must`, `-must_not`, `NOT term`
  # - Binary operators: `AND`, `OR`, `NOT` (precedence: `NOT` > `AND` > `OR`)
  # - Parenthesized sub-expressions: `(crystal OR rust) AND -python`
  #
  # ```
  # query = Fulltext::QueryParser.parse(%((crytsal~1 OR rust) AND "streaming engine" -python))
  # query.matches_text?("Crystal streaming engine for analytics") # => true
  # query.matches_text?("Crystal streaming engine in Python")     # => false
  # ```
  class QueryParser
    private enum TokKind : UInt8
      LParen
      RParen
      Plus
      Minus
      And
      Or
      Not
      Phrase
      Word
      Eof
    end

    private struct Token
      getter kind : TokKind
      getter text : String
      getter slop : Int32?
      getter fuzzy : Int32?
      getter boost : Float64?

      def initialize(
        @kind : TokKind,
        @text : String = "",
        @slop : Int32? = nil,
        @fuzzy : Int32? = nil,
        @boost : Float64? = nil,
      )
      end
    end

    # Default occurrence assigned to juxtaposed clauses without an explicit operator.
    getter default_occur : Occur

    # Creates a new `QueryParser` using `default_occur` for implicit clauses.
    def initialize(@default_occur : Occur = Occur::Should)
    end

    # Parses `input` into a `Query` AST using the given `default_occur`.
    #
    # Raises `ArgumentError` on malformed query syntax (e.g., unclosed parentheses,
    # unterminated quotes, or invalid boost values).
    def self.parse(input : String, default_occur : Occur = Occur::Should) : Query
      new(default_occur: default_occur).parse(input)
    end

    # Parses `input` into a `Query` AST. Returns an empty `BooleanQuery` for blank input.
    #
    # Raises `ArgumentError` on malformed query syntax.
    def parse(input : String) : Query
      tokens = lex(input)
      return BooleanQuery.new if tokens.size <= 1 # only Eof
      pos = 0
      q, pos = parse_or(tokens, pos)
      if tokens[pos].kind != TokKind::Eof
        raise ArgumentError.new("Unexpected token #{tokens[pos].text.inspect} in query #{input.inspect}")
      end
      q
    end

    private def parse_or(tokens : Array(Token), pos : Int32) : {Query, Int32}
      left, pos = parse_and(tokens, pos)
      return {left, pos} unless tokens[pos].kind == TokKind::Or

      clauses = [BooleanClause.new(left, Occur::Should)]
      while tokens[pos].kind == TokKind::Or
        pos += 1
        right, pos = parse_and(tokens, pos)
        clauses << BooleanClause.new(right, Occur::Should)
      end

      {BooleanQuery.new(clauses), pos}
    end

    private def parse_and(tokens : Array(Token), pos : Int32) : {Query, Int32}
      q, occ, pos = parse_unary(tokens, pos)
      tok = tokens[pos]
      if (tok.kind.eof? || tok.kind.r_paren? || tok.kind.or?) && (occ.nil? || occ.should?)
        return {q, pos}
      end

      items = Array({Query, Occur?}).new(4)
      items << {q, occ}

      loop do
        tok = tokens[pos]
        break if tok.kind.eof? || tok.kind.r_paren? || tok.kind.or?

        if tok.kind.and?
          pos += 1
          # Upgrade previous item to Must if it had no explicit MustNot
          prev_q, prev_occ = items[-1]
          items[-1] = {prev_q, Occur::Must} if prev_occ.nil? || prev_occ.should?
          rq, rocc, pos = parse_unary(tokens, pos)
          items << {rq, rocc == Occur::MustNot ? Occur::MustNot : Occur::Must}
        else
          # Implicit juxtaposition of clauses
          rq, rocc, pos = parse_unary(tokens, pos)
          items << {rq, rocc}
        end
      end

      clauses = Array(BooleanClause).new(items.size)
      items.each do |item_q, item_occ|
        clauses << BooleanClause.new(item_q, item_occ || @default_occur)
      end
      {BooleanQuery.new(clauses), pos}
    end

    private def parse_unary(tokens : Array(Token), pos : Int32) : {Query, Occur?, Int32}
      tok = tokens[pos]
      case tok.kind
      when .plus?
        pos += 1
        q, pos = parse_primary(tokens, pos)
        {q, Occur::Must, pos}
      when .minus?, .not?
        pos += 1
        q, pos = parse_primary(tokens, pos)
        {q, Occur::MustNot, pos}
      else
        q, pos = parse_primary(tokens, pos)
        {q, nil, pos}
      end
    end

    private def parse_primary(tokens : Array(Token), pos : Int32) : {Query, Int32}
      tok = tokens[pos]
      case tok.kind
      when .l_paren?
        pos += 1
        q, pos = parse_or(tokens, pos)
        unless tokens[pos].kind.r_paren?
          raise ArgumentError.new("Unclosed '(' in query")
        end
        rp = tokens[pos]
        pos += 1
        q.boost = rp.boost.not_nil! if rp.boost
        {q, pos}
      when .phrase?
        pos += 1
        q = PhraseQuery.new(tok.text, slop: tok.slop || 0, boost: tok.boost || 1.0)
        {q, pos}
      when .word?
        pos += 1
        boost = tok.boost || 1.0
        if fuzz = tok.fuzzy
          {FuzzyQuery.new(tok.text, max_edit_distance: fuzz, boost: boost), pos}
        elsif tok.text.includes?('*') || tok.text.includes?('?')
          # Pure trailing '*' with no other wildcards -> PrefixQuery for fast dictionary range scan
          if tok.text.ends_with?('*') && !tok.text[0...-1].includes?('*') && !tok.text.includes?('?') && tok.text.size > 1
            {PrefixQuery.new(tok.text[0...-1], boost: boost), pos}
          else
            {WildcardQuery.new(tok.text, boost: boost), pos}
          end
        else
          {TermQuery.new(tok.text, boost: boost), pos}
        end
      else
        raise ArgumentError.new("Unexpected token #{tok.kind} (#{tok.text.inspect}) in query")
      end
    end

    private def lex(src : String) : Array(Token)
      tokens = [] of Token
      i = 0
      len = src.bytesize

      while i < len
        ch = src.byte_at(i).chr
        if ch.ascii_whitespace?
          i += 1
          next
        end

        case ch
        when '('
          tokens << Token.new(TokKind::LParen, "(")
          i += 1
        when ')'
          i += 1
          boost, i = read_optional_boost(src, i, len)
          tokens << Token.new(TokKind::RParen, ")", boost: boost)
        when '+'
          tokens << Token.new(TokKind::Plus, "+")
          i += 1
        when '-'
          tokens << Token.new(TokKind::Minus, "-")
          i += 1
        when '"'
          i += 1
          buf = String::Builder.new
          closed = false
          while i < len
            c = src.byte_at(i).chr
            if c == '\\' && i + 1 < len
              i += 1
              buf << src.byte_at(i).chr
              i += 1
            elsif c == '"'
              closed = true
              i += 1
              break
            else
              buf << c
              i += 1
            end
          end
          raise ArgumentError.new("Unterminated phrase quote in query") unless closed
          phrase_slop : Int32? = nil
          phrase_boost : Float64? = nil
          # Allow ~slop and ^boost in either order
          2.times do
            if i < len && src.byte_at(i) == '~'.ord.to_u8
              i += 1
              num_s = i
              while i < len && src.byte_at(i) >= '0'.ord.to_u8 && src.byte_at(i) <= '9'.ord.to_u8
                i += 1
              end
              phrase_slop = i > num_s ? src.byte_slice(num_s, i - num_s).to_i32 : 0
            elsif i < len && src.byte_at(i) == '^'.ord.to_u8
              phrase_boost, i = read_optional_boost(src, i, len)
            end
          end
          tokens << Token.new(TokKind::Phrase, buf.to_s, slop: phrase_slop, boost: phrase_boost)
        else
          start = i
          while i < len
            b = src.byte_at(i)
            break if b == ' '.ord.to_u8 || b == '\t'.ord.to_u8 || b == '\n'.ord.to_u8 || b == '\r'.ord.to_u8 ||
                     b == '('.ord.to_u8 || b == ')'.ord.to_u8 || b == '"'.ord.to_u8 ||
                     b == '~'.ord.to_u8 || b == '^'.ord.to_u8
            i += 1
          end
          word = src.byte_slice(start, i - start)
          word_fuzzy : Int32? = nil
          word_boost : Float64? = nil
          2.times do
            if i < len && src.byte_at(i) == '~'.ord.to_u8
              i += 1
              num_s = i
              while i < len && src.byte_at(i) >= '0'.ord.to_u8 && src.byte_at(i) <= '9'.ord.to_u8
                i += 1
              end
              word_fuzzy = i > num_s ? src.byte_slice(num_s, i - num_s).to_i32.clamp(1, 2) : 2
            elsif i < len && src.byte_at(i) == '^'.ord.to_u8
              word_boost, i = read_optional_boost(src, i, len)
            end
          end

          if word_fuzzy.nil? && word_boost.nil? && word == "AND"
            tokens << Token.new(TokKind::And, word)
          elsif word_fuzzy.nil? && word_boost.nil? && word == "OR"
            tokens << Token.new(TokKind::Or, word)
          elsif word_fuzzy.nil? && word_boost.nil? && word == "NOT"
            tokens << Token.new(TokKind::Not, word)
          else
            tokens << Token.new(TokKind::Word, word, fuzzy: word_fuzzy, boost: word_boost)
          end
        end
      end

      tokens << Token.new(TokKind::Eof, "")
      tokens
    end

    private def read_optional_boost(src : String, i : Int32, len : Int32) : {Float64?, Int32}
      return {nil, i} unless i < len && src.byte_at(i) == '^'.ord.to_u8
      i += 1
      start = i
      while i < len
        b = src.byte_at(i)
        break unless (b >= '0'.ord.to_u8 && b <= '9'.ord.to_u8) || b == '.'.ord.to_u8
        i += 1
      end
      raise ArgumentError.new("Expected numeric boost after '^'") if i == start
      val = src.byte_slice(start, i - start).to_f64? || raise ArgumentError.new("Invalid boost value")
      {val, i}
    end
  end

  private struct HighlightMatcher
    getter exact_terms : Set(String)
    getter prefixes : Array(String)
    getter wildcards : Array(String)
    getter fuzzies : Array({String, Int32})

    def initialize
      @exact_terms = Set(String).new
      @prefixes = [] of String
      @wildcards = [] of String
      @fuzzies = [] of {String, Int32}
    end

    def collect(query : Query, analyzer : Analyzer) : Nil
      case query
      when TermQuery
        analyzer.tokenize(query.term).each { |t| @exact_terms << t }
      when PhraseQuery
        analyzer.tokenize(query.phrase).each { |t| @exact_terms << t }
      when PrefixQuery
        analyzer.normalize_prefixes(query.prefix).each { |p| @prefixes << p }
      when WildcardQuery
        @wildcards << query.pattern.downcase unless query.pattern.empty?
      when FuzzyQuery
        t = analyzer.tokenize(query.term).first? || query.term.downcase
        @fuzzies << {t, query.max_edit_distance} unless t.empty?
      when BooleanQuery
        query.clauses.each do |c|
          next if c.occur.must_not?
          collect(c.query, analyzer)
        end
      end
    end

    def matches?(analyzed_term : String, raw_lower : String) : Bool
      return true if @exact_terms.includes?(analyzed_term)
      return true if @prefixes.any? { |p| analyzed_term.starts_with?(p) || raw_lower.starts_with?(p) }
      return true if @wildcards.any? { |w| Fulltext.wildcard_match?(w, analyzed_term) || Fulltext.wildcard_match?(w, raw_lower) }
      @fuzzies.any? do |target, dist|
        Fulltext.damerau_levenshtein(target, analyzed_term, dist) <= dist ||
          Fulltext.damerau_levenshtein(target, raw_lower, dist) <= dist
      end
    end
  end

  # Generates a highlighted snippet of at most `max_len` characters (excluding
  # tags and ellipsis markers), wrapping query-matching tokens in `pre_tag` and
  # `post_tag`.
  #
  # When `text` is longer than `max_len`, selects a window centered around the
  # densest cluster of matched tokens snapped to word boundaries, prefixing and
  # suffixing `"..."` where truncated. Accepts either a pre-parsed `Query` or a
  # Lucene query string (falling back to plain analyzed tokenization if `query`
  # is not valid Lucene syntax).
  #
  # ```
  # Fulltext.highlight(
  #   "Crystal streaming engine for fast analytics",
  #   %("streaming engine"),
  #   pre_tag: "<mark>",
  #   post_tag: "</mark>",
  # )
  # # => "Crystal <mark>streaming</mark> <mark>engine</mark> for fast analytics"
  # ```
  def self.highlight(
    text : String,
    query : String | Query,
    analyzer : Analyzer = Analyzer.new,
    pre_tag : String = "<b>",
    post_tag : String = "</b>",
    max_len : Int32 = 160,
  ) : String
    return "" if text.empty? || max_len <= 0

    matcher = HighlightMatcher.new
    if query.is_a?(Query)
      matcher.collect(query, analyzer)
    else
      parsed = begin
        QueryParser.parse(query)
      rescue ArgumentError
        nil
      end
      if parsed
        matcher.collect(parsed, analyzer)
      else
        analyzer.tokenize(query).each { |t| matcher.exact_terms << t }
      end
    end

    # Scan raw token character spans in `text`
    # Track {char_start, char_end, matched}
    chars = text.chars
    n = chars.size
    spans = [] of {Int32, Int32}
    i = 0
    while i < n
      unless chars[i].alphanumeric?
        i += 1
        next
      end
      s = i
      while i < n && chars[i].alphanumeric?
        i += 1
      end
      raw = String.build do |io|
        (s...i).each { |k| io << chars[k] }
      end
      raw_lower = raw.downcase
      analyzed = analyzer.tokenize(raw)
      matched = if analyzed.empty?
                  matcher.matches?(raw_lower, raw_lower)
                else
                  analyzed.any? { |t| matcher.matches?(t, raw_lower) }
                end
      spans << {s, i} if matched
    end

    # Pick snippet window [win_start, win_end) of length <= max_len
    win_start = 0
    win_end = Math.min(n, max_len)

    if n > max_len && !spans.empty?
      # Choose window containing the highest count of matched spans (centered around first match in best cluster)
      best_count = -1
      best_center = spans[0][0]
      spans.each_with_index do |(s0, _), idx|
        cnt = 0
        j = idx
        while j < spans.size && spans[j][1] - s0 <= max_len
          cnt += 1
          j += 1
        end
        if cnt > best_count
          best_count = cnt
          last_end = spans[j - 1][1]
          best_center = (s0 + last_end) // 2
        end
      end

      win_start = Math.max(0, best_center - max_len // 2)
      win_end = Math.min(n, win_start + max_len)
      if win_end == n
        win_start = Math.max(0, n - max_len)
      end

      # Snap window boundaries to whitespace so we don't slice words in half
      if win_start > 0
        k = win_start
        while k < win_end && chars[k].alphanumeric?
          k += 1
        end
        while k < win_end && !chars[k].alphanumeric?
          k += 1
        end
        win_start = k if k < win_end && (spans.any? { |s, e| s >= k && e <= win_end })
      end
      if win_end < n
        k = win_end
        while k > win_start && chars[k - 1].alphanumeric?
          k -= 1
        end
        while k > win_start && !chars[k - 1].alphanumeric?
          k -= 1
        end
        win_end = k if k > win_start && (spans.any? { |s, e| s >= win_start && e <= k })
      end
    end

    String.build do |io|
      io << "..." if win_start > 0
      cursor = win_start
      spans.each do |s, e|
        next if e <= win_start || s >= win_end
        cs = s < win_start ? win_start : s
        ce = e > win_end ? win_end : e
        if cs > cursor
          (cursor...cs).each { |k| io << chars[k] }
        end
        io << pre_tag
        (cs...ce).each { |k| io << chars[k] }
        io << post_tag
        cursor = ce
      end
      if cursor < win_end
        (cursor...win_end).each { |k| io << chars[k] }
      end
      io << "..." if win_end < n
    end
  end
end
