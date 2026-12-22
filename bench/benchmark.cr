require "json"
require "../src/fulltext"

struct BenchResult
  include JSON::Serializable

  getter name : String
  getter iterations : Int32
  getter min_ms : Float64
  getter median_ms : Float64
  getter p95_ms : Float64
  getter ops_per_sec : Float64
  getter items_per_sec : Float64
  getter unit : String

  def initialize(
    @name : String,
    @iterations : Int32,
    @min_ms : Float64,
    @median_ms : Float64,
    @p95_ms : Float64,
    @ops_per_sec : Float64,
    @items_per_sec : Float64,
    @unit : String,
  )
  end
end

struct BenchReport
  include JSON::Serializable

  getter shard : String
  getter benchmarks : Array(BenchResult)

  def initialize(@shard : String, @benchmarks : Array(BenchResult))
  end
end

def run_bench(
  name : String,
  items_per_iter : Int64,
  unit : String,
  warmup : Int32 = 2,
  iterations : Int32 = 10,
  &
) : BenchResult
  warmup.times { yield }

  samples = Array(Float64).new(iterations)
  iterations.times do
    t0 = Time.instant
    yield
    samples << (Time.instant - t0).total_milliseconds
  end

  samples.sort!
  min_ms = samples.first
  median_ms = if samples.size.odd?
                samples[samples.size // 2]
              else
                (samples[samples.size // 2 - 1] + samples[samples.size // 2]) / 2.0
              end
  p95_idx = Math.min(samples.size - 1, ((samples.size - 1) * 0.95).ceil.to_i)
  p95_ms = samples[p95_idx]

  safe_median = median_ms > 0.0 ? median_ms : 1e-6
  ops_per_sec = 1000.0 / safe_median
  items_per_sec = items_per_iter.to_f64 * ops_per_sec

  BenchResult.new(
    name: name,
    iterations: iterations,
    min_ms: min_ms.round(3),
    median_ms: median_ms.round(3),
    p95_ms: p95_ms.round(3),
    ops_per_sec: ops_per_sec.round(1),
    items_per_sec: items_per_sec.round(1),
    unit: unit,
  )
end

def emit_report(report : BenchReport, json_mode : Bool) : Nil
  if json_mode
    puts report.to_json
  else
    puts "Benchmark Report: #{report.shard}"
    puts sprintf("%-36s %6s %10s %10s %10s %12s %16s %s",
      "Name", "Iters", "Min(ms)", "Med(ms)", "P95(ms)", "Ops/s", "Throughput", "Unit")
    puts "-" * 116
    report.benchmarks.each do |b|
      puts sprintf("%-36s %6d %10.3f %10.3f %10.3f %12.1f %16.1f %s",
        b.name, b.iterations, b.min_ms, b.median_ms, b.p95_ms, b.ops_per_sec, b.items_per_sec, b.unit)
    end
  end
end

json_mode = ARGV.includes?("--json")
results = [] of BenchResult
sink = 0_i64

services = [
  "auth", "billing", "checkout", "gateway", "ingestion", "compactor", "query-engine", "scheduler",
  "catalog", "inventory", "shipping", "notifications", "analytics", "telemetry", "router", "cache-proxy",
]
levels = ["INFO", "INFO", "INFO", "WARN", "ERROR", "DEBUG"]
regions = ["us-east-1", "us-west-2", "eu-west-1", "eu-central-1", "ap-southeast-1", "ap-northeast-1"]
templates = [
  "request completed within slo budget on primary cluster",
  "healthcheck ok worker pool steady state",
  "metrics snapshot exported to collector endpoint",
  "cache hit served normalized user profile payload",
  "scheduled heartbeat verified peer node liveness",
  "batch ingest appended columnar records to hot tier",
  "http response dispatched downstream client keepalive",
  "background gc reclaimed expired temporary segments",
  "connection timeout on upstream redis cluster retrying handshake",
  "payment transaction settled successfully for merchant invoice",
  "compaction merged cold columnar segments cleanly",
  "rate limiter throttled burst traffic from edge proxy worker",
  "database deadlock detected during transactional manifest commit",
  "streaming pipeline checkpoint flushed durable wal watermark",
  "vectorized hash aggregation spilled partition buffer to disk",
  "authentication token validated against distributed session cache",
  "tls certificate rotation completed on ingress load balancer",
  "circuit breaker tripped after repeated upstream gateway failures",
  "oom memory limit exceeded during large sort operator execution",
  "schema evolution added nullable metadata column to manifest",
  "raft leader election stabilized after transient network partition",
  "multipart upload finalized segment checksum verified",
  "query planner pushed zone map predicate down to cold reader",
  "slow query warning exceeded threshold on full table scan",
]

num_docs = 20_000
logs = Array(String).new(num_docs) do |i|
  svc = services[i % services.size]
  lvl = levels[(i // 3) % levels.size]
  reg = regions[(i // 7) % regions.size]
  tpl_idx = if (i % 29) == 0
              8 + ((i // 29) % 16)
            else
              i % 8
            end
  "#{lvl} service=#{svc} region=#{reg} host=node#{i % 64} latency_ms=#{(i * 17) % 500} #{templates[tpl_idx]}"
end

# --- 1. fulltext_index_20k_docs ---
built_index : Fulltext::InvertedIndex? = nil
results << run_bench("fulltext_index_20k_docs", num_docs.to_i64, "docs/s", warmup: 2, iterations: 7) do
  idx = Fulltext::InvertedIndex.new
  num_docs.times do |i|
    idx.add_document(i.to_i64, logs[i])
  end
  raise "Expected #{num_docs} docs" unless idx.doc_count == num_docs.to_i64
  sink &+= idx.term_count.to_i64
  built_index = idx
end

shared_index = built_index.not_nil!

multi_term_queries = [
  "connection timeout redis",
  "payment invoice merchant",
  "compaction columnar segments",
  "database deadlock manifest",
  "streaming checkpoint watermark",
  "vectorized aggregation spilled",
  "tls certificate ingress",
  "circuit breaker gateway",
  "oom memory sort",
  "raft leader partition",
  "multipart upload checksum",
  "zone map predicate",
]
phrase_queries = [
  "connection timeout",
  "database deadlock",
  "columnar segments",
  "circuit breaker",
  "raft leader",
  "slow query",
]
lucene_queries = [
  "(connection AND timeout) -healthcheck",
  "datab* AND deadlock",
  "dealdock~1",
  %("circuit breaker"~1 AND gateway),
  "c?rtificate AND ingress",
  "raft^2.0 OR watermark",
]

# --- 2. fulltext_bm25_disjunctive_1k ---
results << run_bench("fulltext_bm25_disjunctive_1k", 1_000_i64, "queries/s", warmup: 2, iterations: 10) do
  total_hits = 0_i64
  1_000.times do |i|
    hits = shared_index.search(multi_term_queries[i % multi_term_queries.size], limit: 10, match_all: false)
    total_hits += hits.size.to_i64
  end
  raise "Expected search hits" unless total_hits > 0_i64
  sink &+= total_hits
end

# --- 3. fulltext_bm25_conjunctive_1k ---
results << run_bench("fulltext_bm25_conjunctive_1k", 1_000_i64, "queries/s", warmup: 2, iterations: 10) do
  total_hits = 0_i64
  1_000.times do |i|
    hits = shared_index.search(multi_term_queries[i % multi_term_queries.size], limit: 10, match_all: true)
    total_hits += hits.size.to_i64
  end
  raise "Expected search hits" unless total_hits > 0_i64
  sink &+= total_hits
end

# --- 4. fulltext_phrase_search_1k ---
results << run_bench("fulltext_phrase_search_1k", 1_000_i64, "queries/s", warmup: 2, iterations: 10) do
  total_hits = 0_i64
  1_000.times do |i|
    hits = shared_index.search_phrase(phrase_queries[i % phrase_queries.size], limit: 10)
    total_hits += hits.size.to_i64
  end
  raise "Expected phrase hits" unless total_hits > 0_i64
  sink &+= total_hits
end

# --- 5. fulltext_lucene_query_250 ---
results << run_bench("fulltext_lucene_query_250", 250_i64, "queries/s", warmup: 2, iterations: 7) do
  total_hits = 0_i64
  250.times do |i|
    hits = shared_index.search_query(lucene_queries[i % lucene_queries.size], limit: 10)
    total_hits += hits.size.to_i64
  end
  raise "Expected lucene hits" unless total_hits > 0_i64
  sink &+= total_hits
end

# --- 6. fulltext_trigram_index_20k ---
built_trigram : Fulltext::TrigramIndex? = nil
results << run_bench("fulltext_trigram_index_20k", num_docs.to_i64, "docs/s", warmup: 2, iterations: 7) do
  ti = Fulltext::TrigramIndex.for_rows(num_docs)
  num_docs.times do |i|
    ti.add_text(logs[i])
  end
  sink &+= ti.bit_count.to_i64
  built_trigram = ti
end

shared_trigram = built_trigram.not_nil!
trigram_probes = [
  "connection timeout",
  "deadlock detected",
  "nonexistent_xyz_pattern",
  "circuit breaker",
  "unknown_missing_token",
  "raft leader",
].map { |s| Fulltext::TrigramIndex.precompute_hashes(s) }

# --- 7. fulltext_trigram_probe_50k ---
results << run_bench("fulltext_trigram_probe_50k", 50_000_i64, "probes/s", warmup: 2, iterations: 10) do
  matches = 0_i64
  50_000.times do |i|
    matches += 1_i64 if shared_trigram.might_contain_hashes?(trigram_probes[i % trigram_probes.size])
  end
  raise "Expected trigram matches" unless matches > 0_i64
  sink &+= matches
end

# --- 8. fulltext_segment_roundtrip_20k ---
results << run_bench("fulltext_segment_roundtrip_20k", num_docs.to_i64, "docs/s", warmup: 2, iterations: 7) do
  seg = shared_index.to_segment
  raw = seg.to_bytes
  restored = Fulltext::InvertedIndexSegment.from_bytes(raw)
  raise "Expected #{num_docs} restored docs" unless restored.doc_count == num_docs.to_i64
  sink &+= raw.size.to_i64 + restored.term_count.to_i64
end

raise "Unexpected sink" if sink == -1_i64
emit_report(BenchReport.new("fulltext", results), json_mode)
