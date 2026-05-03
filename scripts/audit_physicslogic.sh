#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

RUN_BUILD=1
if [[ "${1:-}" == "--skip-build" ]]; then
  RUN_BUILD=0
fi

failures=0

section() {
  printf '\n== %s ==\n' "$1"
}

note_ok() {
  printf '[ok] %s\n' "$1"
}

note_fail() {
  printf '[fail] %s\n' "$1"
  failures=1
}

count_matches() {
  local pattern="$1"
  shift
  { rg -n "$pattern" "$@" || true; } | wc -l | tr -d '[:space:]'
}

check_no_matches() {
  local label="$1"
  local pattern="$2"
  shift 2
  local tmp
  tmp="$(mktemp)"
  if rg -n "$pattern" "$@" > "$tmp"; then
    cat "$tmp"
    note_fail "$label"
  else
    note_ok "$label"
  fi
  rm -f "$tmp"
}

if [[ "$RUN_BUILD" == 1 ]]; then
  section "Lean builds"
  lake build PhysicsLogic
  lake build PhysicsLogicTest
else
  section "Lean builds"
  note_ok "skipped by --skip-build"
fi

section "Patch hygiene"
if git diff --check; then
  note_ok "git diff --check"
else
  note_fail "git diff --check"
fi

line_count="$(wc -l < scripts/audit_physicslogic.sh | tr -d '[:space:]')"
printf 'audit script lines: %s / 200\n' "$line_count"
if (( line_count <= 200 )); then
  note_ok "audit script stays compact"
else
  note_fail "audit script stays compact"
fi

section "Coordination policy"
if rg -q '^# Agents Chat — PhysicsLogic Coordination' agents_chat.md; then
  note_ok "agents chat carries restart coordination policy"
else
  note_fail "agents chat carries restart coordination policy"
fi
if rg -q '^## Line-Read Rewrite Mandate\b' AGENTS.md; then
  note_ok "AGENTS carries line-read rewrite mandate"
else
  note_fail "AGENTS carries line-read rewrite mandate"
fi

section "Trusted-base and placeholder hygiene"
check_no_matches "no axiom declarations" '^\s*axiom\b' PhysicsLogic PhysicsLogicTest.lean --glob '*.lean'
check_no_matches "no Bool checklist fields" '\bBool\b' PhysicsLogic PhysicsLogicTest.lean --glob '*.lean'
check_no_matches "no Classical.choose escapes" '\bClassical\.choose\b' PhysicsLogic PhysicsLogicTest.lean --glob '*.lean'
check_no_matches "no direct True placeholders" '(:=|:)\s*True\s*(?:--.*)?$' PhysicsLogic PhysicsLogicTest.lean --glob '*.lean'
check_no_matches "no trivial True lambdas" 'fun\s+_\s*=>\s*True\b' PhysicsLogic PhysicsLogicTest.lean --glob '*.lean'
check_no_matches "no theorem pass-through naming" '^\s*theorem\s+[^:\s]*_via_assumption\b' PhysicsLogic PhysicsLogicTest.lean --glob '*.lean'
ruby <<'RUBY' || failures=1
bad = []
fields = { "argumentChain" => "argument chain", "theoremInventory" => "theorem inventory", "requiredLedgers" => "required ledger" }
Dir.glob("PhysicsLogic/Papers/*.lean").each do |path|
  File.read(path).scan(/def readerReconstruction : ReaderReconstructionTest :=\s*\{(.*?)\n\s*\}/m).each { |body| fields.each { |field, label| bad << "#{path}: readerReconstruction missing #{label}" unless body.first.include?("#{field} :=") && body.first !~ /#{field}\s*:=\s*\[\s*\]/m } }
end
bad.empty? ? puts("[ok] paper reader records expose reconstruction inventories") : (puts(bad); abort("[fail] paper reader reconstruction inventories"))
RUBY

section "Sorry budget"
sorry_count="$(count_matches '\bsorry\b' PhysicsLogic PhysicsLogicTest.lean --glob '*.lean')"
sorry_budget="${MAX_SORRY_COUNT:-2}"
printf 'sorry count: %s / %s\n' "$sorry_count" "$sorry_budget"
if (( sorry_count <= sorry_budget )); then
  note_ok "sorry count budget"
else
  note_fail "sorry count budget"
fi
ruby <<'RUBY' || failures=1
targets = Dir.glob("PhysicsLogic/**/*.lean") + ["PhysicsLogicTest.lean"]
bad = []

targets.each do |path|
  lines = File.readlines(path, chomp: true)
  lines.each_with_index do |line, idx|
    next unless line =~ /^\s*(?:theorem|lemma)\s+/
    block = lines[idx, 20].join("\n")
    next unless block.include?("sorry")
    doc = idx.positive? && lines[idx - 1].strip.start_with?("/--")
    bad << "#{path}:#{idx + 1}" unless doc
  end
end

if bad.empty?
  puts "[ok] sorry theorem declarations have docstrings"
else
  puts bad
  abort "[fail] sorry theorem declaration without docstring"
end
RUBY

section "Generated audits"
definition_tmp="$(mktemp)"
declaration_tmp="$(mktemp)"
trap 'rm -f "$definition_tmp" "$declaration_tmp"' EXIT

if scripts/audit_definition_soundness.sh --summary; then
  note_ok "definition-soundness summary generated"
else
  note_fail "definition-soundness summary generated"
fi
if scripts/audit_definition_soundness.sh > "$definition_tmp" &&
    cmp -s "$definition_tmp" docs/audits/definition_soundness.csv; then
  note_ok "definition-soundness inventory is current"
else
  note_fail "definition-soundness inventory is current"
fi

if scripts/audit_declaration_classification.sh --summary; then
  note_ok "declaration-classification summary generated"
else
  note_fail "declaration-classification summary generated"
fi
if scripts/audit_declaration_classification.sh > "$declaration_tmp" &&
    cmp -s "$declaration_tmp" docs/audits/declaration_classification.csv; then
  note_ok "declaration-classification inventory is current"
else
  note_fail "declaration-classification inventory is current"
fi

ruby - "$declaration_tmp" <<'RUBY' || failures=1
require "csv"

path = ARGV.fetch(0)
max_aod = Integer(ENV.fetch("MAX_ARITHMETIC_ON_DEFINITION", "0"))
classification_budgets = {
  "Theatre" => 0,
  "Wrapper" => 0,
  "LiteralPhysicsResult" => 0,
  "GapDischarge" => 0,
}

counts = Hash.new(0)
violations = Hash.new(0)
CSV.foreach(path, headers: true) do |row|
  counts[row.fetch("classification")] += 1
  violations[row.fetch("layer_violation")] += 1
end

failed = false
classification_budgets.each do |classification, max|
  actual = counts[classification]
  puts "declaration classification #{classification}: #{actual} / #{max}"
  failed ||= actual > max
end
puts "declaration classification ArithmeticOnDefinition: #{counts["ArithmeticOnDefinition"]} / #{max_aod}"
failed ||= counts["ArithmeticOnDefinition"] > max_aod
puts "declaration classification SorryStub: #{counts["SorryStub"]}"
puts "declaration layer_violation=yes: #{violations["yes"]} / 0"
failed ||= violations["yes"] > 0
exit(failed ? 1 : 0)
RUBY

section "Result"
if [[ "$failures" == 0 ]]; then
  note_ok "physicslogic local audit passed"
else
  note_fail "physicslogic local audit failed"
  exit 1
fi
