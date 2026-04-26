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

count_matches() {
  local pattern="$1"
  shift
  { rg -n "$pattern" "$@" || true; } | wc -l | tr -d '[:space:]'
}

if [[ "$RUN_BUILD" == 1 ]]; then
  section "Lean builds"
  lake build PhysicsLogic
  lake build PhysicsLogicTest
else
  section "Lean builds"
  note_ok "skipped by --skip-build"
fi

section "Whitespace and patch hygiene"
if git diff --check; then
  note_ok "git diff --check"
else
  note_fail "git diff --check"
fi

section "Forbidden placeholder forms"
check_no_matches "no sorry or axiom declarations" '^\s*(sorry|axiom)\b' PhysicsLogic PhysicsLogicTest.lean --glob '*.lean'
check_no_matches "no theorem pass-through naming" '^\s*theorem\s+[^:\s]*_via_assumption\b' PhysicsLogic PhysicsLogicTest.lean --glob '*.lean'
check_no_matches "no Bool checklist fields" '\bBool\b' PhysicsLogic PhysicsLogicTest.lean --glob '*.lean'

section "Notes field drift budget"
max_default_notes=129
max_total_notes=201
default_notes="$(count_matches '\bnotes\s*:\s*String\s*:=\s*""' PhysicsLogic --glob '*.lean')"
total_notes="$(count_matches '\bnotes\s*(:=|:)\s*' PhysicsLogic --glob '*.lean')"
printf 'default notes fields: %s / %s\n' "$default_notes" "$max_default_notes"
printf 'total notes declarations/assignments: %s / %s\n' "$total_notes" "$max_total_notes"
if (( default_notes <= max_default_notes )); then
  note_ok "default notes field budget"
else
  note_fail "default notes field budget"
fi
if (( total_notes <= max_total_notes )); then
  note_ok "total notes occurrence budget"
else
  note_fail "total notes occurrence budget"
fi

section "Theorem pass-through scan"
ruby <<'RUBY' || failures=1
targets = Dir.glob("PhysicsLogic/**/*.lean") + ["PhysicsLogicTest.lean"]
bad = []

targets.each do |path|
  next unless File.file?(path)
  lines = File.readlines(path, chomp: true)
  i = 0
  while i < lines.length
    if lines[i] =~ /^\s*theorem\s+([^\s:]+)/
      name = Regexp.last_match(1)
      start_line = i + 1
      block = []
      j = i
      while j < lines.length
        line = lines[j]
        if j > i && line =~ /^\S/ && line !~ /^\s*\|/ && line !~ /^\s*(by|exact|intro|have|let|match|cases|simp|constructor|refine|apply|rw|rfl|left|right|omega|aesop)\b/
          break
        end
        block << line
        break if j > i && line =~ /^\s*exact\s+h(_phys|Physics)\b/
        j += 1
      end
      text = block.join("\n")
      if text =~ /\bexact\s+h(_phys|Physics)\b/ && text !~ /\bconstructor\b|\bhave\b|\bsimp\b|\bapply\b|\brefine\b|\bcases\b|\bmatch\b/
        bad << "#{path}:#{start_line}: #{name}"
      end
      i = [j, i + 1].max
    else
      i += 1
    end
  end
end

if bad.empty?
  puts "[ok] no theorem blocks are pure assumption pass-throughs"
else
  puts bad
  abort "[fail] theorem blocks still pass assumptions through directly"
end
RUBY

section "Bare Prop field audit"
ruby <<'RUBY' || failures=1
allowed = %w[
  statement
  premise
  conclusion
  establishesClaim
  requiresConcreteInstance
  requiresMathDebtAudit
  symmetryAllowed
  lowEnergySubspaceFinite
  finiteDimensional
]

bad = []
Dir.glob("PhysicsLogic/**/*.lean").each do |path|
  File.readlines(path, chomp: true).each_with_index do |line, idx|
    next unless line =~ /^\s+([A-Za-z_][A-Za-z0-9_']*)\s*:\s*Prop\s*(?:--.*)?$/
    field = Regexp.last_match(1)
    next if allowed.include?(field)
    bad << "#{path}:#{idx + 1}: #{line.strip}"
  end
end

if bad.empty?
  puts "[ok] bare Prop fields are limited to audited structural slots"
else
  puts bad
  abort "[fail] unaudited bare Prop fields found"
end
RUBY

section "Result"
if [[ "$failures" == 0 ]]; then
  note_ok "physicslogic local audit passed"
else
  note_fail "physicslogic local audit failed"
  exit 1
fi
