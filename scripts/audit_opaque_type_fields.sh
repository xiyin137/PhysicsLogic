#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

MODE="${1:-audit}"

ruby - "$MODE" <<'RUBY'
mode = ARGV.fetch(0, "audit")

Record = Struct.new(
  :file, :line, :declaration, :field, :status, :reason, keyword_init: true
)

INPUT_NAME_RE = /
  Action|Admissible|Algorithm|Bare|Bicategory|Bordism|Carrier|Category|
  Center|Cochain|Compact|Component|Concrete|Configuration|Connection|
  Constraint|Coset|Coupling|Curvature|Datum|Data|Determinant|Dirac|
  Dist|Dual|Eigenspace|Element|Energy|Evidence|Field|Flux|Fock|
  Functional|Gauge|Group|Hilbert|History|Kinematic|Knot|Label|
  Lagrangian|Level|Link|Manifold|Measure|Mode|Object|Observable|
  Operator|Outcome|Parameter|Part|Physical|Polynomial|Prediction|
  Premise|Primal|Quantity|Regulated|Regulator|Renormalized|
  Representative|Scale|Scheme|Sector|Sheaf|Source|Space|Spin|State|
  Structure|Target|Theory|Total|Transform|Trial|Value|Witness
/ix

BOUNDARY_RE = /
  SourceClaim|PhysicsAssumption|MathSupportAssumption|SupportId|
  AssumptionId|SourceLocator|SupportHeader|ClaimHeader|Boundary|
  boundary|assumption|support|hypothesis|input
/x

LAW_RE = /
  :\s*Prop\b|(?:->|→)\s*Prop\b|_eq\b|_ne\b|_matches\b|matches|
  law|Law|invariant|Invariant|preserves|Preserves|compatible|
  Compatible|nonzero|Nonzero|is[A-Z]|has[A-Z]|exists
/x

DECL_RE = /^\s*(structure|class)\s+([A-Za-z0-9_'.]+)\b/
FIELD_RE = /^\s+([A-Za-z_][A-Za-z0-9_']*)\s*:\s*Type(?:\s*(?:\*|_|[A-Za-z0-9_]+|→|->|$))/

def active_code_lines(path)
  lines = File.readlines(path, chomp: true)
  active = []
  depth = 0
  lines.each do |line|
    stripped = line.dup
    if depth.positive?
      depth += stripped.scan(%r{/-}).length
      depth -= stripped.scan(%r{-/}).length
      depth = 0 if depth.negative?
      active << nil
      next
    end

    if stripped =~ %r{/-}
      before = stripped.split(%r{/-}, 2).first
      depth += stripped.scan(%r{/-}).length
      depth -= stripped.scan(%r{-/}).length
      depth = 0 if depth.negative?
      active << before
    else
      active << stripped
    end
  end
  [lines, active]
end

def namespace_stack(active, idx)
  stack = []
  (0..idx).each do |i|
    line = active[i]
    next unless line

    if line =~ /^\s*namespace\s+(.+?)\s*$/
      stack.concat(Regexp.last_match(1).split(/\s+/))
    elsif line =~ /^\s*end(?:\s+(.+?))?\s*$/
      name = Regexp.last_match(1)
      if name && !name.empty?
        stack = stack[0, [stack.length - name.split(/\s+/).length, 0].max]
      else
        stack.pop
      end
    end
  end
  stack
end

def full_name(active, idx, local)
  ([*namespace_stack(active, idx), local]).join(".")
end

def decl_block(lines, active, start)
  block = []
  i = start
  while i < lines.length
    line = active[i]
    if i > start && line && line =~ /^\s*(structure|class|inductive|def|abbrev|theorem|lemma|instance|namespace|end)\b/
      break
    end
    block << lines[i]
    i += 1
  end
  [block, i]
end

records = []
Dir.glob("PhysicsLogic/**/*.lean").sort.each do |file|
  lines, active = active_code_lines(file)
  i = 0
  while i < lines.length
    line = active[i]
    if line && line =~ DECL_RE
      local = Regexp.last_match(2)
      block, next_i = decl_block(lines, active, i)
      text = block.join("\n")
      declaration = full_name(active, i, local)
      has_laws = text.match?(LAW_RE)
      has_boundary = text.match?(BOUNDARY_RE)

      block.each_with_index do |block_line, offset|
        next unless block_line =~ FIELD_RE

        field = Regexp.last_match(1)
        name_signal = "#{declaration}.#{field}".match?(INPUT_NAME_RE)
        status, reason =
          if has_boundary
            ["boundary-backed", "declaration carries explicit support/source/assumption boundary vocabulary"]
          elsif has_laws
            ["law-bearing", "declaration includes Prop/law fields constraining the opaque carrier"]
          elsif name_signal
            ["named-paper-input", "opaque carrier is explicitly named as a paper-level input kind"]
          else
            ["unjustifiedOpaqueType", "opaque carrier lacks law, boundary, or explicit paper-input naming signal"]
          end
        records << Record.new(
          file: file,
          line: i + offset + 1,
          declaration: declaration,
          field: field,
          status: status,
          reason: reason
        )
      end
      i = [next_i, i + 1].max
    else
      i += 1
    end
  end
end

if mode == "--summary"
  puts "opaque type field audit"
  puts "total opaque Type fields: #{records.length}"
  puts
  puts "by status:"
  records.group_by(&:status).sort.each do |status, items|
    puts "  #{status}: #{items.length}"
  end
  exit(records.any? { |record| record.status == "unjustifiedOpaqueType" } ? 1 : 0)
end

failures = records.select { |record| record.status == "unjustifiedOpaqueType" }
if failures.empty?
  puts "[ok] opaque Type fields are law-bearing, boundary-backed, or explicit paper inputs"
else
  failures.each do |record|
    puts "#{record.file}:#{record.line}: #{record.declaration}.#{record.field} [#{record.status}] #{record.reason}"
  end
  abort "[fail] opaque type field audit"
end
RUBY
