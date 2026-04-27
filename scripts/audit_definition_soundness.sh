#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

MODE="${1:-csv}"

ruby - "$MODE" <<'RUBY'
require "csv"

mode = ARGV[0] || "csv"

Record = Struct.new(
  :file, :line, :name, :kind, :faithful, :non_vacuous, :coherent,
  :honest_gaps, :reader_useful, :verdict, :reason, keyword_init: true
)

def active_code_lines(path)
  lines = File.readlines(path, chomp: true)
  active = []
  depth = 0
  lines.each do |line|
    stripped = line.dup
    if depth > 0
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
    next if line.nil?
    if line =~ /^\s*namespace\s+(.+?)\s*$/
      stack.concat(Regexp.last_match(1).split(/\s+/))
    elsif line =~ /^\s*end(?:\s+(.+?))?\s*$/
      name = Regexp.last_match(1)
      if name && !name.empty?
        count = name.split(/\s+/).length
        stack = stack[0, [stack.length - count, 0].max]
      else
        stack.pop
      end
    end
  end
  stack
end

def full_name(active, idx, local_name)
  ([*namespace_stack(active, idx), local_name]).join(".")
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

def constructor_count(text)
  body = text.lines.map(&:strip).reject(&:empty?)
  bars = body.count { |line| line.start_with?("|") }
  return bars if bars.positive?
  where = body.index { |line| line =~ /\bwhere\b/ }
  return 0 unless where
  body[(where + 1)..]&.count { |line| line =~ /^\s*[A-Za-z_][A-Za-z0-9_']*(\s|$)/ } || 0
end

def field_lines(text)
  text.lines.select do |line|
    line =~ /^\s+[\p{L}_][\p{L}\p{N}_']*\s*:/u &&
      line !~ /^\s*\|/ &&
      line !~ /\bwhere\b/
  end
end

def typed_identifier_wrapper?(fq, text)
  fields = field_lines(text)
  fields.length == 1 &&
    fields.first =~ /:\s*String\b/ &&
    fq =~ /(^|\.)([A-Za-z0-9_]*Id|CitationKey)$/
end

def class_extends_contract?(kind, text)
  kind == "class" && text =~ /\bextends\b/
end

def indexed_prop_inductive?(text)
  text =~ /:\s*.*(?:->|→)\s*Prop\s+where/m
end

def canonical_id_enum?(fq)
  fq =~ /(^|\.)Canonical[A-Za-z0-9_]*Id$/
end

def has_prop_field?(text)
  field_lines(text).any? { |line| line =~ /:\s*Prop\b/ || line =~ /->\s*Prop\b/ }
end

def has_unconstrained_type_field?(text)
  fields = field_lines(text)
  fields.any? { |line| line =~ /:\s*Type(?:\s|$|\*)/ } &&
    !fields.any? { |line| line =~ /\[(inst|.*Group|.*Module|.*Ring|.*Space|.*Algebra|.*Topological|.*Metric|.*Fintype|.*Decidable)/ }
end

def has_gap_boundary?(text)
  text =~ /\b(SourceClaim|MathSupportAssumption|PhysicsAssumption|SupportId|AssumptionId)\b/
end

records = []
Dir.glob("PhysicsLogic/**/*.lean").sort.each do |file|
  lines, active = active_code_lines(file)
  i = 0
  while i < lines.length
    line = active[i]
    if line && line =~ /^\s*(structure|class|inductive)\s+([A-Za-z0-9_'.]+)\b/
      kind = Regexp.last_match(1)
      local = Regexp.last_match(2)
      block, next_i = decl_block(lines, active, i)
      text = block.join("\n")
      fq = full_name(active, i, local)

      faithful = "needs-review"
      reader_useful = "needs-review"
      non_vacuous = "needs-review"
      coherent = "needs-review"
      honest_gaps = "yes"
      verdict = "fix"
      reasons = []

      if kind == "inductive"
        constructors = constructor_count(text)
        if constructors == 1 && (indexed_prop_inductive?(text) || canonical_id_enum?(fq))
          non_vacuous = "yes"
          reader_useful = "yes" if canonical_id_enum?(fq)
          reasons << "single-constructor indexed predicate or canonical finite-id enum"
        elsif constructors == 1
          non_vacuous = "no"
          verdict = "fix"
          reasons << "single-constructor inductive requires vacuity/label-enum review"
        elsif constructors > 1
          non_vacuous = "yes"
        end
      else
        fields = field_lines(text)
        if typed_identifier_wrapper?(fq, text)
          non_vacuous = "yes"
          reader_useful = "yes"
          reasons << "typed identifier wrapper; separates metadata namespaces"
        elsif class_extends_contract?(kind, text)
          non_vacuous = "yes"
          reasons << "typeclass extends existing mathematical structure"
        elsif fields.empty?
          non_vacuous = "no"
          reasons << "no visible fields"
        elsif fields.length == 1 && fields.first =~ /:\s*(String|Unit)\b/
          non_vacuous = "no"
          reasons << "single label/unit field"
        elsif has_unconstrained_type_field?(text)
          non_vacuous = "needs-review"
          reasons << "contains Type carrier needing laws or intended-instance documentation"
        else
          non_vacuous = "needs-review"
        end

        if has_prop_field?(text)
          coherent = "needs-review"
          reasons << "Prop/law fields require coherence review"
          honest_gaps = has_gap_boundary?(text) ? "yes" : "needs-review"
        else
          coherent = "yes"
        end
      end

      if reasons.empty?
        reasons << "first-pass soundness audit requires human review before keep/delete"
      end

      records << Record.new(
        file: file,
        line: i + 1,
        name: fq,
        kind: kind,
        faithful: faithful,
        non_vacuous: non_vacuous,
        coherent: coherent,
        honest_gaps: honest_gaps,
        reader_useful: reader_useful,
        verdict: verdict,
        reason: reasons.join("; ")
      )
      i = [next_i, i + 1].max
    else
      i += 1
    end
  end
end

if mode == "--summary"
  puts "definition soundness audit"
  puts "total structure/class/inductive declarations: #{records.length}"
  puts
  puts "by kind:"
  records.group_by(&:kind).sort.each do |kind, items|
    puts "  #{kind}: #{items.length}"
  end
  puts
  puts "by verdict:"
  records.group_by(&:verdict).sort.each do |verdict, items|
    puts "  #{verdict}: #{items.length}"
  end
  puts
  puts "non-vacuity signals:"
  records.group_by(&:non_vacuous).sort.each do |value, items|
    puts "  #{value}: #{items.length}"
  end
else
  csv = CSV.generate do |out|
    out << %w[file line name kind faithful non_vacuous coherent honest_gaps reader_useful verdict reason]
    records.each do |r|
      out << [
        r.file, r.line, r.name, r.kind, r.faithful, r.non_vacuous,
        r.coherent, r.honest_gaps, r.reader_useful, r.verdict, r.reason
      ]
    end
  end
  print csv
end
RUBY
