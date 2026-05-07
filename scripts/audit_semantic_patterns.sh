#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

MODE="${1:-audit}"

ruby - "$MODE" <<'RUBY'
require "csv"

failures = []
mode = ARGV.fetch(0, "audit")

def balanced_slice(text, start_index, open_char, close_char)
  depth = 0
  in_string = false
  escaped = false
  text.chars.each_with_index do |char, offset|
    next if offset < start_index

    if in_string
      escaped = !escaped && char == "\\"
      if char == '"' && !escaped
        in_string = false
      elsif char != "\\"
        escaped = false
      end
      next
    end

    if char == '"'
      in_string = true
      next
    end

    depth += 1 if char == open_char
    if char == close_char
      depth -= 1
      return text[start_index..offset] if depth.zero?
    end
  end
  nil
end

def field_value(record_text, field)
  idx = record_text.index("#{field} :=")
  return nil unless idx

  value_start = idx + "#{field} :=".length
  value_start += 1 while value_start < record_text.length && record_text[value_start] =~ /\s/
  if record_text[value_start] == "["
    balanced_slice(record_text, value_start, "[", "]")
  else
    record_text[value_start..]&.match(/\A([A-Za-z_][A-Za-z0-9_'.]*)/)&.[](1)
  end
end

def list_definition(content, name)
  match = content.match(/^\s*def\s+#{Regexp.escape(name)}\s*:\s*List\b.*?:=/m)
  return nil unless match

  start = content.index("[", match.end(0))
  start ? balanced_slice(content, start, "[", "]") : nil
end

def list_value(content, record_text, field)
  value = field_value(record_text, field)
  return nil unless value
  return value if value.start_with?("[")
  list_definition(content, value)
end

def lean_names(text)
  return [] unless text
  text.scan(/`([A-Za-z_][A-Za-z0-9_'.]*(?:\.[A-Za-z_][A-Za-z0-9_'.]*)*)/).flatten
end

def record_blocks(list_text)
  return [] unless list_text
  blocks = []
  index = 0
  while (start = list_text.index("{", index))
    block = balanced_slice(list_text, start, "{", "}")
    break unless block
    blocks << block
    index = start + block.length
  end
  blocks
end

def split_top_level_csv(text)
  return [] unless text
  body = text.strip
  body = body[1...-1] if body.start_with?("[") && body.end_with?("]")
  items = []
  start = 0
  depth = 0
  in_string = false
  escaped = false
  body.chars.each_with_index do |char, index|
    if in_string
      escaped = !escaped && char == "\\"
      if char == '"' && !escaped
        in_string = false
      elsif char != "\\"
        escaped = false
      end
      next
    end

    if char == '"'
      in_string = true
      next
    end

    depth += 1 if "([{".include?(char)
    depth -= 1 if ")]}".include?(char)
    if char == "," && depth.zero?
      items << body[start...index].strip
      start = index + 1
    end
  end
  items << body[start..].to_s.strip
  items.reject(&:empty?)
end

def support_expr_ok?(expr, support_defs, assumption_ids)
  cleaned = expr.gsub(/\s+/, " ").strip
  cleaned = cleaned[1...-1].strip if cleaned.start_with?("(") && cleaned.end_with?(")")
  if cleaned =~ /\A([A-Za-z_][A-Za-z0-9_']*)\.id\z/
    return support_defs.key?(Regexp.last_match(1))
  end
  if cleaned =~ /\AmkSupportId\s+AssumptionId\.([A-Za-z_][A-Za-z0-9_']*)\z/
    return assumption_ids.key?(Regexp.last_match(1))
  end
  cleaned.match?(/\AmkSupportId\s+"[^"]+"\z/)
end

def closed_assumption_ids(record)
  closes = field_value(record, "closes")
  return [] unless closes
  closes.scan(/\.assumption\s+AssumptionId\.([A-Za-z_][A-Za-z0-9_']*)/m).flatten
end

def paper_module_sources(path)
  split_dir = path.sub(/\.lean\z/, "")
  extra_sources = Dir.exist?(split_dir) ? Dir.glob("#{split_dir}/*.lean").sort : []
  [path, *extra_sources]
end

def paper_module_content(path)
  paper_module_sources(path).map { |source| File.read(source) }.join("\n\n")
end

def reader_record_body(content)
  start = content.index("def readerReconstruction : ReaderReconstructionTest")
  return nil unless start
  brace = content.index("{", start)
  brace ? balanced_slice(content, brace, "{", "}") : nil
end

def nonpassing_reader_record?(body)
  body.include?("ReaderReconstructionStatus.partiallyReconstructible") ||
    body.include?("ReaderReconstructionStatus.fails")
end

def passing_reader_record?(body)
  body.include?("ReaderReconstructionStatus.passes")
end

def name_resolves?(name, decl_names, source_field_names)
  return true if decl_names[name]
  parts = name.split(".")
  parts.length >= 2 && source_field_names.key?(parts.last(2).join("."))
end

def local_decl_name(name)
  name.split(".").last
end

def theorem_block(content, name)
  local = Regexp.escape(local_decl_name(name))
  match = content.match(/^\s*theorem\s+#{local}\b/m)
  return nil unless match

  next_decl = content.match(
    /^\s*(?:\/--|theorem|lemma|def|noncomputable\s+def|structure|class|inductive|abbrev|namespace|end)\b/m,
    match.end(0)
  )
  content[match.begin(0)...(next_decl&.begin(0) || content.length)]
end

def theorem_docstring_present?(content, name)
  local = Regexp.escape(local_decl_name(name))
  match = content.match(/^\s*theorem\s+#{local}\b/m)
  return false unless match

  prefix = content[0...match.begin(0)]
  !!prefix.match(/\/--.*?-\/\s*\z/m)
end

def named_haves(block)
  return [] unless block
  block.scan(/^\s*have\s+([A-Za-z][A-Za-z0-9_']*)\b/m).flatten
end

def theorem_header(block)
  block.to_s.split(":= by", 2).first
end

def theorem_parameter_prefix(block)
  header = theorem_header(block)
  depth = 0
  header.chars.each_with_index do |char, index|
    depth += 1 if "([{".include?(char)
    depth -= 1 if ")]}".include?(char)
    return header[0...index] if char == ":" && depth.zero?
  end
  header
end

def theorem_proof_body(block)
  block.to_s.split(":= by", 2)[1].to_s
end

def visible_theorem_params(block)
  theorem_parameter_prefix(block).scan(/\(\s*([A-Za-z][A-Za-z0-9_']*)\s*:/).flatten
end

def hidden_theorem_params(block)
  theorem_parameter_prefix(block).scan(/\(\s*(_[A-Za-z0-9_']+)\s*:/).flatten
end

def unused_visible_params(block)
  proof = theorem_proof_body(block)
  visible_theorem_params(block).reject do |param|
    proof.match?(/\b#{Regexp.escape(param)}\b/)
  end
end

def ok(message)
  puts "[ok] #{message}"
end

def fail!(failures, message, details)
  failures << message
  puts details
  puts "[fail] #{message}"
end

reader_fields = {
  "argumentChain" => "argument chain",
  "argumentLedger" => "typed argument ledger",
  "theoremInventory" => "theorem inventory",
  "requiredLedgers" => "required ledger",
}

if mode == "--self-test"
  self_test_failures = []
  assert = lambda do |condition, message|
    self_test_failures << message unless condition
  end

  empty_ledger_body =
    "{ argumentChain := [`Good.step], argumentLedger := [], " \
    "theoremInventory := [`Good.theorem], requiredLedgers := [`Good.ledger] }"
  missing_fields = reader_fields.select do |field, _label|
    !(empty_ledger_body.include?("#{field} :=") &&
      empty_ledger_body !~ /#{field}\s*:=\s*\[\s*\]/m)
  end
  assert.call(missing_fields.key?("argumentLedger"),
    "empty argumentLedger fixture should be rejected")

  missing_gap_capture_body =
    "{ status := ReaderReconstructionStatus.fails, blockingGapCaptures := [] }"
  assert.call(
    nonpassing_reader_record?(missing_gap_capture_body) &&
      field_value(missing_gap_capture_body, "blockingGapCaptures") == "[]",
    "non-passing empty blockingGapCaptures fixture should be rejected")

  passing_without_derivation_body =
    "{ status := ReaderReconstructionStatus.passes, " \
    "mainConclusionTheorem := none, derivationTheorems := [] }"
  assert.call(
    passing_reader_record?(passing_without_derivation_body) &&
      !passing_without_derivation_body.match?(/mainConclusionTheorem\s*:=\s*some\s+`/) &&
      lean_names(field_value(passing_without_derivation_body, "derivationTheorems")).empty?,
    "passing reader record without derivation theorem fixture should be rejected")

  derivation_body =
    "/-- Paper theorem. -/\n" \
    "theorem paperMain (setup : Setup) (bridge : Bridge) : Claim := by\n" \
    "  have firstStep := libraryStep setup\n" \
    "  have secondStep := bridgeStep bridge\n" \
    "  exact finalStep firstStep secondStep\n"
  assert.call(theorem_docstring_present?(derivation_body, "paperMain"),
    "derivation theorem docstring fixture should be accepted")
  assert.call(named_haves(theorem_block(derivation_body, "paperMain")).length == 2,
    "derivation theorem named-have fixture should be counted")
  assert.call(unused_visible_params(theorem_block(derivation_body, "paperMain")).empty?,
    "derivation theorem visible-parameter fixture should be used")
  unused_param_body =
    "/-- Paper theorem. -/\n" \
    "theorem paperMain (setup : Setup) (bridge : Bridge) : Claim := by\n" \
    "  have firstStep := libraryStep setup\n" \
    "  exact finalStep firstStep\n"
  assert.call(
    unused_visible_params(theorem_block(unused_param_body, "paperMain")).include?("bridge"),
    "unused derivation theorem parameter fixture should be detected")

  assert.call(!name_resolves?("Missing.Theorem", { "Good.Theorem" => true }, {}),
    "bad theorem anchor fixture should be unresolved")
  assert.call(!support_expr_ok?("missingSupport.id", {}, {}),
    "bad support id fixture should be unresolved")
  assert.call(support_expr_ok?("importedSupport.id", { "importedSupport" => true }, {}),
    "imported support id fixture should resolve")
  assert.call(
    support_expr_ok?("mkSupportId AssumptionId.wittenT3SpectrumDiscrete", {},
      { "wittenT3SpectrumDiscrete" => true }),
    "valid assumption support fixture should resolve")
  assert.call(
    closed_assumption_ids(
      "{ closes := [ .assumption AssumptionId.wittenT3SpectrumDiscrete ] }"
    ) == ["wittenT3SpectrumDiscrete"],
    "raw assumption closure fixture should be detected")

  prop_field_line = "  statement : Prop"
  assert.call(prop_field_line =~ /^\s{2,}([A-Za-z_][A-Za-z0-9_']*)\s*:\s*(.*)$/ &&
    Regexp.last_match(2).strip == "Prop",
    "bare Prop field fixture should match")
  function_prop_line = "  predicate : State -> Prop"
  assert.call(function_prop_line =~ /^\s{2,}([A-Za-z_][A-Za-z0-9_']*)\s*:\s*(.*)$/ &&
    Regexp.last_match(2).strip.match?(/(?:→|->)\s*Prop\b/),
    "function-to-Prop field fixture should match")
  assert.call("p_iff_q".start_with?("p_iff") || "p ↔ q".match?(/\bp\b\s*(?:↔|<->)/),
    "bare Prop plus iff fixture should match")

  decorative_block = "theorem bad (_hypotheses : Unit) : True := by trivial"
  assert.call(decorative_block.scan(
    /\(\s*(_[A-Za-z0-9_]*(?:hypotheses|assumptions|premises|predicate|condition|statement)[A-Za-z0-9_]*)\s*:[^)]*\)/i
  ).any?, "decorative underscore theorem-parameter fixture should match")

  if self_test_failures.empty?
    ok "semantic pattern negative self-tests"
    exit 0
  else
    fail!(failures, "semantic pattern negative self-tests", self_test_failures.join("\n"))
    exit 1
  end
elsif mode != "audit"
  abort "usage: scripts/audit_semantic_patterns.sh [--self-test]"
end

paper_inventory_failures = []
Dir.glob("PhysicsLogic/Papers/*.lean").sort.each do |path|
  content = paper_module_content(path)
  start = content.index("def readerReconstruction : ReaderReconstructionTest")
  if start.nil?
    paper_inventory_failures << "#{path}: missing readerReconstruction record"
    next
  end
  body = content[start..].split(/\n\n/, 2).first
  reader_fields.each do |field, label|
    next if body.include?("#{field} :=") && body !~ /#{field}\s*:=\s*\[\s*\]/m
    paper_inventory_failures << "#{path}: readerReconstruction missing #{label}"
  end
  if nonpassing_reader_record?(body)
    captures = field_value(body, "blockingGapCaptures")
    if captures.nil? || captures =~ /\A\[\s*\]\z/m
      paper_inventory_failures << "#{path}: non-passing readerReconstruction missing typed blocking gap captures"
    end
  end
  unless body.match?(/mainConclusionTheorem\s*:=\s*some\s+`[A-Za-z0-9_.]+/)
    paper_inventory_failures << "#{path}: readerReconstruction missing main conclusion theorem"
  end
  if lean_names(list_value(content, body, "derivationTheorems")).empty?
    paper_inventory_failures << "#{path}: readerReconstruction missing derivation theorem inventory"
  end
end

if paper_inventory_failures.empty?
  ok "paper reader records expose typed reconstruction inventories"
else
  fail!(failures, "paper reader reconstruction inventories", paper_inventory_failures.join("\n"))
end

allowed_bare_prop_fields = {
  "PhysicsLogic/Assumptions.lean|SourceClaim|statement" => true,
  "PhysicsLogic/Philosophy/Claim.lean|DetailedClaim|statement" => true,
  "PhysicsLogic/Philosophy/Paradigm.lean|ParadigmPremise|statement" => true,
}

prop_field_failures = []
redundant_iff_failures = []

flush_structure = lambda do |current|
  next unless current
  current[:bare_fields].each do |field, line_no, type_text|
    key = "#{current[:path]}|#{current[:name]}|#{field}"
    next if allowed_bare_prop_fields[key]
    prop_field_failures << "#{current[:path]}:#{line_no}: #{current[:name]}.#{field} has bare #{type_text}"
  end
  current[:bare_fields].each do |field, line_no, _type_text|
    redundant = current[:iff_lines].find do |iff_field, iff_line, iff_text|
      iff_field.start_with?("#{field}_iff") ||
        iff_field.end_with?("_iff_#{field}") ||
        iff_text.match?(/\b#{Regexp.escape(field)}\b\s*(?:↔|<->)/) ||
        iff_text.match?(/(?:↔|<->)\s*\b#{Regexp.escape(field)}\b/)
    end
    next unless redundant
    _iff_field, iff_line, iff_text = redundant
    redundant_iff_failures << "#{current[:path]}:#{line_no}: #{current[:name]}.#{field} is paired with iff field at line #{iff_line}: #{iff_text.strip}"
  end
end

lean_files = Dir.glob("PhysicsLogic/**/*.lean").sort + ["PhysicsLogicTest.lean"]
lean_files.each do |path|
  current = nil
  File.readlines(path, chomp: true).each_with_index do |line, idx|
    if line =~ /^\s*(?:structure|class)\s+([A-Za-z_][A-Za-z0-9_'.]*)/
      flush_structure.call(current)
      current = { path: path, name: Regexp.last_match(1), bare_fields: [], iff_lines: [] }
      next
    end

    if current && line =~ /^\S/ && line.strip != "" &&
        !line.strip.start_with?("/--", "--", "/-", "where", "deriving")
      flush_structure.call(current)
      current = nil
    end

    next unless current
    next unless line =~ /^\s{2,}([A-Za-z_][A-Za-z0-9_']*)\s*:\s*(.*)$/

    field = Regexp.last_match(1)
    type_text = Regexp.last_match(2).sub(/--.*$/, "").strip
    if type_text == "Prop"
      current[:bare_fields] << [field, idx + 1, ": Prop"]
    elsif type_text.match?(/(?:→|->)\s*Prop\b/)
      prop_field_failures << "#{path}:#{idx + 1}: #{current[:name]}.#{field} has function-to-Prop field: #{type_text}"
    end
    current[:iff_lines] << [field, idx + 1, type_text] if field.include?("iff") || type_text.include?("↔") || type_text.include?("<->")
  end
  flush_structure.call(current)
end

if prop_field_failures.empty?
  ok "no unconstrained Prop or function-to-Prop structure fields"
else
  fail!(failures, "unconstrained Prop structure fields", prop_field_failures.join("\n"))
end

if redundant_iff_failures.empty?
  ok "no redundant bare-Prop plus iff structure-field pairs"
else
  fail!(failures, "redundant bare-Prop iff pairs", redundant_iff_failures.join("\n"))
end

decorative_parameter_failures = []
lean_files.each do |path|
  lines = File.readlines(path, chomp: true)
  lines.each_with_index do |line, idx|
    next unless line =~ /^\s*(?:theorem|lemma)\s+/
    block = lines[idx, 24].join("\n")
    block.scan(/\(\s*(_[A-Za-z0-9_]*(?:hypotheses|assumptions|premises|predicate|condition|statement)[A-Za-z0-9_]*)\s*:[^)]*\)/i) do |match|
      decorative_parameter_failures << "#{path}:#{idx + 1}: hidden theorem parameter #{match.first}"
    end
    block.scan(/\(\s*(_[A-Za-z0-9_]*)\s*:\s*[^)]*(?:Hypotheses|Assumptions)\b[^)]*\)/) do |match|
      decorative_parameter_failures << "#{path}:#{idx + 1}: hidden theorem parameter with hypothesis package #{match.first}"
    end
  end
end

if decorative_parameter_failures.empty?
  ok "no hidden decorative theorem hypothesis parameters"
else
  fail!(failures, "hidden decorative theorem hypothesis parameters", decorative_parameter_failures.uniq.join("\n"))
end

decl_names = {}
CSV.foreach("docs/audits/declaration_classification.csv", headers: true) do |row|
  decl_names[row.fetch("name")] = true
end

assumption_ids = {}
File.read("PhysicsLogic/Assumptions.lean")
  .scan(/^\s*def\s+([A-Za-z_][A-Za-z0-9_']*)\s*:\s*String\s*:?=/) do |match|
    assumption_ids[match.first] = true
  end

support_defs = {}
lean_files.each do |path|
  File.read(path)
    .scan(/^\s*def\s+([A-Za-z_][A-Za-z0-9_']*)\s*:\s*SupportHeader\b/m) do |match|
      support_defs[match.first] = true
    end
end

source_field_names = {}
lean_files.each do |path|
  current = nil
  File.readlines(path, chomp: true).each do |line|
    if line =~ /^\s*(?:structure|class)\s+([A-Za-z_][A-Za-z0-9_'.]*)/
      current = Regexp.last_match(1)
      next
    end

    if current && line =~ /^\S/ && line.strip != "" &&
        !line.strip.start_with?("/--", "--", "/-", "where", "deriving")
      current = nil
    end

    next unless current
    next unless line =~ /^\s{2,}([A-Za-z_][A-Za-z0-9_']*)\s*:/
    source_field_names["#{current}.#{Regexp.last_match(1)}"] = true
  end
end

anchor_failures = []
Dir.glob("PhysicsLogic/Papers/*.lean").sort.each do |path|
  paper_module_content(path).scan(/(?:libraryTheorem|theoremName|closedBy\s*:=\s*some|statementAnchor\s*:=\s*⟨)\s*`([A-Za-z0-9_.]+)/m) do |match|
    name = match.first
    unless name_resolves?(name, decl_names, source_field_names)
      anchor_failures << "#{path}: unresolved theorem anchor `#{name}"
    end
  end
end

if anchor_failures.empty?
  ok "paper theorem anchors resolve"
else
  fail!(failures, "paper theorem anchors resolve", anchor_failures.join("\n"))
end

ledger_resolution_failures = []
Dir.glob("PhysicsLogic/Papers/*.lean").sort.each do |path|
  content = paper_module_content(path)
  body = reader_record_body(content)
  next unless body

  argument_chain = lean_names(list_value(content, body, "argumentChain"))
  theorem_inventory = lean_names(list_value(content, body, "theoremInventory"))
  main_conclusion =
    body.scan(/mainConclusionTheorem\s*:=\s*some\s+`([A-Za-z0-9_.]+)/m).flatten
  derivation_theorems = lean_names(list_value(content, body, "derivationTheorems"))
  blocking_gaps = lean_names(list_value(content, body, "blockingGaps"))
  blocking_gap_capture_text = list_value(content, body, "blockingGapCaptures")
  blocking_gap_capture_theorems = lean_names(blocking_gap_capture_text)
  required_ledgers = lean_names(list_value(content, body, "requiredLedgers"))
  ledger_text = list_value(content, body, "argumentLedger")
  ledger_steps = record_blocks(ledger_text)

  {
    "argumentChain" => argument_chain,
    "mainConclusionTheorem" => main_conclusion,
    "derivationTheorems" => derivation_theorems,
    "theoremInventory" => theorem_inventory,
    "requiredLedgers" => required_ledgers,
  }.each do |field, names|
    names.each do |name|
      next if name_resolves?(name, decl_names, source_field_names)
      ledger_resolution_failures << "#{path}: #{field} entry `#{name} is not present in declaration audit"
    end
  end

  blocking_gap_capture_theorems.each do |name|
    next if name_resolves?(name, decl_names, source_field_names)
    ledger_resolution_failures << "#{path}: unresolved blocking gap theorem boundary `#{name}"
  end
  blocking_gap_capture_text.to_s.scan(/\.assumption\s+AssumptionId\.([A-Za-z_][A-Za-z0-9_']*)/m) do |match|
    name = match.first
    next if assumption_ids[name]
    ledger_resolution_failures << "#{path}: unresolved blocking gap assumption AssumptionId.#{name}"
  end
  blocking_gap_capture_text.to_s.scan(/\.sourceClaim\s+([A-Za-z_][A-Za-z0-9_'.]*(?:\.id)?|\(mkSupportId\s+AssumptionId\.[A-Za-z_][A-Za-z0-9_']*\))/m) do |match|
    support_expr = match.first
    next if support_expr_ok?(support_expr, support_defs, assumption_ids)
    ledger_resolution_failures << "#{path}: unresolved blocking gap source support #{support_expr}"
  end

  declared_reader_names =
    argument_chain + theorem_inventory + main_conclusion +
      derivation_theorems + blocking_gaps + blocking_gap_capture_theorems
  previous_names = []
  derivation_shape_names = (main_conclusion + derivation_theorems).uniq
  declared_local_names =
    (argument_chain + theorem_inventory + blocking_gaps + derivation_shape_names)
      .map { |name| local_decl_name(name) }
  derivation_shape_names.each do |name|
    block = theorem_block(content, name)
    if block.nil?
      ledger_resolution_failures << "#{path}: derivation theorem `#{name} has no theorem declaration in this file"
      next
    end
    unless theorem_docstring_present?(content, name)
      ledger_resolution_failures << "#{path}: derivation theorem `#{name} is missing a docstring"
    end
    unless block.include?(":= by")
      ledger_resolution_failures << "#{path}: derivation theorem `#{name} is not a tactic-block proof"
    end
    visible_params = visible_theorem_params(block)
    hidden_params = hidden_theorem_params(block)
    if visible_params.length == 1 &&
        block.split(":= by", 2).first.match?(/\b(?:Hypotheses|Assumptions|Setup|Boundary|Bridge)\b/)
      ledger_resolution_failures << "#{path}: derivation theorem `#{name} exposes only one bundled paper parameter"
    end
    unless hidden_params.empty?
      ledger_resolution_failures << "#{path}: derivation theorem `#{name} hides parameters #{hidden_params.join(", ")}"
    end
    unused_params = unused_visible_params(block)
    unless unused_params.empty?
      ledger_resolution_failures << "#{path}: derivation theorem `#{name} does not use visible parameters #{unused_params.join(", ")}"
    end
    haves = named_haves(block)
    if haves.length < 2
      ledger_resolution_failures << "#{path}: derivation theorem `#{name} has fewer than two named proof steps"
    end
    unless declared_local_names.any? { |decl| block.include?(decl) }
      ledger_resolution_failures << "#{path}: derivation theorem `#{name} does not reference reader theorem or ledger names"
    end
    if ledger_steps.length >= 4 && haves.empty?
      ledger_resolution_failures << "#{path}: derivation theorem `#{name} has no named proof steps for a multi-step ledger"
    end
  end

  ledger_steps.each do |record|
    step = record.match(/step\s*:=\s*`([A-Za-z0-9_.]+)/)&.[](1)
    if step.nil?
      ledger_resolution_failures << "#{path}: argumentLedger entry without step"
      next
    end
    unless name_resolves?(step, decl_names, source_field_names)
      ledger_resolution_failures << "#{path}: ledger step `#{step} is not present in declaration audit"
    end
    unless declared_reader_names.include?(step)
      ledger_resolution_failures << "#{path}: ledger step `#{step} is not listed in argumentChain or theoremInventory"
    end

    produces = lean_names(field_value(record, "produces"))
    produces.each do |name|
      unless name_resolves?(name, decl_names, source_field_names)
        ledger_resolution_failures << "#{path}: ledger produced claim `#{name} is not present in declaration audit"
      end
      unless declared_reader_names.include?(name)
        ledger_resolution_failures << "#{path}: ledger produced claim `#{name} is not listed in reader inventories"
      end
    end

    dependencies = lean_names(field_value(record, "dependsOn"))
    dependencies.each do |name|
      unless name_resolves?(name, decl_names, source_field_names)
        ledger_resolution_failures << "#{path}: ledger dependency `#{name} is not present in declaration audit"
      end
      next if previous_names.include?(name) ||
        argument_chain.include?(name) ||
        theorem_inventory.include?(name) ||
        blocking_gaps.include?(name)
      ledger_resolution_failures << "#{path}: ledger dependency `#{name} is not produced earlier or listed in reader inventories/gaps"
    end

    split_top_level_csv(field_value(record, "supports")).each do |support_expr|
      next if support_expr_ok?(support_expr, support_defs, assumption_ids)
      ledger_resolution_failures << "#{path}: unresolved argumentLedger support #{support_expr}"
    end

    record.scan(/\.theoremBoundary\s+`([A-Za-z0-9_.]+)/m) do |match|
      name = match.first
      next if name_resolves?(name, decl_names, source_field_names)
      ledger_resolution_failures << "#{path}: unresolved closed theorem boundary `#{name}"
    end
    closed_assumption_ids(record).each do |name|
      if assumption_ids[name]
        ledger_resolution_failures << "#{path}: argumentLedger closes raw assumption AssumptionId.#{name}; keep unresolved assumptions in supports/blockingGaps until a theorem boundary discharges them"
      else
        ledger_resolution_failures << "#{path}: unresolved closed assumption AssumptionId.#{name}"
      end
    end
    record.scan(/\.sourceClaim\s+([A-Za-z_][A-Za-z0-9_'.]*(?:\.id)?|\(mkSupportId\s+AssumptionId\.[A-Za-z_][A-Za-z0-9_']*\))/m) do |match|
      support_expr = match.first
      next if support_expr_ok?(support_expr, support_defs, assumption_ids)
      ledger_resolution_failures << "#{path}: unresolved closed source support #{support_expr}"
    end

    previous_names += [step] + produces
  end
end

if ledger_resolution_failures.empty?
  ok "paper argument ledgers resolve dependencies, supports, and closed gaps"
else
  fail!(failures, "paper argument ledger resolution", ledger_resolution_failures.join("\n"))
end

exit(failures.empty? ? 0 : 1)
RUBY
