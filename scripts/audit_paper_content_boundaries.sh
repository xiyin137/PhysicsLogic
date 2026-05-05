#!/usr/bin/env bash
set -euo pipefail

ruby <<'RUBY'
files = Dir.glob("PhysicsLogic/Papers/*.lean").sort
failures = []

def names_from(block)
  block.scan(/`([^\s,\]\}]+)/).flatten
end

def nonempty_field?(entry, field)
  entry.match?(/#{field}\s*:=\s*\[\s*[^\]\s]/m)
end

files.each do |path|
  text = File.read(path)
  next unless text.include?("def readerReconstruction : ReaderReconstructionTest :=")

  record = text.split("def readerReconstruction : ReaderReconstructionTest :=", 2).fetch(1)
  unless record.include?("contentBoundaries :=")
    failures << "#{path}: missing contentBoundaries field"
    next
  end

  if record.match?(/contentBoundaries\s*:=\s*\[\s*\]/)
    failures << "#{path}: empty contentBoundaries field"
  end

  content = record[/contentBoundaries\s*:=\s*\[(.*?)\]\s*\n\s*theoremInventory\s*:=/m, 1]
  if content.nil?
    failures << "#{path}: could not isolate contentBoundaries block"
    next
  end

  entries = content.scan(/^\s*\{\s*item\s*:=.*?(?=^\s*\{\s*item\s*:=|\z)/m)
  if entries.empty?
    failures << "#{path}: contentBoundaries block has no parseable entries"
    next
  end

  kinds = entries.map { |entry| entry[/kind\s*:=\s*\.([A-Za-z]+)/, 1] }.compact
  if kinds.length != entries.length
    failures << "#{path}: content-boundary entry without kind"
  end

  unless kinds.include?("derivedInLean")
    failures << "#{path}: no derivedInLean content classification"
  end

  unless kinds.any? { |kind| %w[suppliedParameter sourceBoundary physicsAssumption externalMathematics argumentShape].include?(kind) }
    failures << "#{path}: no non-derived content-boundary classification"
  end

  unless kinds.include?("argumentShape")
    failures << "#{path}: no argumentShape content classification"
  end

  entries.each do |entry|
    kind = entry[/kind\s*:=\s*\.([A-Za-z]+)/, 1]
    next unless %w[suppliedParameter physicsAssumption externalMathematics].include?(kind)

    unless nonempty_field?(entry, "supports") || nonempty_field?(entry, "captures")
      item = entry[/item\s*:=\s*`([^\s]+)/m, 1] || "<unknown item>"
      failures << "#{path}: #{kind} boundary #{item} lacks supports/captures"
    end
  end

  status = record[/status\s*:=\s*ReaderReconstructionStatus\.([A-Za-z]+)/, 1]
  if status == "passes" && kinds.any? { |kind| %w[suppliedParameter physicsAssumption externalMathematics].include?(kind) }
    failures << "#{path}: passing reader record still contains supplied/assumed/external content"
  end

  derivation_block =
    record[/derivationTheorems\s*:=\s*\[(.*?)\]\s*\n\s*contentBoundaries\s*:=/m, 1]
  derivation_names = names_from(derivation_block || "")
  argument_shape_entries = entries.select { |entry| entry.include?("kind := .argumentShape") }
  derivation_names.each do |name|
    next if argument_shape_entries.any? { |entry| entry.include?(name) }

    failures << "#{path}: derivation theorem #{name} is not classified as argumentShape"
  end

  if path.end_with?("WittenConstraints.lean") && status == "passes"
    open_witten_items =
      [ "rankLabeledAt",
        "SUNSectorCountSourceBoundary",
        "SUNIndexObstructionStep",
        "T3RegulatorPreservationSourceBoundary",
        "T3AnalyticControlSourceBoundary",
        "ContinuumVacuumBridgeSourceBoundary" ]
    entries.each do |entry|
      kind = entry[/kind\s*:=\s*\.([A-Za-z]+)/, 1]
      next unless %w[suppliedParameter sourceBoundary physicsAssumption externalMathematics].include?(kind)
      next unless open_witten_items.any? { |item| entry.include?(item) }

      failures << "#{path}: Witten cannot pass while #{kind} boundary remains for #{open_witten_items.find { |item| entry.include?(item) }}"
    end
  end
end

if failures.empty?
  puts "[ok] paper content-boundary records expose derived content, argument shape, and honest open boundaries"
else
  puts failures
  abort "[fail] paper content-boundary audit"
end
RUBY
