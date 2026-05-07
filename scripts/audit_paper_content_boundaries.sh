#!/usr/bin/env bash
set -euo pipefail

ruby <<'RUBY'
require "csv"

files = Dir.glob("PhysicsLogic/Papers/*.lean").sort
failures = []
classification_by_name = {}

CSV.foreach("docs/audits/declaration_classification.csv", headers: true) do |row|
  classification_by_name[row.fetch("name")] = row.fetch("classification")
end

required_boundaries = {
  "PhysicsLogic/Papers/AMPS.lean" => [
    ["AMPS.AMPSSetup.page_theorem", "physicsAssumption"],
  ],
  "PhysicsLogic/Papers/Bell.lean" => [
    ["PhysicsLogic.QuantumInformation.BellCHSH.chsh_inequality", "derivedInLean"],
    ["PhysicsLogic.QuantumInformation.BellCHSH.bell_theorem", "derivedInLean"],
  ],
  "PhysicsLogic/Papers/WittenConstraints.lean" => [
    ["PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledAt", "suppliedParameter"],
    ["PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary", "sourceBoundary"],
    ["PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep", "suppliedParameter"],
    ["PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary", "sourceBoundary"],
    ["PhysicsLogic.Papers.WittenConstraints.witten1982SUNIndexObstructionDerivation", "argumentShape"],
  ],
}

def names_from(block)
  block.scan(/`([^\s,\]\}]+)/).flatten
end

def nonempty_field?(entry, field)
  entry.match?(/#{field}\s*:=\s*\[\s*[^\]\s]/m)
end

def paper_module_sources(path)
  split_dir = path.sub(/\.lean\z/, "")
  extra_sources = Dir.exist?(split_dir) ? Dir.glob("#{split_dir}/*.lean").sort : []
  [path, *extra_sources]
end

def paper_module_content(path)
  paper_module_sources(path).map { |source| File.read(source) }.join("\n\n")
end

files.each do |path|
  text = paper_module_content(path)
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
  entries_by_item = entries.to_h do |entry|
    [entry[/item\s*:=\s*`([^\s]+)/m, 1], entry]
  end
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
    item = entry[/item\s*:=\s*`([^\s]+)/m, 1] || "<unknown item>"
    if kind == "derivedInLean" && !classification_by_name.key?(item)
      failures << "#{path}: derivedInLean boundary #{item} is not a declaration in the classification audit; use a source/physics/supplied boundary for structure fields or projections"
    end
    if kind == "derivedInLean" &&
        %w[Wrapper Theatre ArithmeticOnDefinition PropStatementDef SorryStub GapDischarge LiteralPhysicsResult MetadataSupport PrimitiveType SingleConstructorType StructureCoherenceTheorem].include?(classification_by_name[item])
      failures << "#{path}: derivedInLean boundary #{item} has non-derived declaration classification #{classification_by_name[item]}"
    end
    next unless %w[suppliedParameter physicsAssumption externalMathematics].include?(kind)

    unless nonempty_field?(entry, "supports") || nonempty_field?(entry, "captures")
      failures << "#{path}: #{kind} boundary #{item} lacks supports/captures"
    end
  end

  Array(required_boundaries[path]).each do |item, expected_kind|
    entry = entries_by_item[item]
    if entry.nil?
      failures << "#{path}: missing required spot-check boundary #{item}"
      next
    end

    actual_kind = entry[/kind\s*:=\s*\.([A-Za-z]+)/, 1]
    next if actual_kind == expected_kind

    failures << "#{path}: required spot-check boundary #{item} is #{actual_kind}, expected #{expected_kind}"
  end

  if path.end_with?("WittenConstraints.lean")
    flat_boundary = entries_by_item["PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary"]
    if flat_boundary
      unless flat_boundary.include?("PhysicsLogic.QFT.GaugeTheory.CommutingTuple") &&
          flat_boundary.include?("PhysicsLogic.QFT.GaugeTheory.FlatModuli")
        failures << "#{path}: flat-torus quantization boundary does not depend on raw holonomy/moduli carriers"
      end
      unless flat_boundary.include?("t3FlatSectorQuantizationSupport.id") &&
          flat_boundary.include?(".sourceClaim t3FlatSectorQuantizationSupport.id")
        failures << "#{path}: flat-torus quantization boundary lacks quantization support/capture"
      end
    end

    sun_boundary =
      entries_by_item["PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary"]
    if sun_boundary
      unless sun_boundary.include?("PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary")
        failures << "#{path}: SUN sector-count boundary no longer depends on the flat-torus quantization boundary"
      end
      unless sun_boundary.include?("t3FlatSectorQuantizationSupport.id") &&
          sun_boundary.include?(".theoremBoundary\n                `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary")
        failures << "#{path}: SUN sector-count boundary lacks flat-torus support/capture"
      end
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
