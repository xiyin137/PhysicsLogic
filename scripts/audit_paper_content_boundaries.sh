#!/usr/bin/env bash
set -euo pipefail

ruby <<'RUBY'
files = Dir.glob("PhysicsLogic/Papers/*.lean").sort
failures = []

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

  unless record.include?("kind := .derivedInLean")
    failures << "#{path}: no derivedInLean content classification"
  end

  unless record.match?(/kind := \.(?:suppliedParameter|sourceBoundary|physicsAssumption|externalMathematics|argumentShape)/)
    failures << "#{path}: no non-derived content-boundary classification"
  end
end

if failures.empty?
  puts "[ok] paper content-boundary records are present and nonempty"
else
  puts failures
  abort "[fail] paper content-boundary audit"
end
RUBY
