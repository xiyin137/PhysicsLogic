#!/usr/bin/env bash
set -euo pipefail

ruby <<'RUBY'
root_files = Dir.glob("PhysicsLogic/Papers/*.lean").sort
scaffold_re =
  /(ReaderReconstruction|FaithfulnessLedger|SupportHeader|SourceBoundary|
    contentBoundaries|theoremInventory|argumentLedger|ClaimHeader|
    BridgeHeader|blockingGapCaptures|requiredLedgers|Matches)/x
decl_re = /^\s*(structure|class|inductive|def|abbrev|theorem|lemma)\s+/

warnings = []

root_files.each do |path|
  lines = File.readlines(path, chomp: true)
  line_count = lines.length
  scaffold_lines = lines.count { |line| line.match?(scaffold_re) }
  decl_count = lines.count { |line| line.match?(decl_re) }
  scaffold_ratio = line_count.zero? ? 0.0 : scaffold_lines.to_f / line_count

  next unless line_count > 900 && scaffold_lines > 80 && scaffold_ratio > 0.12

  warnings << format(
    "%<path>s: %<lines>d lines, %<scaffold>d scaffold-marker lines, " \
      "%<decls>d declarations; consider a paper subdirectory split or an " \
      "explicit readability exemption",
    path: path,
    lines: line_count,
    scaffold: scaffold_lines,
    decls: decl_count
  )
end

if warnings.empty?
  puts "[ok] paper root readability soft check"
else
  puts "[warn] paper root readability soft check"
  warnings.each { |warning| puts warning }
end
RUBY
