#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

MODE="${1:-csv}"

ruby - "$MODE" <<'RUBY'
require "csv"

mode = ARGV[0] || "csv"

Record = Struct.new(
  :file, :line, :name, :kind, :layer, :proof_or_def_kind, :classification,
  :layer_violation, :action, :reason, keyword_init: true
)

DECL_RE = /^\s*(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*(structure|class|inductive|def|abbrev|theorem|lemma)\s+([A-Za-z0-9_'.]+)\b/
BOUNDARY_RE = /^\s*(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*(structure|class|inductive|def|abbrev|theorem|lemma|example)\s+/

RESULT_NAME_RE = /
  central|charge|radius|area|weight|dimension|beta|coefficient|horizon|
  entropy|index|temperature|mass|anomaly|critical|fixed|exponent|
  coupling|density|amplitude|trace|spectrum|energy|curvature|scale
/x

HIGH_RISK_LITERAL_RE = /
  phi4|oneloop|one_loop|beta|centralcharge|central_charge|minimalmodel|
  minimal_model|ising|schwarzschild|horizonarea|horizon_area|
  photonsphere|photon_sphere|isco|wittenindex|witten_index|
  anomaly|hawkingtemperature|hawking_temperature|admmass|adm_mass
/x

THEOREMISH_NAME_RE = /
  theorem|lemma|implies|obstruction|bound|monotone|positive|
  negative|nonzero|non_zero|no_|vanish|unbroken|
  invariant|equal|_eq|count|card|fixed|derive|forces|unique
/x

STRUCTURE_COHERENCE_NAME_RE = /
  matches|support|dependencies|carrier|projection|boundary|framework|
  _eq_|_to_|classical|model|labeling|witness
/x

SUBSTANTIVE_PROOF_RE = /
  \b(calc|have|suffices|linarith|nlinarith|ring_nf|ring|field_simp|
  induction|cases|fin_cases|by_cases|constructor|ext|rw|nth_rewrite|
  exact_mod_cast|norm_num\s+at|tendsto|Filter\.Tendsto|HasDerivAt|
  Differentiable|Continuous|Finset\.sum|Fintype\.card|Equiv|Bijective|
  inner_smul|star_|map_add|map_smul)\b
/x

ARITHMETIC_ON_DEFINITION_RE = /
  \b(unfold|simp\s*\[|rw\s*\[|ring_nf|ring|field_simp|norm_num|
  linarith|nlinarith|positivity)\b
/x

PHYSICS_DERIVATION_SIGNAL_RE = /
  \b(induction|cases|fin_cases|by_cases|constructor|ext|Filter\.Tendsto|
  HasDerivAt|Differentiable|Continuous|Finset\.sum|Fintype\.card|Equiv|
  Bijective|inner_smul|star_|map_add|map_smul|integral|measure|spectrum|
  cohomology|commutator|anticommutator|Jacobi|Noether|conservation)\b
/x

SUBSTANTIVE_THEOREM_OVERRIDES = %w[
  PhysicsLogic.QuantumInformation.BellCHSH.chsh_inequality
  PhysicsLogic.QuantumInformation.BellCHSH.quantum_chsh_equals
  PhysicsLogic.QuantumInformation.BellCHSH.quantum_chsh_greater
  PhysicsLogic.QuantumInformation.BellCHSH.bell_theorem
  PhysicsLogic.Examples.ComplexScalarAQFT.zeroMomentumSpectrumSet_closed
  PhysicsLogic.Examples.CouetteFlow.couette_satisfies_steady_planar_shear_navier_stokes
  PhysicsLogic.Examples.Free2DBosonCFT.masslessFreeBosonLogFluctuation_unbounded
  PhysicsLogic.Examples.MasslessPlaneWaveScalar.leftMovingWave_solves_massless_wave_equation
  PhysicsLogic.Examples.SUSYHarmonicOscillator.cutoffBlockSpectrum_nonzeroTrace_zeroEnergyState
  PhysicsLogic.Examples.SUSYQuantumMechanics.pairedSpectrumWittenIndex_nonzero_from_traceValue
  PhysicsLogic.GeneralRelativity.criticalDensity_satisfies_flat_friedmann1_noLambda
  PhysicsLogic.GeneralRelativity.inverseRadiusInvariant_blowsUpAtOrigin
  PhysicsLogic.Examples.PoiseuilleFlow.poiseuille_satisfies_steady_pipe_axial_navier_stokes
  PhysicsLogic.GeneralRelativity.schwarzschildLapseFactor_vanishes_at_twice_gravitationalLength
  PhysicsLogic.ParticlePhysics.StandardModel.minimal_gravitationalU1Anomaly_cancel
  PhysicsLogic.ParticlePhysics.StandardModel.minimal_u1CubedAnomaly_cancel
  PhysicsLogic.Papers.Zamolodchikov1986.irreversibility_theorem
  PhysicsLogic.QFT.CFT.TwoDimensional.free_boson_plus_majorana_total_c
  PhysicsLogic.QFT.CFT.TwoDimensional.ising_critical_exponents_from_kac_weights
  PhysicsLogic.QFT.Euclidean.Coleman2D.unbounded_fluctuations_no_long_range_order
  PhysicsLogic.QFT.GaugeTheory.VafaWitten.vafaWitten_no_vector_SSB_nonsinglet_chiral_limit
  PhysicsLogic.Quantum.pureToDensityOp_self_adjoint
  PhysicsLogic.Quantum.pureToDensityOp_positive
  PhysicsLogic.Quantum.expectation_im_zero
  PhysicsLogic.QuantumInformation.computationalProjectorKernel_zero_one_traceDistance
  PhysicsLogic.SpaceTime.innerProduct_eq_conformal_factor_mul
  PhysicsLogic.StringTheory.foldedClosedString_reggeTrajectory
  PhysicsLogic.StringTheory.heterotic_worldsheet_data_implies_critical_counts
  PhysicsLogic.StringTheory.twoD0SigmaZ_sigmaX_commutator_normSq
  PhysicsLogic.StringTheory.twoD0NoncommutingConfiguration_bfssPotential_eq_sixteen
  PhysicsLogic.StringTheory.superPlumbingCylinderLength_pos
].freeze

SIMPLE_THEATRE_RE = /\b(rfl|decide|norm_num|native_decide)\b/
GAP_RE = /\b(MathSupportAssumption|PhysicsAssumption|SourceClaim|AssumptionId|replacementTarget)\b/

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
    if i > start && line && (line =~ BOUNDARY_RE || line =~ /^\s*(namespace|section|end)\b/)
      break
    end
    block << lines[i]
    i += 1
  end
  [block, i]
end

def compact_body(text)
  text.lines.map { |line| line.sub(/--.*$/, "").strip }.reject(&:empty?).join(" ")
end

def code_without_comments(text)
  text.gsub(%r{/-.*?-/}m, "")
    .lines
    .map { |line| line.sub(/--.*$/, "") }
    .join
end

def body_after_assignment(text)
  if text.include?(":=")
    text.split(":=", 2).last.to_s
  elsif text =~ /\bby\b/
    text.split(/\bby\b/, 2).last.to_s
  else
    ""
  end
end

def short_block?(text)
  text.lines.reject { |line| line.strip.empty? || line.strip.start_with?("--") }.length <= 4
end

def record_constructor?(text)
  text =~ /\bwhere\b/ || text =~ /:=\s*\{/
end

def prop_definition?(text)
  text =~ /:\s*Prop\s*:=/
end

def type_alias?(text)
  rhs = body_after_assignment(text).lines.map(&:strip).find { |line| !line.empty? }.to_s
  return false if rhs.empty?
  return false if rhs =~ /\b(where|fun|match|if|then|else)\b/
  rhs =~ /\A[\w'.ℝℂℚ]+(?:\s*(?:->|→)\s*[\w'.ℝℂℚ]+)*\z/ ||
    rhs =~ /\AType(?:\s+\d+)?\z/
end

def literal_physics_result?(name, text)
  code = code_without_comments(text)
  down = name.downcase
  return false if down =~ /(timeindex|xindex|yindex|zindex)$/
  return false if down =~ /(field|space|carrier|state|operator|tensor)$/
  return false unless down =~ RESULT_NAME_RE
  return false if type_alias?(code)
  return false if record_constructor?(code)
  return false if code =~ /\b(anomalyContributionSum|LeftWeylMultiplet|List\s+LeftWeylMultiplet)\b/
  if name.start_with?("PhysicsLogic.QFT.CFT.TwoDimensional.") &&
      code =~ /\b(stressTensorDoubleContractionCoeff|centralChargeFromTTOPEFourthPole|minimal_model_c|minimal_model_weight_formula|isingKacLabel|correlationLengthExponentFromEnergyWeight|magnetizationExponentFromSpinWeightAndNu|susceptibilityExponentFromSpinWeightAndNu)\b/
    return false
  end

  signature = code.split(/:=|\bwhere\b/, 2).first.to_s
  has_parameters = signature =~ /(\([^)]*:\s*[^)]*\)|\{[^}]*:\s*[^}]*\}|\[[^\]]*\])/
  return false if has_parameters && down !~ HIGH_RISK_LITERAL_RE

  rhs = body_after_assignment(code)
  return false if rhs.empty?
  short_block?(code) && rhs =~ /(\b\d+\b|Real\.pi|Complex\.I|Complex\.exp|Real\.sqrt|\/|\^)/
end

def formula_def?(name, text)
  down = name.downcase
  return true if down =~ RESULT_NAME_RE
  return true if text =~ /:\s*(ℝ|ℂ|Nat|Int|CentralCharge|ScalingDimension|LengthScale|AreaScale|MassScale|EntropyMeasure)\b/
  body_after_assignment(text) =~ /(\+|\-|\*|\/|\^|Real\.|Complex\.|Finset\.sum|∫|deriv|exp|log|sqrt)/
end

def metadata_support?(file, name, text)
  file.include?("/PaperLogic/") ||
    name =~ /(Ledger|Manifest|Header|Record|Reconstruction|Status|Claim|Support)/ ||
    text =~ /\b(FaithfulnessLedger|ReaderReconstructionTest|PaperRecord|SupportHeader|ClaimHeader|BridgeHeader)\b/
end

def instance_def?(name, text)
  down = name.downcase
  record_constructor?(text) ||
    down =~ /(example|canonical|model|instance|theory|setup|data|bridge|spectrum|carrier|sector|ledger|record|claim|support|framework)/
end

def one_line_delegation?(text)
  body = compact_body(body_after_assignment(text))
  return false if body.empty?
  return false if body =~ /\b(where|fun|match|if|then|else|calc|have|suffices|constructor|cases|induction)\b/
  return false unless short_block?(text)
  return true if body =~ /\Aby\s+(?:exact|apply)\s+[A-Za-z_][A-Za-z0-9_'.]*(?:\s|$)/
  return false if body =~ /\Aby\s+/
  body =~ /\A[A-Za-z_][A-Za-z0-9_'.]*(?:\s|$)/
end

def theorem_gap_discharge?(text)
  return false unless text =~ GAP_RE
  body = compact_body(body_after_assignment(text))
  return false if body.empty?
  return true if body =~ /\A(?:by\s+)?(?:exact|apply)\s+.*(?:\.proof\b|\.evidence\b|\.discharge\b|\bdischarge\b)/
  short_block?(text) && body =~ /(?:\.proof\b|\.evidence\b|\.discharge\b|\bdischarge\b)/
end

def theatre_theorem?(text)
  body = compact_body(body_after_assignment(text))
  return true if short_block?(text) && body =~ SIMPLE_THEATRE_RE
  return true if short_block?(text) && body =~ /\A(?:by\s+)?simp(?:\s|$)/
  false
end

def structure_coherence_theorem?(name, text)
  down = name.downcase
  return false unless down =~ STRUCTURE_COHERENCE_NAME_RE
  body = compact_body(body_after_assignment(text))
  return false if body.empty?
  return true if short_block?(text) &&
    body =~ /\A(?:by\s+)?(?:exact\s+)?[A-Za-z_][A-Za-z0-9_'.]*(?:\.[A-Za-z_][A-Za-z0-9_']*)+\s*\z/
  return true if body =~ /\Aby\s+(?:rw|simp)\s*\[[^\]]+\]\s*(?:rfl|exact\s+[A-Za-z_][A-Za-z0-9_'.]*(?:\.[A-Za-z_][A-Za-z0-9_']*)+)?\s*\z/
  false
end

def arithmetic_on_definition_theorem?(text)
  body = compact_body(body_after_assignment(text))
  return false if body.empty?
  return true if body =~ /\A(?:by\s+)?constructor\s*<;>\s*simp\s*\[[^\]]+\]\s*\z/
  return false unless body =~ ARITHMETIC_ON_DEFINITION_RE
  return false if body =~ PHYSICS_DERIVATION_SIGNAL_RE

  text =~ /\b(unfold|simp\s*\[|rw\s*\[)\b/ &&
    body =~ /\b(ring_nf|ring|field_simp|norm_num|linarith|nlinarith|positivity)\b/
end

def substantive_theorem_override?(name)
  SUBSTANTIVE_THEOREM_OVERRIDES.include?(name)
end

def substantive_theorem?(text)
  text =~ SUBSTANTIVE_PROOF_RE && !short_block?(text)
end

records = []
Dir.glob("PhysicsLogic/**/*.lean").sort.each do |file|
  lines, active = active_code_lines(file)
  i = 0
  while i < lines.length
    line = active[i]
    if line && line =~ DECL_RE
      kind = Regexp.last_match(1)
      local = Regexp.last_match(2)
      block, next_i = decl_block(lines, active, i)
      text = block.join("\n")
      fq = full_name(active, i, local)
      down = fq.downcase

      layer = "needs-review"
      proof_or_def_kind = "needs-review"
      classification = "NeedsReview"
      layer_violation = "review"
      action = "review"
      reason = "first-pass declaration classifier; human review required"

      case kind
      when "structure", "class", "inductive"
        layer = "L1-primitive"
        proof_or_def_kind = kind
        if metadata_support?(file, fq, text)
          classification = "MetadataSupport"
          layer_violation = "no"
          action = "keep-if-reader-useful"
          reason = "typed support/provenance object; verify it exposes gaps or reader value"
        elsif kind == "inductive" && text.scan(/^\s*\|/).length == 1
          classification = "SingleConstructorType"
          layer_violation = "review"
          action = "review-or-replace"
          reason = "single-constructor inductive may be a label enum rather than physics data"
        else
          classification = "PrimitiveType"
          layer_violation = "review"
          action = "review-for-soundness"
          reason = "Layer 1 typed primitive; check object semantics, laws, and intended inhabitants"
        end
      when "def", "abbrev"
        if kind == "abbrev" && type_alias?(text)
          layer = "L1-primitive"
          proof_or_def_kind = "type-alias"
          classification = "PrimitiveType"
          layer_violation = "review"
          action = "review-for-soundness"
          reason = "type alias or field alias; check object semantics rather than treating it as a derived value"
        elsif prop_definition?(text)
          layer = "L1-primitive"
          proof_or_def_kind = "prop-definition"
          classification = "PropStatementDef"
          if down =~ THEOREMISH_NAME_RE && text !~ GAP_RE
            layer_violation = "review"
            action = "derive-or-turn-into-explicit-gap"
            reason = "theorem-shaped Prop definition is not a derivation"
          else
            layer_violation = "review"
            action = "review-claim-boundary"
            reason = "Prop-valued definition may be a legitimate predicate or an unproved theorem statement"
          end
        elsif literal_physics_result?(fq, text)
          layer = "L3-formula"
          proof_or_def_kind = "literal-physics-result"
          classification = "LiteralPhysicsResult"
          layer_violation = "yes"
          action = "replace-with-primitives-formula-and-derived-theorem-or-gap"
          reason = "physics result appears assigned as a literal/formula definition"
        elsif metadata_support?(file, fq, text)
          layer = "support-metadata"
          proof_or_def_kind = "metadata"
          classification = "MetadataSupport"
          layer_violation = "no"
          action = "keep-if-reader-useful"
          reason = "metadata/support declaration; it must remain subordinate to Lean content"
        elsif instance_def?(fq, text)
          layer = "L2-instance"
          proof_or_def_kind = "record-or-instance"
          classification = "ConcreteInstance"
          layer_violation = "review"
          action = "review-instance-faithfulness"
          reason = "candidate concrete instance or structured data; verify fields are derived or honest gaps"
        elsif formula_def?(fq, text)
          layer = "L3-formula"
          proof_or_def_kind = "formula"
          classification = "Formula"
          layer_violation = "review"
          action = "review-formula-source"
          reason = "formula/computable quantity; verify it is not substituting for a missing derivation"
        else
          layer = "L2-instance"
          proof_or_def_kind = "definition"
          classification = "Definition"
          layer_violation = "review"
          action = "review"
          reason = "general definition; classify manually if physics-facing"
        end
      when "theorem", "lemma"
        if text =~ /\bsorry\b/
          layer = "typed-gap"
          proof_or_def_kind = "sorry-stub"
          classification = "SorryStub"
          layer_violation = "review"
          action = "prove-or-keep-as-documented-gap"
          reason = "theorem is an explicit sorry-marked paper-parsing gap; docstring must state what would close it"
        elsif substantive_theorem_override?(fq)
          layer = "L4-substantive"
          proof_or_def_kind = "calibrated-derivation-chain"
          classification = "SubstantiveTheorem"
          layer_violation = "no"
          action = "keep"
          reason = "calibrated substantive theorem: proof may end in arithmetic but depends on a nontrivial physical/combinatorial derivation chain"
        elsif theorem_gap_discharge?(text)
          layer = "typed-gap"
          proof_or_def_kind = "assumption-discharge"
          classification = "GapDischarge"
          layer_violation = "review"
          action = "review-gap-honesty"
          reason = "theorem consumes an explicit support/assumption boundary; verify it is not advertised as derived physics"
        elsif structure_coherence_theorem?(fq, text)
          layer = "L4-coherence"
          proof_or_def_kind = "structure-field-projection"
          classification = "StructureCoherenceTheorem"
          layer_violation = "no"
          action = "keep-as-bookkeeping-or-move-out-of-reader-path"
          reason = "single-field projection/coherence theorem; keep out of substantive paper-logic counts"
        elsif theatre_theorem?(text)
          layer = "Theatre"
          proof_or_def_kind = "literal-or-simple-tactic"
          classification = "Theatre"
          layer_violation = "yes"
          action = "delete-or-replace-with-substantive-derivation"
          reason = "short proof by definitional or literal simplification"
        elsif one_line_delegation?(text)
          layer = "Wrapper"
          proof_or_def_kind = "delegation"
          classification = "Wrapper"
          layer_violation = "yes"
          action = "delete-or-inline-underlying-result"
          reason = "short theorem delegates to an existing declaration without adding derivation"
        elsif arithmetic_on_definition_theorem?(text)
          layer = "ArithmeticOnDefinition"
          proof_or_def_kind = "definition-arithmetic"
          classification = "ArithmeticOnDefinition"
          layer_violation = "review"
          action = "downgrade-to-example-or-replace-with-physics-derivation"
          reason = "proof unfolds local definitions and closes by arithmetic; do not count as physics derivation"
        elsif substantive_theorem?(text)
          layer = "L4-substantive"
          proof_or_def_kind = "multi-step-proof"
          classification = "SubstantiveTheorem"
          layer_violation = "no"
          action = "keep"
          reason = "multi-step proof signal present; review physics fidelity"
        else
          layer = "L4-coherence"
          proof_or_def_kind = "coherence-or-structural-proof"
          classification = "CoherenceTheorem"
          layer_violation = "review"
          action = "review-for-theatre-or-keep-as-coherence"
          reason = "structural/coherence theorem candidate; verify it does not advertise paper content"
        end
      end

      records << Record.new(
        file: file,
        line: i + 1,
        name: fq,
        kind: kind,
        layer: layer,
        proof_or_def_kind: proof_or_def_kind,
        classification: classification,
        layer_violation: layer_violation,
        action: action,
        reason: reason
      )
      i = [next_i, i + 1].max
    else
      i += 1
    end
  end
end

if mode == "--summary"
  puts "declaration classification audit"
  puts "total declarations: #{records.length}"
  puts
  puts "by kind:"
  records.group_by(&:kind).sort.each do |kind, items|
    puts "  #{kind}: #{items.length}"
  end
  puts
  puts "by layer:"
  records.group_by(&:layer).sort.each do |layer, items|
    puts "  #{layer}: #{items.length}"
  end
  puts
  puts "by classification:"
  records.group_by(&:classification).sort.each do |classification, items|
    puts "  #{classification}: #{items.length}"
  end
  puts
  puts "layer-violation signal:"
  records.group_by(&:layer_violation).sort.each do |signal, items|
    puts "  #{signal}: #{items.length}"
  end
  flagged = records.select { |r| r.layer_violation == "yes" }
  puts
  puts "first layer-violation candidates:"
  flagged.first(25).each do |r|
    puts "  #{r.file}:#{r.line}: #{r.kind} #{r.name} [#{r.classification}] -> #{r.action}"
  end
else
  csv = CSV.generate do |out|
    out << %w[file line name kind layer proof_or_def_kind classification layer_violation action reason]
    records.each do |r|
      out << [
        r.file, r.line, r.name, r.kind, r.layer, r.proof_or_def_kind,
        r.classification, r.layer_violation, r.action, r.reason
      ]
    end
  end
  print csv
end
RUBY
