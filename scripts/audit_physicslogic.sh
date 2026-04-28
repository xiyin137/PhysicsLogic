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

check_has_matches() {
  local label="$1"
  local pattern="$2"
  shift 2
  local tmp
  tmp="$(mktemp)"
  if rg -n "$pattern" "$@" > "$tmp"; then
    note_ok "$label"
  else
    note_fail "$label"
  fi
  rm -f "$tmp"
}

count_matches() {
  local pattern="$1"
  shift
  { rg -n "$pattern" "$@" || true; } | wc -l | tr -d '[:space:]'
}

check_min_theorems() {
  local label="$1"
  local minimum="$2"
  shift 2
  local actual
  actual="$(count_matches '^\s*theorem\s+' "$@" --glob '*.lean')"
  printf '%s theorem count: %s / %s\n' "$label" "$actual" "$minimum"
  if (( actual >= minimum )); then
    note_ok "$label theorem-count budget"
  else
    note_fail "$label theorem-count budget"
  fi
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

section "Line-read rewrite mandate"
check_has_matches "AGENTS carries line-read rewrite mandate" \
  '^## Line-Read Rewrite Mandate\b' AGENTS.md
check_has_matches "blueprint carries line-read rewrite mandate" \
  '^## Line-Read Rewrite Mandate\b' blueprint.md
check_has_matches "agents chat carries exact line-read counter" \
  '^## 2026-04-27: Line-Read Rewrite Counter\b' agents_chat.md

section "Forbidden placeholder forms"
check_no_matches "no sorry or axiom declarations" '^\s*(sorry|axiom)\b' PhysicsLogic PhysicsLogicTest.lean --glob '*.lean'
check_no_matches "no theorem pass-through naming" '^\s*theorem\s+[^:\s]*_via_assumption\b' PhysicsLogic PhysicsLogicTest.lean --glob '*.lean'
check_no_matches "no Bool checklist fields" '\bBool\b' PhysicsLogic PhysicsLogicTest.lean --glob '*.lean'
check_no_matches "no Classical.choose escapes" '\bClassical\.choose\b' PhysicsLogic PhysicsLogicTest.lean --glob '*.lean'
check_no_matches "no trivial True lambdas" 'fun\s+_\s*=>\s*True\b' PhysicsLogic PhysicsLogicTest.lean --glob '*.lean'
check_no_matches "no direct True placeholders" '(:=|:)\s*True\s*(?:--.*)?$' PhysicsLogic PhysicsLogicTest.lean --glob '*.lean'
check_no_matches "no blanket unused-variable linter masks" 'set_option\s+linter\.unusedVariables\s+false\b' PhysicsLogic PhysicsLogicTest.lean --glob '*.lean'
check_no_matches "AQFT locality axioms use Mathlib multiplication" '\bnet\.mul\b' PhysicsLogic/QFT/AQFT/Axioms.lean
check_has_matches "Wightman exposes Reeh-Schlieder theorem target" \
  'def\s+ReehSchliederRegionCyclicity\b' PhysicsLogic/QFT/Wightman/Axioms.lean
check_has_matches "Wightman exposes PCT theorem target" \
  'def\s+PCTWightmanIdentity\b' PhysicsLogic/QFT/Wightman/Theorems.lean
check_has_matches "AQFT exposes explicit local GNS intertwiner data" \
  'structure\s+LocalGNSUnitaryIntertwiner\b' PhysicsLogic/QFT/AQFT/Representations.lean
check_has_matches "AQFT superselection exposes spin-statistics target" \
  'def\s+SuperselectionSpinStatisticsConclusion\b' PhysicsLogic/QFT/AQFT/Superselection.lean
check_no_matches "Wightman and AQFT frontier files have no support-token discharge helpers" \
  'import\s+PhysicsLogic\.Assumptions|MathSupportAssumption|PhysicsAssumption|AssumptionId\.(wightman|aqft)|_via_assumption' \
  PhysicsLogic/QFT/Wightman/Axioms.lean \
  PhysicsLogic/QFT/Wightman/Theorems.lean \
  PhysicsLogic/QFT/AQFT/Representations.lean \
  PhysicsLogic/QFT/AQFT/Superselection.lean
check_no_matches "finite paired spectra do not use fake beta weights" '\bbetaWeight\b' PhysicsLogic --glob '*.lean'
check_no_matches "Witten T3 compactification has no single-case label enums" 'inductive\s+(CompactManifold|BoundaryConditionChoice|BoundarySpinStructure|BoundaryGaugeTwist|PreservedSupercharge|FiniteVolumeRegulator|SourceTheoryLabel)\b' PhysicsLogic/Papers/WittenConstraints.lean
check_no_matches "Witten SU(N) count is not assigned to raw FlatModuli cardinality" 'Fintype\.card\s*\([^)]*FlatModuli' PhysicsLogic --glob '*.lean'
check_no_matches "Witten obstruction has no collapsed vacuumFromNonzeroIndex bridge" '\bvacuumFromNonzeroIndex\b' PhysicsLogic --glob '*.lean'
check_no_matches "Assumption discharge APIs are not theorem-shaped" \
  '^\s*theorem\s+(discharge|toPhysicsAssumption)\b' \
  PhysicsLogic/Assumptions.lean
check_no_matches "Bell source-correlation bridge is not theorem-shaped" \
  '^\s*theorem\s+quantum_correlation_is_physical\b' \
  PhysicsLogic/Papers/Bell.lean

section "Definition soundness audit"
if scripts/audit_definition_soundness.sh --summary; then
  note_ok "definition-soundness inventory generated"
else
  note_fail "definition-soundness inventory generated"
fi
definition_tmp="$(mktemp)"
if scripts/audit_definition_soundness.sh > "$definition_tmp"; then
  if [[ -f docs/audits/definition_soundness.csv ]] &&
      cmp -s "$definition_tmp" docs/audits/definition_soundness.csv; then
    note_ok "definition-soundness inventory is current"
  else
    note_fail "definition-soundness inventory is current"
  fi
else
  note_fail "definition-soundness inventory generated"
fi
if ruby - "$definition_tmp" <<'RUBY'
require "csv"

rows = CSV.read(ARGV.fetch(0), headers: true)
bad = rows.select { |row| row.fetch("non_vacuous") == "no" }
puts "definition soundness non_vacuous=no: #{bad.length} / 0"
exit(bad.empty? ? 0 : 1)
RUBY
then
  note_ok "definition-soundness non-vacuity budget"
else
  note_fail "definition-soundness non-vacuity budget"
fi

section "Declaration classification audit"
if scripts/audit_declaration_classification.sh --summary; then
  note_ok "declaration-classification summary generated"
else
  note_fail "declaration-classification summary generated"
fi
declaration_tmp="$(mktemp)"
if scripts/audit_declaration_classification.sh > "$declaration_tmp"; then
  if [[ -f docs/audits/declaration_classification.csv ]] &&
      cmp -s "$declaration_tmp" docs/audits/declaration_classification.csv; then
    note_ok "declaration-classification inventory is current"
  else
    note_fail "declaration-classification inventory is current"
  fi
else
  note_fail "declaration-classification inventory generated"
fi
if ruby - "$declaration_tmp" <<'RUBY'
require "csv"

path = ARGV.fetch(0)
budgets = {
  "Theatre" => 0,
  "Wrapper" => 0,
  "LiteralPhysicsResult" => 0,
  "GapDischarge" => 0,
}
layer_budgets = {
  "yes" => 0,
}

classification_counts = Hash.new(0)
layer_violation_counts = Hash.new(0)
CSV.foreach(path, headers: true) do |row|
  classification_counts[row.fetch("classification")] += 1
  layer_violation_counts[row.fetch("layer_violation")] += 1
end

failed = false
budgets.each do |classification, max|
  actual = classification_counts[classification]
  puts "declaration classification #{classification}: #{actual} / #{max}"
  failed ||= actual > max
end
layer_budgets.each do |violation, max|
  actual = layer_violation_counts[violation]
  puts "declaration layer_violation=#{violation}: #{actual} / #{max}"
  failed ||= actual > max
end
exit(failed ? 1 : 0)
RUBY
then
  note_ok "declaration-classification violation budgets"
else
  note_fail "declaration-classification violation budgets"
fi
rm -f "$declaration_tmp"

section "Rejected Witten wrapper gates"
check_no_matches "Witten benchmark has no rejected paired-trace wrapper hooks" \
  'theorem\s+(finite_paired_witten_trace_eq_zeroModeIndex|finite_paired_witten_trace_betaIndependent|finite_paired_derived_trace_real_eq_index)\b' \
  PhysicsLogic/Papers/WittenConstraints.lean
check_no_matches "Witten benchmark has no rejected finite-spectrum index wrappers" \
  'theorem\s+(witten_index_data_from_finite_paired_spectrum_defined|witten_index_data_from_finite_paired_spectrum_betaIndependent|witten1982_obstruction_from_regulated_index|witten1982_obstruction_from_finite_paired_spectrum)\b' \
  PhysicsLogic/Papers/WittenConstraints.lean
check_has_matches "Supersymmetry algebra has finite nonzero-energy pairing block" \
  'structure\s+NonzeroEnergySUSYPairingBlock\b' \
  PhysicsLogic/QFT/Supersymmetry/Algebra.lean
check_has_matches "Supersymmetry algebra derives block multiplicity equality" \
  'theorem\s+bosonic_card_eq_fermionic\b' \
  PhysicsLogic/QFT/Supersymmetry/Algebra.lean
check_has_matches "SUSY-QM example has concrete positive-energy pairing block" \
  'def\s+pairedPositiveEnergyBlock\b' \
  PhysicsLogic/Examples/SUSYQuantumMechanics.lean
check_has_matches "SUSY-QM example ties pairing block to model supercharge" \
  'theorem\s+pairedPositiveEnergyBlock_supercharge_matches_model\b' \
  PhysicsLogic/Examples/SUSYQuantumMechanics.lean
check_has_matches "SUSY-QM example derives positive bosonic energy" \
  'theorem\s+pairedPositiveBosonicMode_energy_two\b' \
  PhysicsLogic/Examples/SUSYQuantumMechanics.lean
check_has_matches "PairedSpectrum has block-derived finite spectrum interface" \
  'structure\s+FiniteBlockPairedSpectrum\b' \
  PhysicsLogic/QFT/Supersymmetry/PairedSpectrum.lean
check_has_matches "Block-derived PairedSpectrum has typed zero-mode sectors" \
  'BosonicZeroMode\s*:\s*Type' \
  PhysicsLogic/QFT/Supersymmetry/PairedSpectrum.lean
check_no_matches "Block-derived PairedSpectrum does not store raw zero-mode counts" \
  '^\s+(bosonicZeroModes|fermionicZeroModes)\s*:\s*Nat\b' \
  PhysicsLogic/QFT/Supersymmetry/PairedSpectrum.lean
check_has_matches "PairedSpectrum derives positive-level pairing from blocks" \
  'theorem\s+positiveLevel_pairing_from_block\b' \
  PhysicsLogic/QFT/Supersymmetry/PairedSpectrum.lean
check_has_matches "SUSY-QM example builds finite spectrum from pairing blocks" \
  'def\s+pairedSpectrumFiniteBlockPairedSpectrum\b' \
  PhysicsLogic/Examples/SUSYQuantumMechanics.lean
check_has_matches "PairedSpectrum proves nonzero finite index gives zero-mode sector" \
  'theorem\s+zeroModeIndex_nonzero_implies_zeroMode_present\b' \
  PhysicsLogic/QFT/Supersymmetry/PairedSpectrum.lean
check_has_matches "PairedSpectrum proves nonzero finite index gives inhabited zero-mode sector" \
  'theorem\s+zeroModeIndex_nonzero_implies_zeroMode_nonempty\b' \
  PhysicsLogic/QFT/Supersymmetry/PairedSpectrum.lean
check_has_matches "PairedSpectrum has finite ground-state bridge interface" \
  'structure\s+FiniteBlockGroundStateSpectrum\b' \
  PhysicsLogic/QFT/Supersymmetry/PairedSpectrum.lean
check_has_matches "PairedSpectrum proves nonzero finite index gives zero-energy state" \
  'theorem\s+zeroModeIndex_nonzero_implies_zeroEnergyState\b' \
  PhysicsLogic/QFT/Supersymmetry/PairedSpectrum.lean
check_has_matches "Witten index derives nonzero index from nonzero trace value" \
  'theorem\s+WittenIndexDefined\.nonzero_of_traceValue_ne_zero\b' \
  PhysicsLogic/QFT/Supersymmetry/Index.lean
check_has_matches "PairedSpectrum derives nonzero WittenIndexData from nonzero finite trace" \
  'theorem\s+toWittenIndexData_nonzero_of_gradedTraceReal_ne_zero\b' \
  PhysicsLogic/QFT/Supersymmetry/PairedSpectrum.lean
check_has_matches "PairedSpectrum derives zero-energy state from nonzero finite trace" \
  'theorem\s+zeroEnergyState_of_gradedTraceReal_ne_zero\b' \
  PhysicsLogic/QFT/Supersymmetry/PairedSpectrum.lean
check_has_matches "SUSY-QM example applies nonzero-index zero-mode theorem" \
  'theorem\s+pairedSpectrum_nonzeroIndex_zeroMode_present\b' \
  PhysicsLogic/Examples/SUSYQuantumMechanics.lean
check_has_matches "SUSY-QM example applies inhabited zero-mode theorem" \
  'theorem\s+pairedSpectrum_nonzeroIndex_zeroMode_nonempty\b' \
  PhysicsLogic/Examples/SUSYQuantumMechanics.lean
check_has_matches "SUSY-QM example applies finite ground-state bridge" \
  'theorem\s+pairedSpectrum_nonzeroIndex_zeroEnergyState\b' \
  PhysicsLogic/Examples/SUSYQuantumMechanics.lean
check_has_matches "SUSY-QM audit ties bridge to concrete ground state" \
  'theorem\s+pairedSpectrumSUSYQM_groundStateBridge_sound\b' \
  PhysicsLogic/Examples/SUSYQuantumMechanics.lean
check_has_matches "PairedSpectrum proves finite trace integrality from cancellation" \
  'theorem\s+gradedTraceReal_integerValued\b' \
  PhysicsLogic/QFT/Supersymmetry/PairedSpectrum.lean
check_has_matches "Block-derived PairedSpectrum inherits finite trace integrality" \
  'theorem\s+gradedTraceReal_integerValued_from_blocks\b' \
  PhysicsLogic/QFT/Supersymmetry/PairedSpectrum.lean
check_no_matches "SUSY-QM example has no finite trace integrality wrapper" \
  'theorem\s+pairedSpectrumFiniteTrace_integerValued\b' \
  PhysicsLogic/Examples/SUSYQuantumMechanics.lean
check_has_matches "SUSY harmonic oscillator cutoff trace theorem exists" \
  'theorem\s+cutoffSupertrace_eq_one\b' \
  PhysicsLogic/Examples/SUSYHarmonicOscillator.lean
check_has_matches "SUSY harmonic oscillator cutoff trace limit theorem exists" \
  'theorem\s+cutoffSupertrace_tendsto_one\b' \
  PhysicsLogic/Examples/SUSYHarmonicOscillator.lean
check_has_matches "SUSY harmonic oscillator cutoff uses block-paired spectrum" \
  'def\s+cutoffBlockPairedSpectrum\b' \
  PhysicsLogic/Examples/SUSYHarmonicOscillator.lean
check_has_matches "SUSY harmonic oscillator cutoff block trace theorem exists" \
  'theorem\s+cutoffBlockPairedSpectrum_trace_eq_one\b' \
  PhysicsLogic/Examples/SUSYHarmonicOscillator.lean
check_has_matches "SUSY harmonic oscillator block trace limit theorem exists" \
  'theorem\s+cutoffBlockPairedSpectrum_trace_tendsto_one\b' \
  PhysicsLogic/Examples/SUSYHarmonicOscillator.lean
check_has_matches "Philosophy exposes typed IsLimitOf relation" \
  'structure\s+IsLimitOf\b' \
  PhysicsLogic/Philosophy/Relations.lean
check_has_matches "SUSY harmonic oscillator cutoff trace instantiates IsLimitOf" \
  'def\s+cutoffBlockTraceLimitToIndexOne\b' \
  PhysicsLogic/Examples/SUSYHarmonicOscillator.lean
check_has_matches "SUSY harmonic oscillator cutoff has explicit state carrier" \
  'inductive\s+CutoffOscillatorState\b' \
  PhysicsLogic/Examples/SUSYHarmonicOscillator.lean
check_no_matches "SUSY harmonic oscillator fermionic sector is not a single-constructor label enum" \
  'inductive\s+CutoffFermionicSector\b' \
  PhysicsLogic/Examples/SUSYHarmonicOscillator.lean
check_has_matches "SUSY harmonic oscillator cutoff has unique zero-energy theorem" \
  'theorem\s+cutoffZeroEnergy_unique\b' \
  PhysicsLogic/Examples/SUSYHarmonicOscillator.lean
check_has_matches "SUSY harmonic oscillator cutoff has ground-state bridge" \
  'def\s+cutoffGroundStateSpectrum\b' \
  PhysicsLogic/Examples/SUSYHarmonicOscillator.lean
check_has_matches "SUSY harmonic oscillator cutoff derives zero-energy state from index" \
  'theorem\s+cutoffBlockSpectrum_nonzeroIndex_zeroEnergyState\b' \
  PhysicsLogic/Examples/SUSYHarmonicOscillator.lean
check_has_matches "SUSY harmonic oscillator derives zero-energy state from nonzero trace" \
  'theorem\s+cutoffBlockSpectrum_nonzeroTrace_zeroEnergyState\b' \
  PhysicsLogic/Examples/SUSYHarmonicOscillator.lean
check_has_matches "Witten benchmark imports concrete oscillator example" \
  'import\s+PhysicsLogic\.Examples\.SUSYHarmonicOscillator\b' \
  PhysicsLogic/Papers/WittenConstraints.lean
check_no_matches "Witten benchmark has no paper-local oscillator theorem wrappers" \
  'theorem\s+susyHarmonicOscillator_' \
  PhysicsLogic/Papers/WittenConstraints.lean
check_has_matches "Witten benchmark manifest lists oscillator cutoff trace theorem" \
  'PhysicsLogic\.Examples\.SUSYHarmonicOscillator\.cutoffSupertrace_eq_one' \
  PhysicsLogic/Papers/WittenConstraints.lean
check_has_matches "Witten benchmark manifest lists oscillator cutoff limit theorem" \
  'PhysicsLogic\.Examples\.SUSYHarmonicOscillator\.cutoffSupertrace_tendsto_one' \
  PhysicsLogic/Papers/WittenConstraints.lean
check_has_matches "Witten benchmark manifest lists oscillator nonzero-trace ground-state theorem" \
  'PhysicsLogic\.Examples\.SUSYHarmonicOscillator\.cutoffBlockSpectrum_nonzeroTrace_zeroEnergyState' \
  PhysicsLogic/Papers/WittenConstraints.lean
check_has_matches "Witten benchmark imports concrete SU2 T3 sector example" \
  'import\s+PhysicsLogic\.Examples\.SU2T3VacuumSector\b' \
  PhysicsLogic/Papers/WittenConstraints.lean
check_no_matches "Witten benchmark has no paper-local SU2 theorem wrappers" \
  'theorem\s+su2T3_quantizedVacuumSector_' \
  PhysicsLogic/Papers/WittenConstraints.lean
check_has_matches "Witten benchmark manifest lists SU2 T3 sector cardinality theorem" \
  'PhysicsLogic\.Examples\.SU2T3VacuumSector\.su2QuantizedVacuumSectorT3_card_eq_two' \
  PhysicsLogic/Papers/WittenConstraints.lean
check_has_matches "Witten benchmark manifest lists SU2 T3 classical projection theorem" \
  'PhysicsLogic\.Examples\.SU2T3VacuumSector\.su2QuantizedVacuumSectorT3_classical_projection_constant' \
  PhysicsLogic/Papers/WittenConstraints.lean
check_no_matches "Witten benchmark has no paper-local regulated/source-theory schemas" \
  'structure\s+(WittenRegulatedSystemInput|SYMSourceTheoryInput)\b|def\s+(susyQM|indexData|indexFramework|obstructionData)\b' \
  PhysicsLogic/Papers/WittenConstraints.lean
check_no_matches "Witten benchmark has no singleton string selected supercharge" \
  'selectedPreservedSupercharge|witten1982\.selected_supercharge|\{ label : String // label = "witten1982\.selected_supercharge" \}' \
  PhysicsLogic/Papers/WittenConstraints.lean
check_has_matches "Witten benchmark has finite N=1 supercharge carrier" \
  'inductive\s+FourDimensionalN1Supercharge\b' \
  PhysicsLogic/Papers/WittenConstraints.lean
check_has_matches "Witten benchmark proves T3 preserved supercharge list complete" \
  'theorem\s+t3PreservedSupercharges_complete\b' \
  PhysicsLogic/Papers/WittenConstraints.lean
check_has_matches "Witten framework derives regulator SUSY preservation from bridge data" \
  'theorem\s+WittenIndexFramework\.t3RegulatorPreservesSupersymmetry\b' \
  PhysicsLogic/QFT/Supersymmetry/WittenIndex.lean
check_has_matches "Witten framework derives analytic control from trace and beta data" \
  'theorem\s+WittenIndexFramework\.regulatedAnalyticControl\b' \
  PhysicsLogic/QFT/Supersymmetry/WittenIndex.lean
check_no_matches "Witten obstruction data has no support-token assumption fields" \
  'MathSupportAssumption\s+AssumptionId\.(wittenT3RegulatorPreservesSUSY|wittenT3SpectrumDiscrete|wittenContinuumLimitFromIntegerBetaIndependent)|regulatorPreservesSUSY\s*:\s*MathSupportAssumption|spectrumDiscrete\s*:\s*MathSupportAssumption|continuumLimit\s*:\s*MathSupportAssumption' \
  PhysicsLogic/QFT/Supersymmetry/WittenIndex.lean PhysicsLogic/Papers/WittenConstraints.lean
check_has_matches "SU2 T3 quantized vacuum-sector example exists" \
  'def\s+su2QuantizedVacuumSectorT3\b' \
  PhysicsLogic/Examples/SU2T3VacuumSector.lean
check_has_matches "SU2 T3 quantized vacuum-sector cardinality theorem exists" \
  'theorem\s+su2QuantizedVacuumSectorT3_card_eq_two\b' \
  PhysicsLogic/Examples/SU2T3VacuumSector.lean
check_has_matches "SU2 T3 quantum sectors do not claim distinct classical moduli points" \
  'theorem\s+su2QuantizedVacuumSectorT3_classical_projection_constant\b' \
  PhysicsLogic/Examples/SU2T3VacuumSector.lean
check_has_matches "FluidMechanics has cylindrical pipe Navier-Stokes reduction" \
  'def\s+SatisfiesSteadyPipeAxialNavierStokes\b' \
  PhysicsLogic/FluidMechanics/NavierStokes.lean
check_has_matches "FluidMechanics pipe residual has theorem-bearing algebra" \
  'theorem\s+steadyPipeAxialResidual_zero_of_laplacian_eq\b' \
  PhysicsLogic/FluidMechanics/NavierStokes.lean
check_has_matches "Poiseuille canonical example exists" \
  'def\s+poiseuilleAxialVelocity\b' \
  PhysicsLogic/Examples/PoiseuilleFlow.lean
check_has_matches "Poiseuille keeps volumetric flux primitive substrate" \
  'def\s+poiseuilleVolumetricFluxPrimitive\b' \
  PhysicsLogic/Examples/PoiseuilleFlow.lean
check_has_matches "Poiseuille profile satisfies reduced Navier-Stokes theorem" \
  'theorem\s+poiseuille_satisfies_steady_pipe_axial_navier_stokes\b' \
  PhysicsLogic/Examples/PoiseuilleFlow.lean
check_no_matches "Poiseuille exports no theorem-shaped arithmetic on definitions" \
  '(theorem|lemma)\s+(poiseuilleAxialVelocity_deriv|poiseuilleRadialFlux_deriv|poiseuilleCylindricalLaplacian|poiseuille_noSlip_at_wall|poiseuille_noSlip_at_negative_wall|poiseuille_centerline_deriv_zero|poiseuilleVolumetricFluxPrimitive_deriv|poiseuilleVolumetricFlux_wall_value)\b' \
  PhysicsLogic/Examples/PoiseuilleFlow.lean
check_has_matches "FluidMechanics has planar shear Navier-Stokes reduction" \
  'def\s+SatisfiesSteadyPlanarShearNavierStokes\b' \
  PhysicsLogic/FluidMechanics/NavierStokes.lean
check_has_matches "Couette canonical example exists" \
  'def\s+couetteVelocity\b' \
  PhysicsLogic/Examples/CouetteFlow.lean
check_has_matches "Couette profile has planar shear Laplacian theorem" \
  'theorem\s+couetteVelocity_planarShearLaplacian_zero\b' \
  PhysicsLogic/Examples/CouetteFlow.lean
check_has_matches "Couette profile derives both plate boundary values" \
  'theorem\s+couetteVelocity_plate_values\b' \
  PhysicsLogic/Examples/CouetteFlow.lean
check_has_matches "Couette profile satisfies reduced Navier-Stokes theorem" \
  'theorem\s+couette_satisfies_steady_planar_shear_navier_stokes\b' \
  PhysicsLogic/Examples/CouetteFlow.lean
check_no_matches "FluidMechanics has no uninstantiated Taylor-Green exact-solution schema" \
  'structure\s+ExactNSSolutions\b|def\s+taylorGreenVortex\b' \
  PhysicsLogic/FluidMechanics/NavierStokes.lean
check_has_matches "FluidMechanics has planar incompressible residual interface" \
  'def\s+SatisfiesSteadyPlanarIncompressibleNavierStokes\b' \
  PhysicsLogic/FluidMechanics/NavierStokes.lean
check_has_matches "Planar stagnation example exists" \
  'def\s+stagnationU\b' \
  PhysicsLogic/Examples/PlanarStagnationFlow.lean
check_has_matches "Planar stagnation satisfies reduced Navier-Stokes theorem" \
  'theorem\s+stagnation_satisfies_steady_planar_incompressible_navier_stokes\b' \
  PhysicsLogic/Examples/PlanarStagnationFlow.lean
check_no_matches "Planar stagnation exports no theorem-shaped arithmetic on definitions" \
  '(theorem|lemma)\s+(stagnationPressure_dx|stagnationPressure_dy|stagnation_divergence_zero|stagnation_convective_x|stagnation_convective_y|stagnationU_laplacian_zero|stagnationV_laplacian_zero|stagnation_ns_x_residual_zero|stagnation_ns_y_residual_zero)\b' \
  PhysicsLogic/Examples/PlanarStagnationFlow.lean
check_no_matches "FluidMechanics has no uninstantiated Euler/potential/vorticity theory records" \
  'structure\s+(EulerFlowTheory|PotentialFlowTheory|VorticityTheory)\b' \
  PhysicsLogic/FluidMechanics/Euler.lean PhysicsLogic/FluidMechanics/Vorticity.lean
check_has_matches "FluidMechanics has planar potential-flow interface" \
  'def\s+IsPlanarPotentialFlow\b' \
  PhysicsLogic/FluidMechanics/Euler.lean
check_has_matches "FluidMechanics has planar scalar-vorticity interface" \
  'def\s+planarScalarVorticity\b' \
  PhysicsLogic/FluidMechanics/Vorticity.lean
check_has_matches "Planar potential-flow example exists" \
  'def\s+stagnationPotential\b' \
  PhysicsLogic/Examples/PlanarPotentialFlow.lean
check_has_matches "Planar potential-flow example derives velocity from potential" \
  'theorem\s+stagnation_is_planar_potential_flow\b' \
  PhysicsLogic/Examples/PlanarPotentialFlow.lean
check_has_matches "Planar potential-flow example derives zero scalar vorticity" \
  'theorem\s+stagnation_planar_vorticity_zero\b' \
  PhysicsLogic/Examples/PlanarPotentialFlow.lean
check_has_matches "Planar potential-flow example derives zero vorticity advection" \
  'theorem\s+stagnation_vorticity_advection_residual_zero\b' \
  PhysicsLogic/Examples/PlanarPotentialFlow.lean
check_no_matches "FluidMechanics has no uninstantiated conservation/compressible regime records" \
  'structure\s+(ConservationLaws|CompressibleFlowTheory|FlowRegimeTheory)\b' \
  PhysicsLogic/FluidMechanics/Conservation.lean PhysicsLogic/FluidMechanics/Compressible.lean
check_has_matches "Rankine-Hugoniot shock example exists" \
  'def\s+downstreamVelocityFromMassFlux\b' \
  PhysicsLogic/Examples/RankineHugoniotShock.lean
check_has_matches "Rankine-Hugoniot shock derives mass flux continuity" \
  'theorem\s+downstream_mass_flux_eq\b' \
  PhysicsLogic/Examples/RankineHugoniotShock.lean
check_has_matches "Rankine-Hugoniot shock derives normal momentum continuity" \
  'theorem\s+downstream_pressure_momentum_eq\b' \
  PhysicsLogic/Examples/RankineHugoniotShock.lean
check_has_matches "Rankine-Hugoniot shock satisfies jump conditions" \
  'theorem\s+normalShock_rankineHugoniotConditions\b' \
  PhysicsLogic/Examples/RankineHugoniotShock.lean
check_has_matches "Classical harmonic oscillator example exists" \
  'def\s+oscillatorHamiltonian\b' \
  PhysicsLogic/Examples/ClassicalHarmonicOscillator.lean
check_has_matches "Classical oscillator derives momentum partial derivative" \
  'theorem\s+oscillatorHamiltonian_partial_p\b' \
  PhysicsLogic/Examples/ClassicalHarmonicOscillator.lean
check_has_matches "Classical oscillator derives exact Hamilton equations" \
  'theorem\s+sinusoidalSolution_satisfiesHamiltonEquations\b' \
  PhysicsLogic/Examples/ClassicalHarmonicOscillator.lean
check_has_matches "Classical oscillator derives conserved energy value" \
  'theorem\s+sinusoidalSolution_energy_eq_amplitude\b' \
  PhysicsLogic/Examples/ClassicalHarmonicOscillator.lean
check_has_matches "Classical scalar lane has affine scalar substrate" \
  'structure\s+AffineScalarField\b' \
  PhysicsLogic/ClassicalFieldTheory/Scalar.lean
check_has_matches "Affine scalar substrate derives massless KG residual" \
  'theorem\s+massless_typedKleinGordon\b' \
  PhysicsLogic/ClassicalFieldTheory/Scalar.lean
check_has_matches "Massless affine scalar example exists" \
  'def\s+timeLinearScalar\b' \
  PhysicsLogic/Examples/MasslessAffineScalar.lean
check_has_matches "Massless affine scalar example computes KG residual" \
  'theorem\s+timeLinearScalar_masslessKleinGordonResidual\b' \
  PhysicsLogic/Examples/MasslessAffineScalar.lean
check_has_matches "Massless plane wave example exists" \
  'def\s+leftMovingWave\b' \
  PhysicsLogic/Examples/MasslessPlaneWaveScalar.lean
check_has_matches "Massless plane wave derives time second derivative" \
  'theorem\s+leftMovingWave_timeSecond_hasDerivAt\b' \
  PhysicsLogic/Examples/MasslessPlaneWaveScalar.lean
check_has_matches "Massless plane wave derives spatial second derivative" \
  'theorem\s+leftMovingWave_spaceSecond_hasDerivAt\b' \
  PhysicsLogic/Examples/MasslessPlaneWaveScalar.lean
check_has_matches "Massless plane wave solves wave equation" \
  'theorem\s+leftMovingWave_solves_massless_wave_equation\b' \
  PhysicsLogic/Examples/MasslessPlaneWaveScalar.lean
check_has_matches "Complex scalar AQFT concrete net exists" \
  'def\s+complexScalarAlgebraNet\b' \
  PhysicsLogic/Examples/ComplexScalarAQFT.lean
check_has_matches "Complex scalar AQFT derives local commutativity" \
  'theorem\s+complexScalarNet_locality\b' \
  PhysicsLogic/Examples/ComplexScalarAQFT.lean
check_has_matches "Complex scalar AQFT proves zero-momentum spectrum closure" \
  'theorem\s+zeroMomentumSpectrumSet_closed\b' \
  PhysicsLogic/Examples/ComplexScalarAQFT.lean
check_has_matches "Complex scalar AQFT packages Haag-Kastler instance" \
  'def\s+complexScalarHaagKastlerQFT\b' \
  PhysicsLogic/Examples/ComplexScalarAQFT.lean
check_has_matches "FluidMechanics derives K41 second-order dimensional exponents" \
  'theorem\s+k41_secondOrderStructureDimension_forces_two_thirds\b' \
  PhysicsLogic/FluidMechanics/Basic.lean
check_has_matches "FluidMechanics derives K41 energy-spectrum dimensional exponents" \
  'theorem\s+k41_energySpectrumDimension_forces_five_thirds\b' \
  PhysicsLogic/FluidMechanics/Basic.lean
check_has_matches "Kolmogorov scaling example consumes K41 dimension theorem" \
  'theorem\s+energySpectrumPowersAreFiveThirds\b' \
  PhysicsLogic/Examples/KolmogorovScaling.lean
check_has_matches "Kolmogorov benchmark exposes K41 energy spectrum dimensional theorem" \
  'theorem\s+k41_energy_spectrum_dimensional_exponents_unique\b' \
  PhysicsLogic/Papers/Kolmogorov.lean
check_no_matches "Kolmogorov no longer blocks on zero-theorem NavierStokes lane" \
  '`PhysicsLogic\.FluidMechanics\.NavierStokes' \
  PhysicsLogic/Papers/Kolmogorov.lean

section "Faithfulness ledger gates"
check_has_matches "FaithfulnessLedger infrastructure exists" 'structure\s+FaithfulnessLedger\b' PhysicsLogic/PaperLogic/FaithfulnessLedger.lean
check_has_matches "ReaderReconstructionTest infrastructure exists" 'structure\s+ReaderReconstructionTest\b' PhysicsLogic/PaperLogic/FaithfulnessLedger.lean
check_has_matches "quantized vacuum-sector count boundary exists" 'structure\s+QuantizedVacuumSector\b' PhysicsLogic/QFT/GaugeTheory/FlatConnectionsOnTori.lean
check_has_matches "Witten obstruction exposes T3 regulator-preserves-SUSY gap" 'wittenT3RegulatorPreservesSUSY' PhysicsLogic/QFT/Supersymmetry/WittenIndex.lean PhysicsLogic/Papers/WittenConstraints.lean
check_has_matches "Witten obstruction exposes regulated-spectrum gap" 'wittenT3SpectrumDiscrete' PhysicsLogic/QFT/Supersymmetry/WittenIndex.lean PhysicsLogic/Papers/WittenConstraints.lean
check_has_matches "Witten obstruction exposes continuum-limit gap" 'wittenContinuumLimitFromIntegerBetaIndependent' PhysicsLogic/QFT/Supersymmetry/WittenIndex.lean PhysicsLogic/Papers/WittenConstraints.lean
check_has_matches "Witten benchmark has faithfulness ledger entries" 'def\s+.*FaithfulnessLedger\s*:\s*FaithfulnessLedger\b' PhysicsLogic/Papers/WittenConstraints.lean
check_has_matches "Weinberg-Witten benchmark has faithfulness ledger entry" 'def\s+.*FaithfulnessLedger\s*:\s*FaithfulnessLedger\b' PhysicsLogic/Papers/WeinbergWitten.lean
check_has_matches "Weinberg-Witten current branch has vector-rotation bridge" 'CurrentRotationNoGoBridge' PhysicsLogic/QFT/Smatrix/WeinbergWitten.lean PhysicsLogic/Papers/WeinbergWitten.lean
check_has_matches "Weinberg-Witten current branch has derived rotation sibling" 'current_branch_helicity_bound_from_rotation_bridge' PhysicsLogic/Papers/WeinbergWitten.lean
check_has_matches "Weinberg-Witten tensor mode uses component selector data" \
  'structure\s+RankTwoComponentSelector\b' \
  PhysicsLogic/QFT/Smatrix/WeinbergWitten.lean
check_has_matches "Weinberg-Witten current mode uses component selector data" \
  'structure\s+VectorComponentSelector\b' \
  PhysicsLogic/QFT/Smatrix/WeinbergWitten.lean
check_no_matches "Weinberg-Witten tensor mode is not raw indicator literal" \
  'fun μ ν => if μ = 0 then if ν = 0 then 1 else 0 else 0' \
  PhysicsLogic/QFT/Smatrix/WeinbergWitten.lean
check_no_matches "Weinberg-Witten current mode is not raw indicator literal" \
  'fun μ => if μ = 0 then 1 else 0' \
  PhysicsLogic/QFT/Smatrix/WeinbergWitten.lean
check_no_matches "Weinberg-Witten has no standalone rotation-weight arithmetic lemmas" \
  'lemma\s+(TensorRotationWeight\.abs_toReal_le_two|VectorRotationWeight\.abs_toReal_le_one)\b' \
  PhysicsLogic/QFT/Smatrix/WeinbergWitten.lean
check_has_matches "Bell finite CHSH library theorem exists" 'theorem\s+bell_theorem\b' PhysicsLogic/QuantumInformation/BellCHSH.lean
check_has_matches "QuantumInformation imports BellCHSH library" 'import\s+PhysicsLogic\.QuantumInformation\.BellCHSH' PhysicsLogic/QuantumInformation.lean
check_has_matches "Bell benchmark delegates to BellCHSH library theorem" 'QuantumInformation\.BellCHSH\.bell_theorem' PhysicsLogic/Papers/Bell.lean
check_no_matches "Bell benchmark does not redefine finite CHSH core structures" '^\s*(inductive\s+Outcome|structure\s+(HiddenVariableDistribution|LocalOutcomeFunctions|LHVT))\b' PhysicsLogic/Papers/Bell.lean
check_has_matches "Bell benchmark has finite-CHSH faithfulness ledger" 'def\s+finiteCHSHFaithfulnessLedger\s*:\s*FaithfulnessLedger\b' PhysicsLogic/Papers/Bell.lean
check_has_matches "Bell finite-CHSH ledger cites QuantumInformation theorem" 'libraryTheorem\s*:=\s*`PhysicsLogic\.QuantumInformation\.BellCHSH\.bell_theorem' PhysicsLogic/Papers/Bell.lean
check_has_matches "QuantumInformation has concrete Pauli X operator" \
  'def\s+pauliX\b' PhysicsLogic/QuantumInformation/Channels.lean
check_has_matches "QuantumInformation proves Pauli X involution" \
  'theorem\s+pauliX_involutive\b' PhysicsLogic/QuantumInformation/Channels.lean
check_has_matches "QuantumInformation proves Pauli Z involution" \
  'theorem\s+pauliZ_involutive\b' PhysicsLogic/QuantumInformation/Channels.lean
check_has_matches "QuantumInformation proves X/Z anticommutation" \
  'theorem\s+pauliX_pauliZ_anticommute\b' PhysicsLogic/QuantumInformation/Channels.lean
check_has_matches "QuantumInformation has finite Bell density matrix" \
  'def\s+bellPhiPlusKernel\b' PhysicsLogic/QuantumInformation/PartialTrace.lean
check_has_matches "QuantumInformation computes Bell partial trace over second qubit" \
  'theorem\s+partialTraceSecond_bellPhiPlus_eq_maximallyMixed\b' \
  PhysicsLogic/QuantumInformation/PartialTrace.lean
check_has_matches "QuantumInformation computes Bell reduced-state entropy" \
  'theorem\s+bellPhiPlus_partialTraceSecond_entropy_eq_log_two\b' \
  PhysicsLogic/QuantumInformation/Entropy.lean
check_has_matches "QuantumInformation has computational projector kernels" \
  'def\s+computationalProjectorKernel\b' PhysicsLogic/QuantumInformation/Correlations.lean
check_has_matches "QuantumInformation computes projector-kernel overlap" \
  'theorem\s+computationalProjectorKernel_overlap_eq_ite\b' \
  PhysicsLogic/QuantumInformation/Correlations.lean
check_has_matches "QuantumInformation computes orthogonal projector fidelity" \
  'theorem\s+computationalProjectorKernel_zero_one_fidelity\b' \
  PhysicsLogic/QuantumInformation/Correlations.lean
check_has_matches "QuantumInformation computes orthogonal projector trace distance" \
  'theorem\s+computationalProjectorKernel_zero_one_traceDistance\b' \
  PhysicsLogic/QuantumInformation/Correlations.lean
check_has_matches "QuantumInformation has finite product projector kernel" \
  'def\s+productProjectorKernel\b' PhysicsLogic/QuantumInformation/Entanglement.lean
check_has_matches "QuantumInformation product projector reduces to left factor" \
  'theorem\s+partialTraceSecond_productProjectorKernel_eq_left\b' \
  PhysicsLogic/QuantumInformation/Entanglement.lean
check_has_matches "QuantumInformation product projector reduces to right factor" \
  'theorem\s+partialTraceFirst_productProjectorKernel_eq_right\b' \
  PhysicsLogic/QuantumInformation/Entanglement.lean
check_has_matches "QuantumInformation has finite Pauli-X kernel channel" \
  'def\s+qubitKernelPauliXConjugation\b' PhysicsLogic/QuantumInformation/Channels.lean
check_has_matches "QuantumInformation Pauli-X kernel channel swaps projector zero" \
  'theorem\s+qubitKernelPauliXConjugation_projector_zero\b' \
  PhysicsLogic/QuantumInformation/Channels.lean
check_has_matches "QuantumInformation Pauli-X kernel channel is involutive" \
  'theorem\s+qubitKernelPauliXConjugation_involutive\b' \
  PhysicsLogic/QuantumInformation/Channels.lean
check_has_matches "QuantumInformation has finite dephasing kernel channel" \
  'def\s+qubitKernelDephase\b' PhysicsLogic/QuantumInformation/Channels.lean
check_has_matches "QuantumInformation dephases coherent kernel to mixed kernel" \
  'theorem\s+qubitKernelDephase_balancedCoherent_eq_maximallyMixed\b' \
  PhysicsLogic/QuantumInformation/Channels.lean
check_has_matches "QuantumInformation finite dephasing preserves trace" \
  'theorem\s+qubitKernelDephase_trace_preserving\b' \
  PhysicsLogic/QuantumInformation/Channels.lean
check_has_matches "QuantumInformation finite dephasing is idempotent" \
  'theorem\s+qubitKernelDephase_idempotent\b' \
  PhysicsLogic/QuantumInformation/Channels.lean
check_has_matches "QuantumInformation derives qubit no-cloning cross terms" \
  'theorem\s+qubitTensor_standardBasis_superposition_cross_terms\b' \
  PhysicsLogic/QuantumInformation/InformationTheorems.lean
check_has_matches "QuantumInformation derives no-deleting from overlap obstruction" \
  'theorem\s+no_universal_deleter_from_overlap\b' \
  PhysicsLogic/QuantumInformation/InformationTheorems.lean
check_no_matches "QuantumInformation has no no-cloning/no-deleting support-token wrappers" \
  'no_cloning_via_assumption|no_deleting_via_assumption|AssumptionId\.qiNoCloning|AssumptionId\.qiNoDeleting' \
  PhysicsLogic/QuantumInformation/InformationTheorems.lean
check_has_matches "QuantumInformation has Holevo theorem-data boundary" \
  'structure\s+HolevoBoundedIdentityChannel\b' \
  PhysicsLogic/QuantumInformation/Channels.lean
check_has_matches "QuantumInformation has Araki-Lieb theorem-data boundary" \
  'structure\s+ArakiLiebTheoremData\b' \
  PhysicsLogic/QuantumInformation/Entropy.lean
check_has_matches "QuantumInformation has Klein theorem-data boundary" \
  'structure\s+KleinInequalityTheoremData\b' \
  PhysicsLogic/QuantumInformation/Entropy.lean
check_has_matches "QuantumInformation has strong-subadditivity theorem-data boundary" \
  'structure\s+StrongSubadditivityTheoremData\b' \
  PhysicsLogic/QuantumInformation/InformationTheorems.lean
check_has_matches "QuantumInformation has no-broadcasting theorem-data boundary" \
  'structure\s+NoBroadcastingTheoremData\b' \
  PhysicsLogic/QuantumInformation/InformationTheorems.lean
check_has_matches "QuantumInformation has separable-discord witness boundary" \
  'structure\s+SeparableDiscordWitness\b' \
  PhysicsLogic/QuantumInformation/Entanglement.lean
check_no_matches "QuantumInformation imported-theorem boundaries have no support-token wrappers" \
  'holevo_bound_via_assumption|araki_lieb_via_assumption|klein_inequality_via_assumption|strong_subadditivity_via_assumption|no_broadcasting_via_assumption|separable_discord_nonzero_via_assumption|PhysicsAssumption|MathSupportAssumption|AssumptionId\.(holevoBound|qiArakiLieb|qiKleinInequality|qiStrongSubadditivity|qiNoBroadcasting|qiSeparableDiscordNonzero)|_via_assumption' \
  PhysicsLogic/QuantumInformation/Channels.lean PhysicsLogic/QuantumInformation/Entropy.lean PhysicsLogic/QuantumInformation/InformationTheorems.lean PhysicsLogic/QuantumInformation/Entanglement.lean
check_has_matches "Quantum derives pure density self-adjointness" \
  'theorem\s+pureToDensityOp_self_adjoint\b' PhysicsLogic/Quantum/Operators.lean
check_has_matches "Quantum derives pure density positivity" \
  'theorem\s+pureToDensityOp_positive\b' PhysicsLogic/Quantum/Operators.lean
check_no_matches "Quantum pure density construction has no support-token bundle" \
  'quantumPureToDensityAxioms|PureToDensityAssumptions|MathSupportAssumption\s+AssumptionId\.quantumPureToDensityAxioms' \
  PhysicsLogic/Quantum PhysicsLogic/QuantumInformation PhysicsLogic/Papers/Bell.lean --glob '*.lean'
check_has_matches "Quantum derives real expectation values from Hermiticity" \
  'theorem\s+expectation_im_zero\b' PhysicsLogic/Quantum/Measurement.lean
check_has_matches "Quantum derives directional Pauli observable obligations" \
  'theorem\s+pauliDirectionAssumptions_derived\b' PhysicsLogic/Quantum/Measurement.lean
check_no_matches "Quantum measurement has no Pauli/expectation assumption-discharge helpers" \
  'expectation_real_via_assumption|singlet_pauli_correlation_via_assumption|Assumption-discharge|quantumPauliDirectionObservable' \
  PhysicsLogic/Quantum/Measurement.lean
check_has_matches "Bell singlet bridge uses source-claim boundary" \
  'SourceClaimFor\s+PhysicsLogic\.AssumptionId\.quantumSingletPauliCorrelation' \
  PhysicsLogic/Papers/Bell.lean
check_no_matches "Bell benchmark does not require Pauli-direction support tokens" \
  'quantumPauliDirectionObservable|singlet_pauli_correlation_via_assumption' \
  PhysicsLogic/Papers/Bell.lean
check_has_matches "StandardModel anomaly coefficients sum over Weyl multiplets" \
  'def\s+anomalyContributionSum\b' \
  PhysicsLogic/ParticlePhysics/StandardModel.lean
check_no_matches "StandardModel anomalies are not raw hypercharge-record formulas" \
  'def\s+(su3SquaredU1Anomaly|su2SquaredU1Anomaly|gravitationalU1Anomaly|u1CubedAnomaly)\s+\(Y\s*:\s*OneGenerationHypercharges\)' \
  PhysicsLogic/ParticlePhysics/StandardModel.lean
check_has_matches "StandardModel derives SU3 anomaly cancellation from multiplet sum" \
  'su3SquaredU1Anomaly oneGenerationMultiplets = 0' \
  PhysicsLogic/ParticlePhysics/StandardModel.lean
check_no_matches "StandardModel Higgs hypercharge is not a raw literal" \
  'def\s+higgsHypercharge\s*:\s*Hypercharge\s*:=\s*1\s*/\s*2' \
  PhysicsLogic/ParticlePhysics/StandardModel.lean
check_has_matches "StandardModel derives Higgs hypercharge from Yukawa neutrality" \
  'def\s+higgsHypercharge\s+\(Y\s*:\s*OneGenerationHypercharges\)' \
  PhysicsLogic/ParticlePhysics/StandardModel.lean
check_has_matches "StandardModel proves up Yukawa hypercharge cancellation" \
  'theorem\s+minimal_upYukawaHyperchargeSum_cancel\b' \
  PhysicsLogic/ParticlePhysics/StandardModel.lean
check_no_matches "GR has no Schwarzschild literal result definitions" \
  'def\s+(schwarzschildRadius|schwarzschildHorizonArea|schwarzschildPhotonSphereRadius|schwarzschildISCORadius)\b' \
  PhysicsLogic/GeneralRelativity/Schwarzschild.lean
check_has_matches "GR derives Schwarzschild lapse zero from coordinate formula" \
  'theorem\s+schwarzschildLapseFactor_vanishes_at_twice_gravitationalLength\b' \
  PhysicsLogic/GeneralRelativity/Schwarzschild.lean
check_has_matches "GR computes explicit Schwarzschild horizon axis point" \
  'def\s+schwarzschildAxisPointAtTwiceGravLength\b' \
  PhysicsLogic/GeneralRelativity/Schwarzschild.lean
check_has_matches "GR proves explicit Schwarzschild horizon point lies on lapse-zero set" \
  'theorem\s+schwarzschildAxisPointAtTwiceGravLength_mem\b' \
  PhysicsLogic/GeneralRelativity/Schwarzschild.lean
check_has_matches "GR derives Schwarzschild metric symmetry from diagonal tensor" \
  'theorem\s+schwarzschildMetricTensor_symmetric\b' \
  PhysicsLogic/GeneralRelativity/Schwarzschild.lean
check_has_matches "GR uses Schwarzschild chart data instead of global tensor promotion" \
  'structure\s+SchwarzschildMetricChartData\b' \
  PhysicsLogic/GeneralRelativity/Schwarzschild.lean
check_no_matches "GR has no uninstantiated SchwarzschildTheory theorem record" \
  'structure\s+SchwarzschildTheory\b' \
  PhysicsLogic/GeneralRelativity/Schwarzschild.lean
check_has_matches "Schwarzschild example exposes only concrete horizon-axis witness" \
  'def\s+schwarzschildHorizonAxisWitness\b' \
  PhysicsLogic/Examples/SchwarzschildBlackHole.lean
check_no_matches "GR Schwarzschild chart has no global well-formedness support token" \
  'SchwarzschildMetricWellFormed|AssumptionId\.schwarzschildMetricWellFormed|_via_assumption' \
  PhysicsLogic/GeneralRelativity/Schwarzschild.lean PhysicsLogic/GeneralRelativity/Kerr.lean PhysicsLogic/GeneralRelativity/ReissnerNordstrom.lean
check_no_matches "GR Schwarzschild and Kerr no longer need raw PhysicsAssumption" \
  'PhysicsAssumption' \
  PhysicsLogic/GeneralRelativity/Schwarzschild.lean PhysicsLogic/GeneralRelativity/Kerr.lean
check_no_matches "GR Kerr has no uninstantiated theory/parameter theorem records" \
  'structure\s+(KerrEnergyExtraction|KerrSingularity|KerrTheory|KerrBlackHoleParams)\b|def\s+(Ergosphere|IsExtremalKerr)\b' \
  PhysicsLogic/GeneralRelativity/Kerr.lean
check_has_matches "GR Kerr derives extremal horizon coincidence" \
  'theorem\s+kerrHorizons_coincide_of_zero_discriminant\b' \
  PhysicsLogic/GeneralRelativity/Kerr.lean
check_has_matches "GR uses RN chart data instead of global tensor promotion" \
  'structure\s+ReissnerNordstromMetricChartData\b' \
  PhysicsLogic/GeneralRelativity/ReissnerNordstrom.lean
check_has_matches "GR derives RN metric tensor symmetry from diagonal tensor" \
  'theorem\s+reissnerNordstromMetricTensor_symmetric\b' \
  PhysicsLogic/GeneralRelativity/ReissnerNordstrom.lean
check_no_matches "GR RN chart has no global well-formedness support token" \
  'ReissnerNordstromMetricWellFormed|PhysicsAssumption|AssumptionId\.reissnerNordstromMetricWellFormed|_via_assumption' \
  PhysicsLogic/GeneralRelativity/ReissnerNordstrom.lean
check_no_matches "GR RN has no uninstantiated theory/parameter theorem records" \
  'structure\s+(RNSingularityTheory|RNTheory|RNBlackHoleParams)\b|def\s+IsExtremalRN\b' \
  PhysicsLogic/GeneralRelativity/ReissnerNordstrom.lean
check_has_matches "GR RN derives extremal horizon coincidence" \
  'theorem\s+rnHorizons_coincide_of_zero_discriminant\b' \
  PhysicsLogic/GeneralRelativity/ReissnerNordstrom.lean
check_has_matches "GR uses FLRW chart data instead of global tensor promotion" \
  'structure\s+FLRWMetricChartData\b' \
  PhysicsLogic/GeneralRelativity/Cosmology.lean
check_has_matches "GR derives FLRW metric tensor symmetry from diagonal tensor" \
  'theorem\s+flrwMetricTensor_symmetric\b' \
  PhysicsLogic/GeneralRelativity/Cosmology.lean
check_has_matches "GR derives critical-density flat Friedmann equation" \
  'theorem\s+criticalDensity_satisfies_flat_friedmann1_noLambda\b' \
  PhysicsLogic/GeneralRelativity/Cosmology.lean
check_no_matches "GR FLRW chart has no global well-formedness support token" \
  'FLRWMetricWellFormed|PhysicsAssumption|AssumptionId\.flrwMetricWellFormed|_via_assumption' \
  PhysicsLogic/GeneralRelativity/Cosmology.lean
check_no_matches "GR cosmology has no uninstantiated parameter/solution/observation theorem records" \
  'structure\s+(CosmologicalParameters|FLRWCosmology|CosmologicalSolutions|MaximalSymmetrySpacetimes|ObservationalCosmology)\b' \
  PhysicsLogic/GeneralRelativity/Cosmology.lean
check_has_matches "GR cosmology derives de Sitter Hubble parameter" \
  'theorem\s+hubbleParameter_deSitterScaleFactor\b' \
  PhysicsLogic/GeneralRelativity/Cosmology.lean
check_has_matches "GR cosmology derives redshift scale-factor ratio" \
  'theorem\s+cosmologicalRedshift_one_plus\b' \
  PhysicsLogic/GeneralRelativity/Cosmology.lean
check_has_matches "GR cosmology derives CMB temperature scaling value" \
  'theorem\s+cmbTemperatureFromScaleFactor_value\b' \
  PhysicsLogic/GeneralRelativity/Cosmology.lean
check_no_matches "GR Einstein equations have no field-bundle theory records" \
  'structure\s+(EFETheory|DifferentiatedEFEConservationData)\b|def\s+totalAction\b' \
  PhysicsLogic/GeneralRelativity/EinsteinEquations.lean
check_has_matches "GR derives vacuum EFE as zero-stress EFE" \
  'theorem\s+vacuumEFE_satisfiesEFE_zeroStress\b' \
  PhysicsLogic/GeneralRelativity/EinsteinEquations.lean
check_has_matches "GR derives stress conservation from differentiated EFE relation" \
  'theorem\s+stress_energy_conservation_from_efe\b' \
  PhysicsLogic/GeneralRelativity/EinsteinEquations.lean
check_no_matches "GR Bianchi conservation has no support-token wrapper" \
  'bianchi_implies_conservation_via_assumption|PhysicsAssumption|MathSupportAssumption|AssumptionId\.bianchiImpliesConservation|_via_assumption' \
  PhysicsLogic/GeneralRelativity/EinsteinEquations.lean
check_no_matches "GR black holes have no uninstantiated thermodynamics/singularity theorem records" \
  'structure\s+(BlackHoleThermodynamics|SingularityTheorems)\b' \
  PhysicsLogic/GeneralRelativity/BlackHoles.lean
check_has_matches "GR black-hole first law derives solved residual" \
  'theorem\s+firstLawSolvedVariation_residual_zero\b' \
  PhysicsLogic/GeneralRelativity/BlackHoles.lean
check_no_matches "GR singularities have no uninstantiated conjecture theorem records" \
  'structure\s+(GenericityCondition|CosmicCensorshipTheory|SingularityAnalysis|ConformalCompactification)\b' \
  PhysicsLogic/GeneralRelativity/Singularities.lean
check_has_matches "GR singularities derive inverse-radius blow-up" \
  'theorem\s+inverseRadiusInvariant_blowsUpAtOrigin\b' \
  PhysicsLogic/GeneralRelativity/Singularities.lean
check_no_matches "GR gravitational waves have no fake global perturbation metric packages" \
  'structure\s+(PerturbedMetric|MinkowskiPerturbationMetricData)\b|def\s+metricPerturbation\b' \
  PhysicsLogic/GeneralRelativity/GravitationalWaves.lean
check_has_matches "GR derives linearized perturbation metric symmetry" \
  'theorem\s+linearizedMetricTensor_symmetric\b' \
  PhysicsLogic/GeneralRelativity/GravitationalWaves.lean
check_has_matches "GR derives plus polarization tensor symmetry" \
  'theorem\s+plusPolarizationTensor_symmetric\b' \
  PhysicsLogic/GeneralRelativity/GravitationalWaves.lean
check_has_matches "GR derives cross polarization tensor symmetry" \
  'theorem\s+crossPolarizationTensor_symmetric\b' \
  PhysicsLogic/GeneralRelativity/GravitationalWaves.lean
check_no_matches "GR gravitational waves have no perturbation support-token metric constructor" \
  'PhysicsAssumption|AssumptionId\.metricPerturbationWellFormed|_via_assumption' \
  PhysicsLogic/GeneralRelativity/GravitationalWaves.lean
check_no_matches "GR metric perturbation support id is retired" \
  'metricPerturbationWellFormed|MinkowskiPerturbationMetricData' \
  PhysicsLogic/Assumptions.lean ASSUMPTIONS.md PhysicsLogicTest.lean
check_no_matches "GR gravitational waves have no uninstantiated theory/source/detection records" \
  'structure\s+(GWTheory|GWSources|GWDetection)\b' \
  PhysicsLogic/GeneralRelativity/GravitationalWaves.lean
check_has_matches "GR gravitational waves derive chirp mass positivity" \
  'theorem\s+binaryChirpMass_pos\b' \
  PhysicsLogic/GeneralRelativity/GravitationalWaves.lean
check_has_matches "GR gravitational waves derive plus detector response amplitude" \
  'theorem\s+detectorTensorResponse_plusPolarization\b' \
  PhysicsLogic/GeneralRelativity/GravitationalWaves.lean
check_has_matches "GR gravitational waves derive cross detector response amplitude" \
  'theorem\s+detectorTensorResponse_crossPolarization\b' \
  PhysicsLogic/GeneralRelativity/GravitationalWaves.lean
check_has_matches "GR derives perfect-fluid stress quadratic contraction" \
  'theorem\s+perfectFluidStressEnergy_quadratic\b' \
  PhysicsLogic/GeneralRelativity/EnergyConditions.lean
check_has_matches "GR derives perfect-fluid NEC from rho-plus-pressure" \
  'theorem\s+perfectFluid_satisfies_nullEnergyCondition\b' \
  PhysicsLogic/GeneralRelativity/EnergyConditions.lean
check_no_matches "GR perfect-fluid energy conditions have no theorem-record data bundle" \
  'structure\s+PerfectFluidEnergyConditionData\b|theorem\s+perfectFluid_satisfies_energyConditions\b' \
  PhysicsLogic/GeneralRelativity/EnergyConditions.lean
check_has_matches "GR computes Minkowski rest-fluid stress contraction" \
  'theorem\s+minkowskiRestPerfectFluid_stressQuadratic\b' \
  PhysicsLogic/GeneralRelativity/EnergyConditions.lean
check_has_matches "GR derives Minkowski rest-fluid WEC" \
  'theorem\s+minkowskiRestPerfectFluid_satisfies_weakEnergyCondition\b' \
  PhysicsLogic/GeneralRelativity/EnergyConditions.lean
check_has_matches "GR derives Minkowski rest-fluid NEC" \
  'theorem\s+minkowskiRestPerfectFluid_satisfies_nullEnergyCondition\b' \
  PhysicsLogic/GeneralRelativity/EnergyConditions.lean
check_no_matches "GR perfect-fluid energy conditions have no support-token wrapper" \
  'perfect_fluid_satisfies_energy_conditions_via_assumption|PhysicsAssumption|MathSupportAssumption|AssumptionId\.perfectFluidEnergyConditions|_via_assumption' \
  PhysicsLogic/GeneralRelativity/EnergyConditions.lean
check_has_matches "SpaceTime derives conformal lightlike preservation" \
  'theorem\s+conformal_preserves_lightlike\b' \
  PhysicsLogic/SpaceTime/Conformal.lean
check_has_matches "SpaceTime derives conformal causal-structure preservation" \
  'theorem\s+conformal_preserves_causal_structure\b' \
  PhysicsLogic/SpaceTime/Conformal.lean
check_no_matches "SpaceTime conformal preservation has no assumption-discharge helpers" \
  '_via_assumption|Assumption-discharge' \
  PhysicsLogic/SpaceTime/Conformal.lean
check_has_matches "SpaceTime derives Lorentz boost metric preservation" \
  'theorem\s+lorentzBoostMatrix_preserves_minkowski\b' \
  PhysicsLogic/SpaceTime/Minkowski.lean
check_has_matches "SpaceTime derives spatial rotation metric preservation" \
  'theorem\s+spatialRotationMatrix_preserves_minkowski\b' \
  PhysicsLogic/SpaceTime/Minkowski.lean
check_no_matches "SpaceTime Minkowski transforms have no assumption-discharge helpers" \
  'lorentzBoostPreservesMetric|spatialRotationPreservesMetric|MathSupportAssumption|PhysicsAssumption|Assumption-discharge|_via_assumption' \
  PhysicsLogic/SpaceTime/Minkowski.lean
check_has_matches "Symmetries derives Lorentz inverse metric preservation" \
  'theorem\s+lorentzInverse_preserves_metric\b' \
  PhysicsLogic/Symmetries/Lorentz.lean
check_has_matches "Symmetries derives Lorentz inverse cancellation" \
  'theorem\s+lorentz_inv_mul_cancel\b' \
  PhysicsLogic/Symmetries/Lorentz.lean
check_has_matches "Symmetries derives Poincare inverse cancellation" \
  'theorem\s+poincare_inv_mul_cancel\b' \
  PhysicsLogic/Symmetries/Poincare.lean
check_no_matches "Symmetries Lorentz/Poincare groups have no support-token group constructors" \
  'lorentzInversePreservesMetric|lorentzGroupInvMulCancel|poincareGroupInvMulCancel|MathSupportAssumption|Assumption-discharge|_via_assumption' \
  PhysicsLogic/Symmetries/Lorentz.lean PhysicsLogic/Symmetries/Poincare.lean
check_has_matches "BRST exact implies closed is derived from nilpotency" \
  'theorem\s+exact_implies_closed\b' \
  PhysicsLogic/QFT/BV/BRST.lean
check_no_matches "BRST exact closure has no support-token wrapper" \
  'exact_implies_closed_via_assumption|MathSupportAssumption\s+AssumptionId\.brstExactImpliesClosed|AssumptionId\.brstExactImpliesClosed' \
  PhysicsLogic/QFT/BV/BRST.lean
check_has_matches "BRST gauge-fixed action uses functional addition substrate" \
  'def\s+addFieldFunctional\b' \
  PhysicsLogic/QFT/BV/BRST.lean
check_has_matches "BRST derives gauge-fixed action invariance" \
  'theorem\s+gauge_fixed_brst_invariant\b' \
  PhysicsLogic/QFT/BV/BRST.lean
check_no_matches "BRST gauge-fixed invariance has no support-token wrapper" \
  'gauge_fixed_brst_invariant_via_assumption|PhysicsAssumption\s+AssumptionId\.brstGaugeFixedInvariant|AssumptionId\.brstGaugeFixedInvariant' \
  PhysicsLogic/QFT/BV/BRST.lean
check_has_matches "BRST derives gauge-fixing difference exactness" \
  'theorem\s+gauge_fixing_difference_exact\b' \
  PhysicsLogic/QFT/BV/BRST.lean
check_no_matches "BRST gauge-fixing difference has no support-token wrapper" \
  'gauge_fixing_difference_exact_via_assumption|PhysicsAssumption\s+AssumptionId\.brstGaugeFixingDifferenceExact|AssumptionId\.brstGaugeFixingDifferenceExact' \
  PhysicsLogic/QFT/BV/BRST.lean
check_has_matches "BV exposes square-zero differential predicate" \
  'def\s+BVDifferentialSquareZero\b' \
  PhysicsLogic/QFT/BV/BatalinVilkovisky.lean
check_has_matches "BV higher iterates are derived from square-zero differential" \
  'theorem\s+bvDifferentialN_zero_of_nilpotent\b' \
  PhysicsLogic/QFT/BV/BatalinVilkovisky.lean
check_has_matches "BV exact implies closed is derived from square-zero differential" \
  'theorem\s+bvExact_implies_bvClosed_of_nilpotent\b' \
  PhysicsLogic/QFT/BV/BatalinVilkovisky.lean
check_no_matches "BV nilpotency layer has no support-token nilpotency wrappers" \
  'bv_differential_nilpotent_via_assumption|bvDifferentialN_zero_via_assumption|MathSupportAssumption\s+AssumptionId\.(bvDifferentialNilpotent|bvDifferentialNZero)' \
  PhysicsLogic/QFT/BV/BatalinVilkovisky.lean
check_has_matches "BV gauge fixing uses explicit homotopy frontier" \
  'structure\s+BVGaugeFixingHomotopy\b' \
  PhysicsLogic/QFT/BV/BatalinVilkovisky.lean
check_has_matches "BV names Stokes gauge-independence as an open derivation frontier" \
  'def\s+BVStokesGaugeIndependenceFrontier\b' \
  PhysicsLogic/QFT/BV/BatalinVilkovisky.lean
check_has_matches "BV derives FP regularity from constant nonzero Jacobian data" \
  'theorem\s+constantFaddeevPopovGaugeSlice_regular\b' \
  PhysicsLogic/QFT/BV/BatalinVilkovisky.lean
check_has_matches "BV derives quotient normalization inverse" \
  'theorem\s+GaugeOrbitQuotientPathIntegral\.quotientNormalizationFactor_eq_inv\b' \
  PhysicsLogic/QFT/BV/BatalinVilkovisky.lean
check_no_matches "BV Appendix-C has no support-token assumption discharges" \
  '_via_assumption|PhysicsAssumption|AssumptionId\.(bvGaugeIndependence|bvFaddeevPopovGaugeSliceRegular|bvMasterEquationClosureHierarchy|bvGaugeFixingFermionRecoversBrst|bvWilsonianMasterEquationPreserved)|theorem\s+(bv_master_equation_expansion|bv_gauge_fixing_from_fermion|bv_wilsonian_master_preservation)\b' \
  PhysicsLogic/QFT/BV/BatalinVilkovisky.lean
check_has_matches "PathIntegral nonperturbative keeps discretized convergence target" \
  'def\s+DiscretizedPathIntegralConverges\b' \
  PhysicsLogic/QFT/PathIntegral/Nonperturbative.lean
check_has_matches "PathIntegral nonperturbative keeps Borel package target" \
  'def\s+BorelResummationPackage\b' \
  PhysicsLogic/QFT/PathIntegral/Nonperturbative.lean
check_no_matches "PathIntegral nonperturbative has no support-token package builders" \
  'PhysicsAssumption|MathSupportAssumption|AssumptionId\.pathIntegral|_via_assumption|theorem\s+(discretized_phase_space_path_integral_package|instanton_saddle_package|witten_index_topological_invariance|borel_resummation_package|lefschetz_thimble_decomposition)\b' \
  PhysicsLogic/QFT/PathIntegral/Nonperturbative.lean
check_has_matches "ClassicalFieldTheory defines affine Maxwell potentials" \
  'structure\s+AffineEMPotential\b' \
  PhysicsLogic/ClassicalFieldTheory/Electromagnetic.lean
check_has_matches "ClassicalFieldTheory derives affine Maxwell gauge invariance" \
  'theorem\s+fieldStrength_gaugeTransform\b' \
  PhysicsLogic/ClassicalFieldTheory/Electromagnetic.lean
check_has_matches "Maxwell U1 example computes electric field strength" \
  'theorem\s+constantElectricX_fieldStrength_time_x\b' \
  PhysicsLogic/Examples/MaxwellU1.lean
check_has_matches "ClassicalFieldTheory defines affine Maxwell Lagrangian density" \
  'def\s+maxwellLagrangianDensity\b' \
  PhysicsLogic/ClassicalFieldTheory/Electromagnetic.lean
check_has_matches "ClassicalFieldTheory defines affine Maxwell stress-energy tensor" \
  'def\s+stressEnergyTensor\b' \
  PhysicsLogic/ClassicalFieldTheory/Electromagnetic.lean
check_has_matches "ClassicalFieldTheory proves affine Maxwell stress-energy gauge invariance" \
  'theorem\s+stressEnergyTensor_gaugeTransform\b' \
  PhysicsLogic/ClassicalFieldTheory/Electromagnetic.lean
check_has_matches "ClassicalFieldTheory derives affine Maxwell stress-energy symmetry" \
  'theorem\s+stressEnergyTensor_symm\b' \
  PhysicsLogic/ClassicalFieldTheory/Electromagnetic.lean
check_has_matches "ClassicalFieldTheory derives affine Maxwell stress-energy tracelessness" \
  'theorem\s+stressEnergyTrace_zero\b' \
  PhysicsLogic/ClassicalFieldTheory/Electromagnetic.lean
check_has_matches "Maxwell U1 example computes magnetic field strength" \
  'theorem\s+constantMagneticZ_fieldStrength_xy_yx\b' \
  PhysicsLogic/Examples/MaxwellU1.lean
check_has_matches "Maxwell U1 magnetic observable is gauge invariant" \
  'theorem\s+constantMagneticZ_lagrangianQuantity_gaugeInvariant\b' \
  PhysicsLogic/Examples/MaxwellU1.lean
check_has_matches "Maxwell U1 example computes combined electric and magnetic components" \
  'theorem\s+constantElectricXMagneticZ_fieldStrength_components\b' \
  PhysicsLogic/Examples/MaxwellU1.lean
check_has_matches "Maxwell U1 combined observable is gauge invariant" \
  'theorem\s+constantElectricXMagneticZ_lagrangianQuantity_gaugeInvariant\b' \
  PhysicsLogic/Examples/MaxwellU1.lean
check_has_matches "Maxwell U1 energy density observable is gauge invariant" \
  'theorem\s+constantElectricXMagneticZ_energyDensity_gaugeInvariant\b' \
  PhysicsLogic/Examples/MaxwellU1.lean
check_no_matches "Maxwell U1 exports no theorem-shaped arithmetic on definitions" \
  '(theorem|lemma)\s+(constantElectricX_fieldStrengthContraction|constantElectricX_maxwellLagrangianDensity|constantElectricX_contractionQuantity_value|constantElectricX_lagrangianQuantity_value|constantMagneticZ_fieldStrengthContraction|constantMagneticZ_maxwellLagrangianDensity|constantElectricXMagneticZ_fieldStrengthContraction|constantElectricXMagneticZ_maxwellLagrangianDensity|constantElectricXMagneticZ_energyDensity|constantElectricXMagneticZ_energyDensity_nonnegative)\b' \
  PhysicsLogic/Examples/MaxwellU1.lean
check_has_matches "Maxwell U1 example computes off-diagonal stress-energy component" \
  'theorem\s+constantElectricXMagneticZ_stressEnergy_time_y\b' \
  PhysicsLogic/Examples/MaxwellU1.lean
check_has_matches "ClassicalFieldTheory defines affine gauge-invariant quantities" \
  'structure\s+AffineGaugeInvariantQuantity\b' \
  PhysicsLogic/ClassicalFieldTheory/Electromagnetic.lean
check_has_matches "ClassicalFieldTheory proves affine Lagrangian gauge invariance" \
  'theorem\s+maxwellLagrangianDensity_gaugeTransform\b' \
  PhysicsLogic/ClassicalFieldTheory/Electromagnetic.lean
check_has_matches "ClassicalFieldTheory exposes field-strength component observable" \
  'def\s+fieldStrengthComponentQuantity\b' \
  PhysicsLogic/ClassicalFieldTheory/Electromagnetic.lean
check_has_matches "ClassicalFieldTheory exposes Maxwell Lagrangian observable" \
  'def\s+maxwellLagrangianDensityQuantity\b' \
  PhysicsLogic/ClassicalFieldTheory/Electromagnetic.lean
check_has_matches "Maxwell U1 example proves Lagrangian observable gauge invariance" \
  'theorem\s+constantElectricX_lagrangianQuantity_gaugeInvariant\b' \
  PhysicsLogic/Examples/MaxwellU1.lean
check_has_matches "ClassicalFieldTheory derives affine source-free Maxwell equation" \
  'theorem\s+sourceFreeMaxwell_of_affine\b' \
  PhysicsLogic/ClassicalFieldTheory/Electromagnetic.lean
check_has_matches "Philosophy exposes typed framework realization" \
  'structure\s+FrameworkRealization\b' \
  PhysicsLogic/Philosophy/Framework.lean
check_has_matches "Philosophy exposes typed IsFrameworkInstance relation" \
  'def\s+IsFrameworkInstance\b' \
  PhysicsLogic/Philosophy/Framework.lean
check_has_matches "ClassicalFieldTheory packages affine Maxwell validity from equations and gauge invariance" \
  'structure\s+AffineMaxwellTheory\b' \
  PhysicsLogic/ClassicalFieldTheory/Electromagnetic.lean
check_has_matches "Affine Maxwell has canonical framework catalog id" \
  'def\s+classical_u1_maxwell_affine\b' \
  PhysicsLogic/PaperLogic/Catalog/Frameworks.lean
check_has_matches "Maxwell U1 example realizes affine Maxwell framework" \
  'def\s+constantElectricXFrameworkRealization\b' \
  PhysicsLogic/Examples/MaxwellU1.lean
check_has_matches "Maxwell U1 example exposes framework-instance evidence" \
  'def\s+constantElectricXIsFrameworkInstance\b' \
  PhysicsLogic/Examples/MaxwellU1.lean
check_has_matches "Vector-like gauge theory has positive Euclidean weight theorem" \
  'theorem\s+PositiveEuclideanWeight\.totalWeight_pos\b' \
  PhysicsLogic/QFT/GaugeTheory/VectorLike.lean
check_has_matches "Vector-like gauge theory has concrete trivial fermion pair" \
  'def\s+trivialVectorLikeFermionPair\b' \
  PhysicsLogic/QFT/GaugeTheory/VectorLike.lean
check_no_matches "VafaWitten setup has no unused rp_massive field" \
  '\brp_massive\b' \
  PhysicsLogic/Papers/VafaWitten.lean
check_has_matches "QuantumInformation has Page entropy snapshot" \
  'structure\s+PageEntropySnapshot\b' \
  PhysicsLogic/QuantumInformation/InformationTheorems.lean
check_has_matches "AMPS exposes black-hole Page entropy snapshot" \
  'def\s+BlackHole\.toPageEntropySnapshot\b' \
  PhysicsLogic/Papers/AMPS.lean
check_no_matches "AMPS has no Page-snapshot oldness equivalence wrapper" \
  'theorem\s+BlackHole\.(is_old_of_radiated_ge_half|is_old_iff_pageSnapshot_pastPageTime)\b' \
  PhysicsLogic/Papers/AMPS.lean
check_no_matches "AMPS exports no theorem-shaped entropy formula arithmetic" \
  'theorem\s+(eft_maximal_LA_entanglement|eft_no_EL_correlation|page_theorem_mutual_info_positive|amps_mutual_info_contradiction|eft_implies_equivalence|conditional_entropy_equals_S_L)\b' \
  PhysicsLogic/Papers/AMPS.lean
check_no_matches "AMPS reader no longer blocks on derived oldness" \
  '`AMPS\.BlackHole\.is_old\b' \
  PhysicsLogic/Papers/AMPS.lean
check_no_matches "AMPS reader blockers use existing setup fields" \
  'AMPSSetup\.eft_no_correlation\b' \
  PhysicsLogic/Papers/AMPS.lean
check_no_matches "RG phi4 literal beta-function theatre file is removed" \
  'phi4OneLoop(Beta|Coefficient|ChannelMultiplicity|LogCounterterm)|scalarBubbleLogCoefficient\b' \
  PhysicsLogic PhysicsLogicTest.lean --glob '*.lean'
check_has_matches "Gell-Mann-Low one-loop beta uses monomial substrate" \
  'structure\s+CouplingMonomial\b' \
  PhysicsLogic/QFT/RG/GellMannLow.lean
check_has_matches "Gell-Mann-Low one-loop beta evaluates the monomial substrate" \
  '\(oneLoopMonomial β₀\)\.evaluate g' \
  PhysicsLogic/QFT/RG/GellMannLow.lean
check_has_matches "Gell-Mann-Low QCD beta uses Casimir data" \
  'structure\s+GaugeCasimirData\b' \
  PhysicsLogic/QFT/RG/GellMannLow.lean
check_has_matches "Gell-Mann-Low QCD beta0 uses one-loop Casimir formula" \
  'qcdOneLoopFormula\.evaluateOneLoop su3FundamentalCasimirs N_f' \
  PhysicsLogic/QFT/RG/GellMannLow.lean
check_no_matches "Gell-Mann-Low QCD beta0 is not a raw SU3 literal formula" \
  '11 \* 3 - 4 \* \(1 / 2 : ℝ\)' \
  PhysicsLogic/QFT/RG/GellMannLow.lean
check_has_matches "Wilsonian RG uses explicit power-law mode-integration data" \
  'structure\s+PowerLawModeIntegration\b' \
  PhysicsLogic/QFT/RG/WilsonianRG.lean
check_has_matches "Wilsonian RG derives irrelevant suppression from power-law data" \
  'theorem\s+irrelevant_suppression\b' \
  PhysicsLogic/QFT/RG/WilsonianRG.lean
check_no_matches "Wilsonian irrelevant suppression has no support-token wrapper" \
  'irrelevant_suppression_via_assumption|PhysicsAssumption|AssumptionId\.wilsonianIrrelevantSuppression|_via_assumption' \
  PhysicsLogic/QFT/RG/WilsonianRG.lean
check_has_matches "2D RG minimal models use unitary labels" \
  'structure\s+UnitaryMinimalModelLabel\b' \
  PhysicsLogic/QFT/RG/TwoDimensionalFlows.lean
check_has_matches "2D RG central charges use formula data" \
  'structure\s+MinimalModelCentralChargeFormula\b' \
  PhysicsLogic/QFT/RG/TwoDimensionalFlows.lean
check_has_matches "2D RG c-flow uses endpoint flow data" \
  'structure\s+LinearCFunctionFlow\b' \
  PhysicsLogic/QFT/RG/TwoDimensionalFlows.lean
check_has_matches "2D RG tricritical-to-Ising flow evaluates endpoint data" \
  'tricriticalIsingToIsingCFlowData\.evaluate t' \
  PhysicsLogic/QFT/RG/TwoDimensionalFlows.lean
check_no_matches "2D RG tricritical-to-Ising flow is not a raw literal interpolation" \
  '\(7 : ℝ\) / 10 - \(1 / 5\) \* t' \
  PhysicsLogic/QFT/RG/TwoDimensionalFlows.lean
check_no_matches "cTheorem no longer blocks on whole TwoDimensionalFlows lane" \
  '`PhysicsLogic\.QFT\.RG\.TwoDimensionalFlows\b' \
  PhysicsLogic/Papers/cTheorem.lean
check_no_matches "cTheorem reader blockers use existing setup field names" \
  'RGFlowSetup\.spectral_positivity\b' \
  PhysicsLogic/Papers/cTheorem.lean
check_has_matches "Free 2D boson example proves logarithmic IR unboundedness" \
  'theorem\s+masslessFreeBosonLogFluctuation_unbounded\b' \
  PhysicsLogic/Examples/Free2DBosonCFT.lean
check_has_matches "CFT free boson has Wick-data central-charge substrate" \
  'structure\s+FreeBosonStressTensorWickData\b' \
  PhysicsLogic/QFT/CFT/TwoDimensional/Examples.lean
check_has_matches "CFT free boson derives TT OPE central charge" \
  'theorem\s+free_boson_central_charge_from_tt_ope_coefficient\b' \
  PhysicsLogic/QFT/CFT/TwoDimensional/Examples.lean
check_no_matches "CFT free boson has no raw double-contraction result literal" \
  'def\s+freeBosonStressTensorDoubleContractionCoeff\s*:\s*CentralCharge\s*:=\s*2\s*\*' \
  PhysicsLogic/QFT/CFT/TwoDimensional/Examples.lean
check_has_matches "CFT Ising uses Kac table labels" \
  'def\s+isingKacLabel\b' \
  PhysicsLogic/QFT/CFT/TwoDimensional/Examples.lean
check_has_matches "CFT Ising derives central charge from minimal model formula" \
  'theorem\s+ising_central_charge_from_minimal_model\b' \
  PhysicsLogic/QFT/CFT/TwoDimensional/Examples.lean
check_has_matches "CFT Ising derives energy weight from Kac table" \
  'theorem\s+ising_energy_weight_from_kac_table\b' \
  PhysicsLogic/QFT/CFT/TwoDimensional/Examples.lean
check_no_matches "CFT Ising has no raw central-charge or weight result literals" \
  'def\s+ising_(central_charge|energy_weight|spin_weight)\s*:\s*(CentralCharge|ScalingDimension)\s*:=\s*(1\s*/\s*2|1\s*/\s*16)' \
  PhysicsLogic/QFT/CFT/TwoDimensional/Examples.lean
check_has_matches "CFT Basic packages OPE insertion channels" \
  'structure\s+OPEPairConfiguration\b' \
  PhysicsLogic/QFT/CFT/Basic.lean
check_has_matches "CFT Basic packages correlator insertion data" \
  'structure\s+CorrelationInsertionConfiguration\b' \
  PhysicsLogic/QFT/CFT/Basic.lean
check_no_matches "CFT Basic has no radial-OPE support-token helper" \
  'radial_quantization_ope_convergence_via_assumption|PhysicsAssumption|AssumptionId\.cftRadialQuantizationOpeConvergence' \
  PhysicsLogic/QFT/CFT/Basic.lean
check_has_matches "2D OPE uses primary-pair insertion data" \
  'structure\s+PrimaryPairInsertion2D\b' \
  PhysicsLogic/QFT/CFT/TwoDimensional/OPE.lean
check_has_matches "2D Virasoro Rocha-Caridi character depends on q" \
  'rochaCaridiCharacter\s+m\s+r\s+s\s+q\s*≠\s*0' \
  PhysicsLogic/QFT/CFT/TwoDimensional/Virasoro.lean
check_has_matches "2D conformal blocks use four-point insertion packages" \
  'structure\s+FourPointPrimaryInsertion2D\b' \
  PhysicsLogic/QFT/CFT/TwoDimensional/ConformalBlocks.lean
check_has_matches "2D modular invariance uses transformed-parameter data" \
  'structure\s+ModularTransformEvaluation\b' \
  PhysicsLogic/QFT/CFT/TwoDimensional/ModularInvariance.lean
check_has_matches "CFT bootstrap uses short-distance OPE channel data" \
  'structure\s+ShortDistanceOPEChannel\b' \
  PhysicsLogic/QFT/CFT/Bootstrap/BootstrapEquations.lean
check_has_matches "CFT crossing kernels use kinematics data" \
  'structure\s+CrossingKernelData\b' \
  PhysicsLogic/QFT/CFT/Bootstrap/CrossingSymmetry.lean
check_no_matches "CFT crossing symmetry has no cross-ratio support-token constructor" \
  'PhysicsAssumption|AssumptionId\.cftCrossRatiosPositiveFromPoints|via_assumption' \
  PhysicsLogic/QFT/CFT/Bootstrap/CrossingSymmetry.lean
check_no_matches "2D Virasoro core has no support-token discharge helpers" \
  'PhysicsAssumption|AssumptionId\.cft2d(StressTensorOPEDefinesVirasoro|WeylAnomalyPolyakovFunctional|ZamolodchikovRecurrenceValidity|CrossingAssociativity)|via_assumption' \
  PhysicsLogic/QFT/CFT/TwoDimensional/Virasoro.lean
check_no_matches "2D modular invariance core has no support-token discharge helpers" \
  'PhysicsAssumption|AssumptionId\.(cftTorusOnePointModularCovariance|riemannSurfaceModuliPlumbingCoordinates|cftHigherGenusPantsDecompositionConsistency)|via_assumption' \
  PhysicsLogic/QFT/CFT/TwoDimensional/ModularInvariance.lean

section "Euclidean matrix quantum mechanics gates"
check_no_matches "Euclidean MQM has no retired assumption-discharge packages" \
  'PhysicsAssumption|AssumptionId\.qftEuclideanMqm|_via_assumption|Assumption-discharge|MatrixCanonicalCommutationRelation|MatrixModelSingletReduction|COneFermiSeaProfile|CollectiveFieldTauPackage|CollectiveBornOneToTwoAmplitude|ReflectionHoleRelation|COneInstantonOneToNCorrection|LongStringRenormalizedEnergyRelation|LongStringIntegralEquationRelation' \
  PhysicsLogic/QFT/Euclidean/MatrixQuantumMechanics.lean
check_has_matches "Euclidean MQM derives inverted oscillator derivative" \
  'theorem\s+cOneInvertedHarmonicPotential_hasDerivAt\b' PhysicsLogic/QFT/Euclidean/MatrixQuantumMechanics.lean
check_has_matches "Euclidean MQM keeps Fermi density substrate" \
  'def\s+cOneFermiDensity\b' PhysicsLogic/QFT/Euclidean/MatrixQuantumMechanics.lean
check_has_matches "Euclidean MQM keeps Born amplitude substrate" \
  'def\s+collectiveBornOneToTwoAmplitude\b' PhysicsLogic/QFT/Euclidean/MatrixQuantumMechanics.lean
check_has_matches "Euclidean MQM keeps long-string renormalized-energy substrate" \
  'def\s+longStringRenormalizedEnergy\b' PhysicsLogic/QFT/Euclidean/MatrixQuantumMechanics.lean
check_no_matches "Euclidean MQM exports no theorem-shaped arithmetic on definitions" \
  '(theorem|lemma)\s+(matrixCanonicalCommutatorCoefficient_same_indices|matrixCanonicalCommutatorCoefficient_zero_of_mismatch|cOneFermiDensity_eq_groundDensity|collectiveBornOneToTwoAmplitude_symm|longStringRenormalizedEnergy_add_counterterm)\b' \
  PhysicsLogic/QFT/Euclidean/MatrixQuantumMechanics.lean
check_no_matches "Euclidean MQM retired assumption ids are absent" \
  'qftEuclideanMqm' PhysicsLogic/Assumptions.lean

section "Rejected definitional-theatre recurrence gates"
check_no_matches "critical trim: no AMPS Page-time wrapper theorems" \
  'theorem\s+(halfEvaporatedSnapshotPastPageTime|halfEvaporatedSnapshotRemainingEntropy|halfEvaporatedSnapshotRemainingEntropy_nonnegative|pageSnapshotPastPageTimeFromHalf|halfEvaporatedPageSnapshot_pastPageTime|halfEvaporatedPageSnapshot_remainingEntropy|halfEvaporatedBlackHole_is_old)\b' \
  PhysicsLogic PhysicsLogicTest.lean --glob '*.lean'
check_no_matches "critical trim: no finite reflection-pair Vafa wrappers" \
  'theorem\s+(reflectionPairWeightedExpectation_eq_zero_of_invariant_odd|reflectionPairOrderParameter_odd|reflectionPairOrderParameter_expectation_zero|finiteReflectionPairCondensate_reflection_odd|finite_reflection_pair_condensate_expectation_zero)\b' \
  PhysicsLogic PhysicsLogicTest.lean --glob '*.lean'
check_no_matches "critical trim: no Free2D CFT arithmetic wrapper theorems" \
  'theorem\s+(ttOPE_fourthPoleCoefficient|centralCharge_from_ttOPE|sqrtTwoVertex_holomorphicWeight_one|selfDualRadius_weights|tDuality_preserves_weights|freeBosonStressTensorDoubleContractionCoeff_eq_half|free_boson_central_charge_from_tt_ope|vertex_operator_weight_sqrt_two|momentum_winding_weight_t_duality)\b' \
  PhysicsLogic PhysicsLogicTest.lean --glob '*.lean'
check_no_matches "critical trim: no literal minimal-model c-flow theorem wrappers" \
  'theorem\s+(tricriticalIsingCentralCharge|isingCentralCharge|cDrop|linearFlowUVEndpoint|linearFlowIREndpoint|linearFlowMonotoneDerivative|linearFlowIRLeUV|unitaryMinimalModelCentralCharge_m3|unitaryMinimalModelCentralCharge_m4|tricriticalIsing_to_Ising_c_drop|tricriticalIsingToIsingLinearCFlow_deriv_nonpositive)\b' \
  PhysicsLogic PhysicsLogicTest.lean --glob '*.lean'
check_no_matches "critical trim: no Schwarzschild value-arithmetic theorem wrappers" \
  'theorem\s+(schwarzschildRadius_value_mul_c_sq|schwarzschildHorizonArea_value_radius|schwarzschildHorizonArea_value|schwarzschildPhotonSphereRadius_value_mul_c_sq|schwarzschildISCORadius_value_mul_c_sq|schwarzschildPhotonSphereRadius_value_eq_three_halves_radius|schwarzschildISCORadius_value_eq_three_radius|schwarzschildISCORadius_value_eq_two_photonSphereRadius|photonSphereRadius_is_three_halves_horizon|iscoRadius_is_three_horizon|iscoRadius_is_two_photonSphere)\b' \
  PhysicsLogic PhysicsLogicTest.lean --glob '*.lean'
check_no_matches "critical trim: no phi4 literal beta-function theorem wrappers" \
  'theorem\s+(phi4OneLoopCoefficient_eq|phi4OneLoopBeta_eq_logCoefficient|phi4OneLoopBeta_eq|phi4OneLoopBeta_zero|phiSquared_relevant_in_four_dimensions|phiFourth_marginal_in_four_dimensions)\b' \
  PhysicsLogic PhysicsLogicTest.lean --glob '*.lean'
check_no_matches "critical trim: no fluid coherence theorem wrappers" \
  'theorem\s+(kinematicViscosity_mul_density|machNumber_mul_speed|incompressible_continuity_materialDerivative_zero|velocityFromPotential_irrotational|vorticityTransportEquation_incompressible|helmholtz_first_from_zero_viscosity_transport|not_subsonic_and_supersonic)\b' \
  PhysicsLogic PhysicsLogicTest.lean --glob '*.lean'
check_no_matches "critical trim: no QFT definition-mode enum theorem wrappers" \
  'theorem\s+(UVCompleteLocalQFT\.mode_eq_uvCompleteLocal|perturbativeDerivativeEFT_ne_nonperturbativeWilsonianEffectiveAction|perturbativeDerivativeEFT_ne_sectorUVCompleteInsideLargerEFT|uvCompleteLocal_ne_perturbativeDerivativeEFT)\b' \
  PhysicsLogic PhysicsLogicTest.lean --glob '*.lean'
check_no_matches "critical trim: no two-point path-integral eval wrapper theorems" \
  'theorem\s+(twoPointEvenWitness_eval_zero|twoPointEvenWitness_eval_one|twoPointBosonicAction_eval_zero|twoPointBosonicAction_eval_one)\b' \
  PhysicsLogic PhysicsLogicTest.lean --glob '*.lean'
check_no_matches "critical trim: no Philosophy ID constructor theorem wrappers" \
  'theorem\s+(mkParadigmId_isLegacyString|mkConceptId_isLegacyString|mkFrameworkId_isLegacyString|mkBridgeId_isLegacyString|mkClaimId_isLegacyString|mkArgumentId_isLegacyString|mkPremiseId_isLegacyString|mkCanonicalParadigmId_isAudited|mkCanonicalConceptId_isAudited|mkCanonicalFrameworkId_isAudited|mkCanonicalBridgeId_isAudited|mkCanonicalClaimId_isAudited|mkCanonicalArgumentId_isAudited|mkCanonicalPremiseId_isAudited)\b' \
  PhysicsLogic PhysicsLogicTest.lean --glob '*.lean'
check_no_matches "critical trim: no paper metadata verified-statement wrappers" \
  'theorem\s+(phQuantumChshStatement_verified|phNoGoStatement_verified|noGoUsesBellLocality_verified|coverageUsesHiddenVariableFramework_verified|supportStatement_verified)\b' \
  PhysicsLogic PhysicsLogicTest.lean --glob '*.lean'
check_no_matches "critical trim: no residual field-wrapper theorem names" \
  'theorem\s+(PositiveEuclideanWeight\.totalWeight_ne_zero|jacobian_identity_bosonic)\b' \
  PhysicsLogic PhysicsLogicTest.lean --glob '*.lean'
check_no_matches "critical trim: no path-integral counterterm ontology field wrapper" \
  'theorem\s+BareActionPresentation\.counterterms_have_no_separate_ontology\b' \
  PhysicsLogic/QFT/PathIntegral/Regularization.lean
check_no_matches "critical trim: no TQFT exported table-lookup lemmas" \
  'lemma\s+(z3_N_total|z3_qdim_all|z3_fusion_result_eq|z3_theta_0|su24_d0|su24_d_half|su24_d1|su24_d_three_half|su24_d2|su24_N0_11|su24_N1_11|su24_N2_11|su24_N0_22|su24_theta_j0|su24_theta_j2)\b' \
  PhysicsLogic/QFT/TQFT
check_no_matches "critical trim: no MTC rank wrapper theorem" \
  'theorem\s+mtcRank_pos\b' \
  PhysicsLogic/QFT/TQFT/ModularTensorCategories.lean
check_no_matches "critical trim: no SpaceTime Minkowski criterion theatre theorems" \
  'theorem\s+(innerProduct_minkowski_eq|timelike_iff_minkowskiInterval_neg|spacelike_iff_minkowskiInterval_pos|lightlike_iff_minkowskiInterval_zero)\b' \
  PhysicsLogic/SpaceTime/Causality.lean
check_no_matches "critical trim: no duplicate Lorentz-causality theorem wrappers" \
  'theorem\s+(lorentz_preserves_timelike|lorentz_preserves_spacelike|lorentz_preserves_lightlike)\b' \
  PhysicsLogic/Symmetries/Lorentz.lean
check_no_matches "critical trim: no quantum ray/basis field-wrapper theorems" \
  'theorem\s+(PureState\.phaseEquivalent_symm|PureState\.phaseEquivalent_trans|mk_eq_of_phaseEquivalent|mk_eq_iff_phaseEquivalent|qubitBasis_orthogonal|MeasurementScheme\.probability_nonnegative)\b' \
  PhysicsLogic/Quantum
check_no_matches "critical trim: no paper Bell CHSH theorem wrapper" \
  'theorem\s+chsh_inequality\b' \
  PhysicsLogic/Papers/Bell.lean
check_no_matches "critical trim: no nat-cast string criticality wrappers" \
  'theorem\s+(bosonic_weyl_anomaly_cancellation_implies_dimension_26|HeteroticWorldsheetData\.spacetime_dimension_nat_eq_ten|HeteroticWorldsheetData\.left_moving_fermion_count_nat_eq_thirty_two)\b' \
  PhysicsLogic/StringTheory

paper_benchmark_files=(
  AMPS.lean
  Bell.lean
  Coleman2D.lean
  Kolmogorov.lean
  VafaWitten.lean
  WeinbergWitten.lean
  WittenConstraints.lean
  cTheorem.lean
)
for paper_file in "${paper_benchmark_files[@]}"; do
  check_has_matches "paper benchmark has reader reconstruction status: $paper_file" \
    'def\s+readerReconstruction\s*:\s*ReaderReconstructionTest\b' \
    "PhysicsLogic/Papers/$paper_file"
done
check_has_matches "Weinberg-Witten stress-tensor misconception is catalogued" 'weinberg_witten_stress_tensor_hypothesis_optional' PhysicsLogic/PaperLogic/Catalog/Misconceptions.lean

section "Symmetries source-attribution gates"
check_has_matches "generic SourceClaimFor infrastructure exists" 'structure\s+SourceClaimFor\b' PhysicsLogic/Assumptions.lean
check_has_matches "SourceClaimFor discharges through SourceClaim evidence" 'claim\.evidence' PhysicsLogic/Assumptions.lean
check_has_matches "Spinor appendix helpers require aligned source claims" 'SourceClaimFor' PhysicsLogic/Symmetries/Spinors.lean
check_no_matches "Spinor appendix helpers do not advertise assumption discharges" '_via_assumption|Assumption-discharge' PhysicsLogic/Symmetries/Spinors.lean
check_has_matches "Super-Poincare appendix helpers require aligned source claims" 'SourceClaimFor' PhysicsLogic/Symmetries/SuperPoincare.lean
check_no_matches "Super-Poincare appendix helpers do not advertise assumption discharges" '_via_assumption|Assumption-discharge' PhysicsLogic/Symmetries/SuperPoincare.lean

section "GeneralRelativity source-attribution gates"
check_no_matches "Supergravity has no retired source-claim package helpers" \
  'SourceClaimFor|_via_source_claim|CurvedSpinorGeometryData|ElevenDSugraData|TypeIIAFormData|TypeIIBFormData|TypeISupergravityData|N2SpecialKahlerData|QuaternionicKahlerData|N2GaugedPotentialData|N1SupergravityData' \
  PhysicsLogic/GeneralRelativity/Supergravity.lean
check_has_matches "Supergravity derives the 11D multiplet bose-fermi balance" \
  'theorem\s+elevenD_supergravity_bose_fermi_balance\b' \
  PhysicsLogic/GeneralRelativity/Supergravity.lean
check_has_matches "Supergravity derives the 11D total physical-state count" \
  'theorem\s+elevenD_supergravity_total_physicalDof\b' \
  PhysicsLogic/GeneralRelativity/Supergravity.lean

section "StringTheory source-attribution gates"
check_has_matches "StringSourceClaim infrastructure exists" 'structure\s+StringSourceClaim\b' PhysicsLogic/StringTheory/SourceClaims.lean
check_has_matches "StringSourceClaim discharges through SourceClaim evidence" 'claim\.evidence' PhysicsLogic/StringTheory/SourceClaims.lean
declare -a string_theory_physics_assumption_allowlist=(
)
string_theory_audited_files=()
while IFS= read -r file; do
  base="${file##*/}"
  allowed=0
  if (( ${#string_theory_physics_assumption_allowlist[@]} > 0 )); then
    for allowed_base in "${string_theory_physics_assumption_allowlist[@]}"; do
      if [[ "$base" == "$allowed_base" ]]; then
        allowed=1
        break
      fi
    done
  fi
  if [[ "$allowed" == 0 ]]; then
    string_theory_audited_files+=("$file")
  fi
done < <(find PhysicsLogic/StringTheory -maxdepth 1 -name '*.lean' -print | sort)
printf 'StringTheory PhysicsAssumption allow-list: %s files\n' \
  "${#string_theory_physics_assumption_allowlist[@]}"
check_no_matches "StringTheory files outside allow-list have no raw PhysicsAssumption parameters" \
  '\bPhysicsAssumption\b' "${string_theory_audited_files[@]}"
if (( ${#string_theory_physics_assumption_allowlist[@]} > 0 )); then
  for allowed_base in "${string_theory_physics_assumption_allowlist[@]}"; do
    allowed_file="PhysicsLogic/StringTheory/$allowed_base"
    if [[ ! -f "$allowed_file" ]]; then
      note_fail "StringTheory allow-list entry exists: $allowed_base"
    elif rg -q '\bPhysicsAssumption\b' "$allowed_file"; then
      note_ok "StringTheory allow-list entry still carries raw PhysicsAssumption: $allowed_base"
    else
      note_fail "StringTheory allow-list entry should be removed: $allowed_base"
    fi
  done
fi
check_no_matches "EffectiveString has no retired source-claim packages" 'StringSourceClaim|AssumptionId|stringEffective|BosonicCriticalDimension|_via_source_claim|_via_assumption|Assumption-discharge' PhysicsLogic/StringTheory/EffectiveString.lean
check_has_matches "EffectiveString derives folded closed-string Regge trajectory" 'theorem\s+foldedClosedString_reggeTrajectory\b' PhysicsLogic/StringTheory/EffectiveString.lean
check_has_matches "EffectiveString derives bosonic critical dimension from total central charge" 'theorem\s+bosonicTotalCentralCharge_zero_iff_dimension_eq_26\b' PhysicsLogic/StringTheory/EffectiveString.lean
check_has_matches "EffectiveString exposes criticality iff theorem" 'theorem\s+criticalBosonicCondition_iff_dimension_eq_26\b' PhysicsLogic/StringTheory/EffectiveString.lean
check_no_matches "EffectiveString retired assumption ids are absent" 'stringEffective(NgPolyakovEquivalence|ReggeTrajectory)|stringBosonicCriticalDimension' PhysicsLogic/Assumptions.lean ASSUMPTIONS.md PhysicsLogicTest.lean
check_no_matches "String anomaly lane has no retired source-claim packages" 'StringSourceClaim|AssumptionId|stringAnomaly|TypeIIBAnomalyData|TypeIHeteroticAnomalyData|GreenSchwarzCancellationData|_via_source_claim|_via_assumption|Assumption-discharge' PhysicsLogic/StringTheory/Anomalies.lean
check_has_matches "String anomaly lane derives type-IIB coefficient cancellation" 'theorem\s+typeIIBTotalAnomalyCoefficients_eq_zero\b' PhysicsLogic/StringTheory/Anomalies.lean
check_has_matches "String anomaly lane evaluates type-IIB cancellation polynomial" 'theorem\s+typeIIBAnomalyPolynomial_eval_eq_zero\b' PhysicsLogic/StringTheory/Anomalies.lean
check_has_matches "String anomaly lane derives type-I heterotic dimension-496 factorization" 'theorem\s+typeIHeteroticTotal_dim496_factorizes\b' PhysicsLogic/StringTheory/Anomalies.lean
check_has_matches "String anomaly lane exposes Green-Schwarz counter-variation formula" 'def\s+greenSchwarzCounterVariation\b' PhysicsLogic/StringTheory/Anomalies.lean
check_no_matches "String anomaly retired assumption ids are absent" 'stringAnomaly(TypeIibCancellation|TypeIHeteroticFactorization|GreenSchwarzCancellation)' PhysicsLogic/Assumptions.lean ASSUMPTIONS.md
check_no_matches "Convention lane has no retired source-claim packages" 'StringSourceClaim|AssumptionId|stringConventions|ConventionData|ConventionPackage|_via_source_claim|_via_assumption|Assumption-discharge' PhysicsLogic/StringTheory/Conventions.lean
check_has_matches "Convention lane derives genus handle coupling shift" 'theorem\s+bosonicAmplitudeGsExponent_handle_shift\b' PhysicsLogic/StringTheory/Conventions.lean
check_has_matches "Convention lane derives heterotic coupling conversion" 'theorem\s+heteroticYangMills_eq_two_kappa_over_sqrt\b' PhysicsLogic/StringTheory/Conventions.lean
check_has_matches "Convention lane derives bosonic D-brane tension positivity" 'theorem\s+bosonicDbraneTensionFromOpen_positive\b' PhysicsLogic/StringTheory/Conventions.lean
check_has_matches "Convention lane derives type-IIB D3 tension simplification" 'theorem\s+typeIID3braneTension_eq_sqrt_pi_over_kappa\b' PhysicsLogic/StringTheory/Conventions.lean
check_has_matches "Convention lane derives M2/M5 tension relation" 'theorem\s+mTheoryFivebraneTension_eq_membrane_sq_div_two_pi\b' PhysicsLogic/StringTheory/Conventions.lean
check_no_matches "Convention lane retired assumption ids are absent" 'stringConventions' PhysicsLogic/Assumptions.lean ASSUMPTIONS.md
check_no_matches "BosonicQuantization has no retired source-claim packages" \
  'StringSourceClaim|AssumptionId|stringBosonic|BosonicBRSTData|BosonicSiegelConstraintData|SiegelImpliesLevelMatching|_via_source_claim|_via_assumption|Assumption-discharge' \
  PhysicsLogic/StringTheory/BosonicQuantization.lean
check_has_matches "BosonicQuantization derives BRST exact states are closed" \
  'theorem\s+brst_exact_is_closed\b' PhysicsLogic/StringTheory/BosonicQuantization.lean
check_has_matches "BosonicQuantization derives integer mismatch level matching" \
  'theorem\s+closedBosonicLevelMismatch_zero_iff_levelMatched\b' PhysicsLogic/StringTheory/BosonicQuantization.lean
check_has_matches "BosonicQuantization derives Siegel-level matching" \
  'theorem\s+siegelConstraint_implies_levelMatched\b' PhysicsLogic/StringTheory/BosonicQuantization.lean
check_has_matches "BosonicQuantization keeps closed bosonic mass formula substrate" \
  'def\s+closedBosonicMassSq\b' PhysicsLogic/StringTheory/BosonicQuantization.lean
check_has_matches "BosonicQuantization keeps tachyon and first-massless level substrate" \
  'def\s+closedBosonic(Tachyon|FirstMassless)Level\b' PhysicsLogic/StringTheory/BosonicQuantization.lean
check_has_matches "BosonicQuantization derives massless level criterion" \
  'theorem\s+closedBosonicMassSq_zero_iff_massless_level\b' PhysicsLogic/StringTheory/BosonicQuantization.lean
check_has_matches "BosonicQuantization derives strict positive mass spacing" \
  'theorem\s+closedBosonicMassSq_raiseLevel_gt\b' PhysicsLogic/StringTheory/BosonicQuantization.lean
check_no_matches "BosonicQuantization exports no theorem-shaped mass formula arithmetic" \
  '(theorem|lemma)\s+(closedBosonic_tachyon_massSq|closedBosonic_firstMassless_massSq_eq_zero|closedBosonicMassSq_raiseLevel)\b' \
  PhysicsLogic/StringTheory/BosonicQuantization.lean
check_no_matches "BosonicQuantization retired assumption ids are absent" \
  'stringBosonic' PhysicsLogic/Assumptions.lean ASSUMPTIONS.md PhysicsLogicTest.lean
check_no_matches "Backgrounds has no retired source-claim packages" \
  'StringSourceClaim|AssumptionId|stringBackground|_via_source_claim|_via_assumption|Assumption-discharge' \
  PhysicsLogic/StringTheory/Backgrounds.lean
check_has_matches "Backgrounds derives beta-to-EOM from component identification" \
  'theorem\s+betaEOMIdentification_weylToSpacetimeEOM\b' PhysicsLogic/StringTheory/Backgrounds.lean
check_has_matches "Backgrounds derives flat coordinate zero-beta consistency" \
  'theorem\s+flatCoordinateBackgroundBetaSystem_consistency\b' PhysicsLogic/StringTheory/Backgrounds.lean
check_has_matches "Backgrounds derives c=1 massless relation from lightlike momentum" \
  'theorem\s+cOneTachyonMassless_of_lightlike\b' PhysicsLogic/StringTheory/Backgrounds.lean
check_no_matches "Background retired assumption ids are absent" \
  'stringBackground' PhysicsLogic/Assumptions.lean ASSUMPTIONS.md PhysicsLogicTest.lean
check_no_matches "Prologue has no retired source-claim packages" \
  'StringSourceClaim|AssumptionId|stringPrologue|_via_source_claim|_via_assumption|Assumption-discharge' \
  PhysicsLogic/StringTheory/Prologue.lean
check_has_matches "Prologue derives explicit large-N amplitude norm" \
  'theorem\s+largeNRealFluxAmplitude_normSq\b' PhysicsLogic/StringTheory/Prologue.lean
check_has_matches "Prologue derives explicit large-N suppression" \
  'theorem\s+largeNRealFluxAmplitude_suppressed\b' PhysicsLogic/StringTheory/Prologue.lean
check_has_matches "Prologue derives large-N bound monotonicity" \
  'theorem\s+largeNFluxBound_antitone\b' PhysicsLogic/StringTheory/Prologue.lean
check_has_matches "Prologue derives large-N rank weakening" \
  'theorem\s+largeNYangMillsStringLimit_weaken_rank\b' PhysicsLogic/StringTheory/Prologue.lean
check_no_matches "Prologue retired assumption ids are absent" \
  'stringPrologue' PhysicsLogic/Assumptions.lean ASSUMPTIONS.md PhysicsLogicTest.lean
check_no_matches "Closed string field-theory has no retired source-claim packages" \
  'StringSourceClaim|AssumptionId\.stringSft|_via_source_claim|_via_assumption|Assumption-discharge|Package' PhysicsLogic/StringTheory/ClosedStringFieldTheory.lean
check_has_matches "Closed SFT derives off-shell sphere cycle dimension" \
  'theorem\s+sphereThreeOffShellAmplitude_cycleDimension\b' PhysicsLogic/StringTheory/ClosedStringFieldTheory.lean
check_has_matches "Closed SFT derives BRST exterior cancellation" \
  'theorem\s+brstVariation_add_exteriorDerivative_eq_zero\b' PhysicsLogic/StringTheory/ClosedStringFieldTheory.lean
check_has_matches "Closed SFT derives classical equation solution from bracket cancellation" \
  'theorem\s+classicalStringFieldSolution_of_bracket_cancels_brst\b' PhysicsLogic/StringTheory/ClosedStringFieldTheory.lean
check_has_matches "Closed SFT evaluates zero massless dictionary" \
  'theorem\s+zeroMasslessFieldDictionary_values\b' PhysicsLogic/StringTheory/ClosedStringFieldTheory.lean
check_no_matches "Closed SFT retired support ids are absent" \
  'stringSft(Closed|OffShell|Brst|Plumbing|Siegel|OnePi|Classical|StringBracket|LInfinity|Massless|Background)' \
  PhysicsLogic/Assumptions.lean ASSUMPTIONS.md PhysicsLogicTest.lean
check_no_matches "Superstring background has no retired source-claim packages" \
  'StringSourceClaim|AssumptionId|stringSuperBackground|_via_source_claim|_via_assumption|Assumption-discharge|Package' \
  PhysicsLogic/StringTheory/SuperstringGeneralBackgrounds.lean
check_has_matches "Superstring background derives closed NSR mixed-picture bookkeeping" \
  'theorem\s+closedNsrMixedCanonicalPicture\b' PhysicsLogic/StringTheory/SuperstringGeneralBackgrounds.lean
check_has_matches "Superstring background derives closed NSR RR-picture bookkeeping" \
  'theorem\s+closedNsrRamondRamondCanonicalPicture\b' PhysicsLogic/StringTheory/SuperstringGeneralBackgrounds.lean
check_has_matches "Superstring background keeps NSNS descendant substrate" \
  'def\s+nsnsIntegratedDescendantWeight\b' PhysicsLogic/StringTheory/SuperstringGeneralBackgrounds.lean
check_has_matches "Superstring background keeps NSNS tree-action substrate" \
  'def\s+nsnsTreeIntegrand\b' PhysicsLogic/StringTheory/SuperstringGeneralBackgrounds.lean
check_has_matches "Superstring background keeps Calabi-Yau free-field substrate" \
  'structure\s+CalabiYauNlsmFreeFieldContent\b' PhysicsLogic/StringTheory/SuperstringGeneralBackgrounds.lean
check_has_matches "Superstring background keeps flat-B phase substrate" \
  'def\s+flatBInstantonPhaseExponent\b' PhysicsLogic/StringTheory/SuperstringGeneralBackgrounds.lean
check_has_matches "Superstring background keeps GS BPS energy substrate" \
  'def\s+stretchedSuperstringBpsEnergy\b' PhysicsLogic/StringTheory/SuperstringGeneralBackgrounds.lean
check_has_matches "Superstring background keeps GS spinor coefficient substrate" \
  'def\s+gsHVectorSpinorCoefficient\b' PhysicsLogic/StringTheory/SuperstringGeneralBackgrounds.lean
check_no_matches "Superstring background exports no theorem-shaped arithmetic on definitions" \
  '(theorem|lemma)\s+(nsnsIntegratedDescendantWeight_massless|nsnsComponentBosonicKineticCoefficient_eq_superspace|nsnsTreeIntegrand_pureH|calabiYauNlsmCentralCharge_eq_three_mul|calabiYauThreefoldSpectralFlowWeight|calabiYauThreefoldSuperchargeCount|flatBInstantonPhaseExponent_add|flatBInstantonPhaseExponent_zero_period|stretchedSuperstringBpsEnergy_mul_denominator|greenSchwarzTransverseBosonCount_ten|kappaGaugePhysicalFermionCount_thirtyTwo|greenSchwarzLightConeChiralFermionCount|gsHVectorSpinorCoefficient_left_right_cancel)\b' \
  PhysicsLogic/StringTheory/SuperstringGeneralBackgrounds.lean
check_no_matches "Superstring background retired support ids are absent" \
  'stringSuperBackground' PhysicsLogic/Assumptions.lean ASSUMPTIONS.md PhysicsLogicTest.lean
check_no_matches "Superstring perturbation has no retired source-claim packages" \
  'StringSourceClaim|AssumptionId|stringSuperPerturbative|_via_source_claim|_via_assumption|Assumption-discharge|Package' \
  PhysicsLogic/StringTheory/SuperstringPerturbation.lean
check_has_matches "Superstring perturbation keeps supermoduli even-dimension substrate" \
  'def\s+supermoduliEvenRealDimension\b' PhysicsLogic/StringTheory/SuperstringPerturbation.lean
check_has_matches "Superstring perturbation keeps supermoduli odd-dimension substrate" \
  'def\s+supermoduliOddComplexDimension\b' PhysicsLogic/StringTheory/SuperstringPerturbation.lean
check_has_matches "Superstring perturbation derives PCO picture balance" \
  'theorem\s+genusZeroNs_requiredPcos_pictureBalance\b' PhysicsLogic/StringTheory/SuperstringPerturbation.lean
check_has_matches "Superstring perturbation derives plumbing cylinder positivity" \
  'theorem\s+superPlumbingCylinderLength_pos\b' PhysicsLogic/StringTheory/SuperstringPerturbation.lean
check_has_matches "Superstring perturbation derives channel denominator nonvanishing" \
  'theorem\s+superstringChannelDenominator_ne_zero\b' PhysicsLogic/StringTheory/SuperstringPerturbation.lean
check_has_matches "Superstring perturbation keeps beta-gamma determinant substrate" \
  'def\s+PcoCoordinatesNondegenerate\b' PhysicsLogic/StringTheory/SuperstringPerturbation.lean
check_has_matches "Superstring perturbation derives vertical PCO cancellation" \
  'theorem\s+verticalCompletedPcoContour_eq_horizontal\b' PhysicsLogic/StringTheory/SuperstringPerturbation.lean
check_no_matches "Superstring perturbation exports no theorem-shaped arithmetic on definitions" \
  '(theorem|lemma)\s+(supermoduliEvenRealDimension_eq_twice_berezinianEvenDegree|separatingNsPlumbing_evenDimension|nonseparatingNsPlumbing_evenDimension|nsPuncture_adds_one_oddModulus|ramondPair_adds_one_oddModulus|separatingNsPlumbing_oddDimension|nonseparatingNsPlumbing_oddDimension|diagonalOneOneBerezinian_squareRoot|superPlumbingEvenCoordinate_mul_local|superstringChannelPropagator_mul_denominator|separatingNsFactorization_normalization|betaGammaZeroModeDeltaIntegral_mul_det|pcoRegularizedIntegrand_mul_theta)\b' \
  PhysicsLogic/StringTheory/SuperstringPerturbation.lean
check_no_matches "Superstring perturbation retired support ids are absent" \
  'stringSuperPerturbative' PhysicsLogic/Assumptions.lean ASSUMPTIONS.md PhysicsLogicTest.lean
check_no_matches "Superstring field-theory has no retired source-claim packages" \
  'StringSourceClaim|AssumptionId|stringSuperSft|_via_source_claim|_via_assumption|Assumption-discharge|Package' \
  PhysicsLogic/StringTheory/SuperstringFieldTheory.lean
check_has_matches "Superstring field-theory derives four-NS chain dimension" \
  'theorem\s+fourPointNsTreeChain_chainDimension\b' PhysicsLogic/StringTheory/SuperstringFieldTheory.lean
check_has_matches "Superstring field-theory derives NS plumbing PCO additivity" \
  'theorem\s+separatingNsPlumbing_holomorphicPcoCount_additive\b' PhysicsLogic/StringTheory/SuperstringFieldTheory.lean
check_has_matches "Superstring field-theory derives RR kinetic positivity" \
  'theorem\s+rrKineticCoefficient_pos\b' PhysicsLogic/StringTheory/SuperstringFieldTheory.lean
check_has_matches "Superstring field-theory derives pp-wave residual cancellation" \
  'theorem\s+superSftPpWaveMasslessSolution_of_backreaction_cancels_flux\b' \
  PhysicsLogic/StringTheory/SuperstringFieldTheory.lean
check_no_matches "Superstring field-theory retired support ids are absent" \
  'stringSuperSft' PhysicsLogic/Assumptions.lean ASSUMPTIONS.md PhysicsLogicTest.lean
check_no_matches "D-instanton lane has no retired source-claim packages" \
  'StringSourceClaim|AssumptionId|stringDinstanton|_via_source_claim|_via_assumption|Assumption-discharge|Package' \
  PhysicsLogic/StringTheory/DInstantons.lean
check_has_matches "D-instanton lane keeps transseries amplitude substrate" \
  'def\s+dInstantonTransseriesAmplitude\b' PhysicsLogic/StringTheory/DInstantons.lean
check_has_matches "D-instanton lane keeps instanton weight substrate" \
  'def\s+dInstantonBoltzmannWeight\b' PhysicsLogic/StringTheory/DInstantons.lean
check_has_matches "D-instanton lane keeps c=1 ZZ action substrate" \
  'def\s+cOneZzInstantonAction\b' PhysicsLogic/StringTheory/DInstantons.lean
check_has_matches "D-instanton lane derives D(-1) action components" \
  'theorem\s+dMinusOneInstantonAction_components\b' PhysicsLogic/StringTheory/DInstantons.lean
check_has_matches "D-instanton lane derives anti-D(-1) action components" \
  'theorem\s+antiDMinusOneInstantonAction_components\b' PhysicsLogic/StringTheory/DInstantons.lean
check_has_matches "D-instanton lane keeps zero-mode gauge-measure substrate" \
  'def\s+dInstantonZeroModeGaugeFixedMeasure\b' PhysicsLogic/StringTheory/DInstantons.lean
check_has_matches "D-instanton lane keeps single-instanton normalization substrate" \
  'def\s+singleDInstantonZeroModeNormalization\b' PhysicsLogic/StringTheory/DInstantons.lean
check_has_matches "D-instanton lane derives IKKT finite-sum nonnegativity" \
  'theorem\s+ikktPositiveTermSum_nonneg\b' PhysicsLogic/StringTheory/DInstantons.lean
check_no_matches "D-instanton lane exports no theorem-shaped arithmetic on definitions" \
  '(theorem|lemma)\s+(dInstantonTransseries_nonperturbative_part|dInstantonBoltzmannWeight_pos|dInstantonBoltzmannWeight_mul_of_add_action|cOneZzInstantonAction_pos|dMinusOneInstantonAction_realPart_pos|dInstantonZeroModeGaugeFixedMeasure_mul_volume|singleDInstantonZeroModeNormalization_pos|leadingSingleDInstantonRFourCoefficient_pos|chanPatonMatrixZeroModeCount_pos)\b' \
  PhysicsLogic/StringTheory/DInstantons.lean
check_no_matches "D-instanton retired support ids are absent" \
  'stringDinstanton' PhysicsLogic/Assumptions.lean ASSUMPTIONS.md PhysicsLogicTest.lean
check_no_matches "Open-string field-theory has no retired source-claim packages" \
  'StringSourceClaim|AssumptionId|stringOsft|_via_source_claim|_via_assumption|Assumption-discharge|Package' \
  PhysicsLogic/StringTheory/OpenStringFieldTheory.lean
check_has_matches "Open-string field-theory derives four-puncture disk dimension" \
  'theorem\s+diskFourOpenTreeDimension_eq_one\b' PhysicsLogic/StringTheory/OpenStringFieldTheory.lean
check_has_matches "Open-string field-theory derives cubic equation cancellation" \
  'theorem\s+wittenCubicOsft_solution_of_star_cancels_brst\b' PhysicsLogic/StringTheory/OpenStringFieldTheory.lean
check_has_matches "Open-string field-theory keeps wedge-width substrate" \
  'def\s+wedgeWidthProduct\b' PhysicsLogic/StringTheory/OpenStringFieldTheory.lean
check_has_matches "Open-string field-theory derives tachyon-vacuum homotopy exactness" \
  'theorem\s+kbcHomotopy_closed_is_exact\b' PhysicsLogic/StringTheory/OpenStringFieldTheory.lean
check_has_matches "Open-string field-theory derives Erler-Maccaferri projection idempotence" \
  'theorem\s+erlerMaccaferriProjection_idempotent\b' PhysicsLogic/StringTheory/OpenStringFieldTheory.lean
check_no_matches "Open-string field-theory exports no theorem-shaped arithmetic on definitions" \
  '(theorem|lemma)\s+(levelZeroTachyonEquationResidual_factor|wedgeWidthProduct_assoc|marginalDeformationResidual_zero_of_counterterm|quantumOpenClosedBosonicBvResidual_zero_of_disc_cancels|openClosedSuperSftLinearResidual_zero_of_auxiliary_cancels)\b' \
  PhysicsLogic/StringTheory/OpenStringFieldTheory.lean
check_no_matches "Open-string field-theory retired support ids are absent" \
  'stringOsft' PhysicsLogic/Assumptions.lean ASSUMPTIONS.md PhysicsLogicTest.lean
check_no_matches "Holography has no retired source-claim packages" \
  'StringSourceClaim|AssumptionId|stringHolography|_via_source_claim|_via_assumption|Assumption-discharge|Package' \
  PhysicsLogic/StringTheory/Holography.lean
check_has_matches "Holography keeps scalar AdS dimension formula substrate" \
  'def\s+scalarAdSOperatorDimension\b' PhysicsLogic/StringTheory/Holography.lean
check_has_matches "Holography keeps three-point Mellin variable substrate" \
  'def\s+threePointMellinVariables\b' PhysicsLogic/StringTheory/Holography.lean
check_no_matches "Holography exports no theorem-shaped arithmetic on definitions" \
  'theorem\s+(scalarAdS|scalarBoundary|scalarTwoPoint|adsGauge|adsStress|regulatedAdS|scalarCubic|threePointMellin|contactMellin|scalarExchangePole|mellinFlatSpace)' \
  PhysicsLogic/StringTheory/Holography.lean
check_no_matches "Holography retired support ids are absent" \
  'stringHolography' PhysicsLogic/Assumptions.lean ASSUMPTIONS.md PhysicsLogicTest.lean
check_no_matches "Perturbative scattering has no retired source-claim packages" \
  'StringSourceClaim|AssumptionId|stringPerturbative|_via_source_claim|_via_assumption|Assumption-discharge|Package' \
  PhysicsLogic/StringTheory/PerturbativeScattering.lean
check_has_matches "Perturbative scattering keeps closed-string moduli dimension substrate" \
  'def\s+closedStringModuliRealDimension\b' PhysicsLogic/StringTheory/PerturbativeScattering.lean
check_has_matches "Perturbative scattering derives ghost-number selection" \
  'theorem\s+ghostNumberAnomaly_selection_from_moduli_count\b' PhysicsLogic/StringTheory/PerturbativeScattering.lean
check_has_matches "Perturbative scattering derives channel denominator nonzero" \
  'theorem\s+treeChannelDenominator_ne_zero\b' PhysicsLogic/StringTheory/PerturbativeScattering.lean
check_has_matches "Perturbative scattering keeps c=1 thermal density substrate" \
  'def\s+cOneThermalVacuumDensity\b' PhysicsLogic/StringTheory/PerturbativeScattering.lean
check_no_matches "Perturbative scattering exports no theorem-shaped arithmetic on definitions" \
  '(theorem|lemma)\s+(separatingPlumbing_moduliDimension|selfPlumbing_moduliDimension|plumbingFixtureCoordinate_mul_local|plumbingCylinderLength_pos|treeChannelPropagator_mul_denominator|factorizationPrefactor_at_sphereNormalization|tachyonMandelstam_sum|virasoroShapiroReducedAmplitude_div_kernel|torusGhostMeasureWeight_pos|cOneThermalVacuumDensity_dual)\b' \
  PhysicsLogic/StringTheory/PerturbativeScattering.lean
check_no_matches "Perturbative scattering retired support ids are absent" \
  'stringPerturbative' PhysicsLogic/Assumptions.lean ASSUMPTIONS.md PhysicsLogicTest.lean
check_no_matches "Bosonic D-brane dynamics has no retired source-claim packages" \
  'StringSourceClaim|AssumptionId|stringDbraneDynamicsBosonic|_via_source_claim|_via_assumption|Assumption-discharge|Package' \
  PhysicsLogic/StringTheory/DBraneDynamicsBosonic.lean
check_has_matches "Bosonic D-brane dynamics keeps open-closed moduli substrate" \
  'def\s+openClosedBosonicModuliDimension\b' PhysicsLogic/StringTheory/DBraneDynamicsBosonic.lean
check_has_matches "Bosonic D-brane dynamics keeps disc tachyon formula substrate" \
  'def\s+discThreeOpenTachyonReducedAmplitude\b' PhysicsLogic/StringTheory/DBraneDynamicsBosonic.lean
check_has_matches "Bosonic D-brane dynamics keeps B plus F formula substrate" \
  'def\s+gaugeInvariantBPlusF\b' PhysicsLogic/StringTheory/DBraneDynamicsBosonic.lean
check_has_matches "Bosonic D-brane dynamics keeps massless exchange bracket substrate" \
  'def\s+bosonicDbraneMasslessExchangeBracket\b' PhysicsLogic/StringTheory/DBraneDynamicsBosonic.lean
check_has_matches "Bosonic D-brane dynamics keeps ZZ-FZZT energy substrate" \
  'def\s+zzFzztOpenStringEnergy\b' PhysicsLogic/StringTheory/DBraneDynamicsBosonic.lean
check_no_matches "Bosonic D-brane dynamics exports no theorem-shaped arithmetic on definitions" \
  '(theorem|lemma)\s+(openClosedBosonicModuliDimension_open_plumbing|openClosedBosonicModuliDimension_open_loop_pinching|openStringNormalizationKo_mul_alphaPrime|discThreeOpenTachyonReducedAmplitude_mul_alphaPrime|openTachyonCubicPotentialTerm_unit_field|bosonicDbraneTensionFromOpen_denominator_recovery|tDual_circle_normalization_preserved|gaugeInvariantBPlusF_shift|d2BornInfeldFactor_eq_tdual_tilt|bosonicDbraneMasslessExchangeBracket_eq_six|cOneZzBraneMass_denominator_recovery|cOneZzBraneMass_pos|rollingTachyonEnergyQuadratic_drop|fzztBoundaryPrimaryWeight_ge_one|zzFzzt_energy_eq_tension_mul_length|longStringRenormalizedEnergy_recovery)\b' \
  PhysicsLogic/StringTheory/DBraneDynamicsBosonic.lean
check_no_matches "Bosonic D-brane dynamics retired support ids are absent" \
  'stringDbraneDynamicsBosonic' PhysicsLogic/Assumptions.lean ASSUMPTIONS.md PhysicsLogicTest.lean
check_no_matches "Type-II D-brane dynamics has no retired source-claim packages" \
  'StringSourceClaim|AssumptionId|stringDbraneDynamicsTypeII|_via_source_claim|_via_assumption|Assumption-discharge|Package' \
  PhysicsLogic/StringTheory/DBraneDynamicsTypeII.lean
check_has_matches "Type-II D-brane dynamics derives boundary supermoduli shifts" \
  'theorem\s+typeIIBoundarySupermoduli_boundary_shift\b' PhysicsLogic/StringTheory/DBraneDynamicsTypeII.lean
check_has_matches "Type-II D-brane dynamics keeps disc Yang-Mills formula substrate" \
  'def\s+typeIIDiscYangMillsCoupling\b' PhysicsLogic/StringTheory/DBraneDynamicsTypeII.lean
check_has_matches "Type-II D-brane dynamics keeps RR Dirac-pairing formula substrate" \
  'def\s+typeIIDiracPairingUnits\b' PhysicsLogic/StringTheory/DBraneDynamicsTypeII.lean
check_has_matches "Type-II D-brane dynamics keeps BIon electric-field formula substrate" \
  'def\s+typeIIBionElectricFieldFromSlope\b' PhysicsLogic/StringTheory/DBraneDynamicsTypeII.lean
check_has_matches "Type-II D-brane dynamics keeps D0 scattering formula substrate" \
  'def\s+typeIID0LongDistancePotentialLeading\b' PhysicsLogic/StringTheory/DBraneDynamicsTypeII.lean
check_no_matches "Type-II D-brane dynamics exports no theorem-shaped arithmetic on definitions" \
  '(theorem|lemma)\s+(typeIIBoundarySpinStructureCount_nextBoundary|typeIIOpenClosedNormalization_boundary|typeIIOpenClosedNormalization_handle|typeIIDiscYangMillsCoupling_rescale|typeIIFourGaugeAlphaPrimeSquaredCoefficient_rescale|typeIIOpenStringDbraneTension_rescale|typeIICylinderBpsCancellation|typeIICylinderBraneAntibraneDoubling|typeIIDiracPairingUnits_minimal|typeIIBStringCouplingFromD1Tension_rescale|typeIIAStringCouplingFromD0Mass_rescale|typeIIAD0MassFromStringCoupling_rescale|typeIIBionElectricField_solves_bps_equation|typeIIBionEnergyDensity_fundamentalStringTension|typeIIStackedDbraneStretchedMass_rescale|typeIID0LongDistancePotentialLeading_rescale|typeIIBfssCenterOfMassKinetic_rescale)\b' \
  PhysicsLogic/StringTheory/DBraneDynamicsTypeII.lean
check_no_matches "Type-II D-brane dynamics retired support ids are absent" \
  'stringDbraneDynamicsTypeII' PhysicsLogic/Assumptions.lean ASSUMPTIONS.md PhysicsLogicTest.lean
check_no_matches "D-brane core has no retired source-claim packages" \
  'StringSourceClaim|AssumptionId|stringDbrane(BosonicBoundary|OpenBosonic|BoundaryMarginal|ChanPaton|TypeII|OpenSuperstring|Bps|NonBps|Intersecting|AtAngles)|_via_source_claim|_via_assumption|Assumption-discharge|Package' \
  PhysicsLogic/StringTheory/DBranes.lean
check_has_matches "D-brane core derives critical ND split" \
  'theorem\s+bosonicDbraneCriticalSplit_total\b' PhysicsLogic/StringTheory/DBranes.lean
check_has_matches "D-brane core derives oscillator gluing involution" \
  'theorem\s+dbraneBoundaryReflectionSign_sq\b' PhysicsLogic/StringTheory/DBranes.lean
check_has_matches "D-brane core derives open bosonic tachyonicity" \
  'theorem\s+openBosonicDbrane_level_zero_tachyonic\b' PhysicsLogic/StringTheory/DBranes.lean
check_has_matches "D-brane core derives Chan-Paton decomposition" \
  'theorem\s+dbraneChanPatonMatrixModeCount_decomposition\b' PhysicsLogic/StringTheory/DBranes.lean
check_has_matches "D-brane core keeps stretched-string mass substrate" \
  'def\s+dbraneStretchedStringMass\b' PhysicsLogic/StringTheory/DBranes.lean
check_has_matches "D-brane core derives RR charge cancellation" \
  'theorem\s+braneAntibraneNetRrCharge_zero\b' PhysicsLogic/StringTheory/DBranes.lean
check_has_matches "D-brane core derives intersecting ND tachyonicity" \
  'theorem\s+intersectingDbraneNsMassSq_nd_two_tachyonic\b' PhysicsLogic/StringTheory/DBranes.lean
check_has_matches "D-brane core keeps D1 angle mass substrate" \
  'def\s+d1d1PrimeLowestNsMassSq\b' PhysicsLogic/StringTheory/DBranes.lean
check_has_matches "D-brane core derives equal-angle masslessness" \
  'theorem\s+d2d2Prime_equalAngles_massless\b' PhysicsLogic/StringTheory/DBranes.lean
check_no_matches "D-brane core exports no theorem-shaped arithmetic on definitions" \
  '(theorem|lemma)\s+(openBosonicDbraneMassSq_alphaPrime_recovery|openBosonicDbrane_level_one_massless_numerator|dbraneTranslatedPosition_displacement|orientedOpenStringEndpointCharges_total_zero|dbraneStretchedStringMass_denominator_recovery|openSuperstringDbraneMassSq_alphaPrime_recovery|braneAntibranePairTension_eq_two|nonBpsBoundaryStateNorm_sq|intersectingDbraneNsMassSq_alphaPrime_recovery|intersectingDbraneNsMassSq_nd_four_massless|intersectingDbranePreservedSupercharges_mod_four_quarter|d1d1PrimeLowestNsMassSq_denominator_recovery|d1d1PrimeLowestNsMassSq_tachyonic|d2d2PrimeModePair_sum_zero|d2d2PrimeSmoothingPolynomial_zero_modulus)\b' \
  PhysicsLogic/StringTheory/DBranes.lean
check_no_matches "D-brane core retired support ids are absent" \
  'stringDbrane(BosonicBoundary|OpenBosonic|BoundaryMarginal|ChanPaton|TypeII|OpenSuperstring|Bps|NonBps|Intersecting|AtAngles)' \
  PhysicsLogic/Assumptions.lean ASSUMPTIONS.md PhysicsLogicTest.lean
check_no_matches "Matrix theory has no retired source-claim packages" 'StringSourceClaim|BFSSUpliftParameterPackage|BFSSNearHorizonPackage|BFSSBlackHoleThermalPackage|BFSSMicrocanonicalEntropyPackage|BFSSMomentumMapPackage|BFSSSmatrixConjecturePackage|MatrixStringGaugeCouplingPackage|MatrixStringSymmetricOrbifoldPackage|DVVTwistDeformationPackage|DVVCoefficientNormalizationPackage|MatrixStringTreeAmplitudePackage|MatrixStringLargeNConjecturePackage|_via_source_claim|_via_assumption|Assumption-discharge' PhysicsLogic/StringTheory/MatrixTheory.lean
check_has_matches "Matrix theory derives diagonal D0 zero potential" 'theorem\s+diagonalD0Configuration_bfssPotential_zero\b' PhysicsLogic/StringTheory/MatrixTheory.lean
check_has_matches "Matrix theory derives noncommuting two-D0 potential" 'theorem\s+twoD0NoncommutingConfiguration_bfssPotential_eq_sixteen\b' PhysicsLogic/StringTheory/MatrixTheory.lean
check_no_matches "Matrix theory retired assumption ids are absent" 'stringMatrix(Bfss|Gauge|Symmetric|Dvv|Tree|String)' PhysicsLogic/Assumptions.lean ASSUMPTIONS.md
check_has_matches "M-theory holography packages require source claims" 'StringSourceClaim' PhysicsLogic/StringTheory/MTheoryHolography.lean
check_no_matches "M-theory holography helpers do not advertise assumption discharges" '_via_assumption|Assumption-discharge' PhysicsLogic/StringTheory/MTheoryHolography.lean
check_has_matches "Heterotic string packages require source claims" 'StringSourceClaim' PhysicsLogic/StringTheory/HeteroticStringTheory.lean
check_no_matches "Heterotic string helpers do not advertise assumption discharges" '_via_assumption|Assumption-discharge' PhysicsLogic/StringTheory/HeteroticStringTheory.lean
check_has_matches "Duality packages require source claims" 'StringSourceClaim' PhysicsLogic/StringTheory/Dualities.lean
check_no_matches "Duality helpers do not advertise assumption discharges" '_via_assumption|Assumption-discharge' PhysicsLogic/StringTheory/Dualities.lean
check_no_matches "Type I orientifold lane has no retired source-claim packages" 'StringSourceClaim|AssumptionId|stringTypeI|UnorientedWorldsheetParityData|CrosscapStateBosonicData|TypeIClosedOpenProjectionData|TypeITadpoleCancellationData|TypeIAmplitudeNormalizationData|TypeIVacuumAmplitudeData|TypeIEffectiveActionData|TypeIBpsD1D5Data|TypeINonBpsD0Data|OrientifoldPlaneData|_via_source_claim|_via_assumption|Assumption-discharge' PhysicsLogic/StringTheory/TypeIOrientifolds.lean
check_has_matches "Type I orientifold lane derives O9/D9 tadpole cancellation count" 'theorem\s+typeI_tadpole_cancel_iff_d9_count_eq_32\b' PhysicsLogic/StringTheory/TypeIOrientifolds.lean
check_has_matches "Type I orientifold lane derives SO32 Chan-Paton dimension from tadpole" 'theorem\s+typeI_so32_dimension_from_tadpole\b' PhysicsLogic/StringTheory/TypeIOrientifolds.lean
check_has_matches "Type I orientifold lane derives one-loop topology Euler characteristic" 'theorem\s+typeI_oneLoopTopologies_have_zero_eulerCharacteristic\b' PhysicsLogic/StringTheory/TypeIOrientifolds.lean
check_has_matches "Type I orientifold lane derives RR projection survival criterion" 'theorem\s+typeI_rr_projection_survives_iff_twoForm\b' PhysicsLogic/StringTheory/TypeIOrientifolds.lean
check_has_matches "Type I orientifold lane derives O9/two-O8 charge conservation" 'theorem\s+o9Minus_charge_equals_two_o8Minus_charges\b' PhysicsLogic/StringTheory/TypeIOrientifolds.lean
check_no_matches "Type I orientifold retired assumption ids are absent" 'stringTypeI|stringOrientifoldPlane' PhysicsLogic/Assumptions.lean ASSUMPTIONS.md PhysicsLogicTest.lean
check_has_matches "Wilson-line/confinement packages require source claims" 'StringSourceClaim' PhysicsLogic/StringTheory/WilsonLinesConfinement.lean
check_no_matches "Superstring quantization has no retired source-claim packages" 'StringSourceClaim|AssumptionId|stringSuperstring|SuperPolyakovGaugeData|SuperPolyakovGaugePackage|SuperconformalGhostData|SuperconformalGhostPackage|PictureNumberData|PictureNumberPackage|TypeIIGsoProjectionData|TypeIIGsoProjectionPackage|SuperBRSTCurrentData|SuperBRSTCurrentPackage|SuperWeylCriticalityData|SuperWeylCriticalityPackage|SuperCriticalDimensionCondition|SuperBRSTNilpotentInCriticalDimension|SuperstringSiegelConstraintData|SuperstringSiegelConstraintPackage|SuperstringPhysicalStateData|SuperstringPhysicalCohomologyPackage|SuperstringOcqRepresentativePackage|SuperstringMassSpectrumData|SuperstringMassSpectrumPackage|MasslessNSNSData|MasslessRRData|MasslessFermionicData|SuperstringMasslessSectorData|SuperstringQuantizationConsistencyData|SpacetimeSupersymmetryAlgebraData|SpacetimeSupersymmetryAlgebraPackage|_via_source_claim|_via_assumption|Assumption-discharge' PhysicsLogic/StringTheory/SuperstringQuantization.lean
check_has_matches "Superstring quantization derives RNS critical dimension" 'theorem\s+rns_totalC_zero_iff_dimension_ten\b' PhysicsLogic/StringTheory/SuperstringQuantization.lean
check_has_matches "Superstring quantization derives NS half-level masslessness" 'theorem\s+neveuSchwarz_half_level_is_massless\b' PhysicsLogic/StringTheory/SuperstringQuantization.lean
check_has_matches "Superstring quantization derives Type-IIB chirality criterion" 'theorem\s+typeIIGSOChoice_chiral_iff_iib\b' PhysicsLogic/StringTheory/SuperstringQuantization.lean
check_has_matches "Superstring quantization derives closed level-zero mass criterion" 'theorem\s+closedRNSMassSq_zero_iff_level_zero\b' PhysicsLogic/StringTheory/SuperstringQuantization.lean
check_has_matches "Superstring quantization derives exact BRST states are closed" 'theorem\s+superBRST_exact_is_closed\b' PhysicsLogic/StringTheory/SuperstringQuantization.lean
check_no_matches "Superstring quantization retired assumption ids are absent" 'stringSuperstring(Polyakov|Ghost|Picture|TypeII|Brst|Siegel|Physical|Ocq|Mass|Spacetime)' PhysicsLogic/Assumptions.lean ASSUMPTIONS.md
check_has_matches "Superstring explicit-computation packages require source claims" 'StringSourceClaim' PhysicsLogic/StringTheory/SuperstringExplicitComputations.lean
check_has_matches "AdS/CFT packages require source claims" 'StringSourceClaim' PhysicsLogic/StringTheory/AdSCFT.lean
check_no_matches "Singularity/CFT bridge wrapper layer remains retired" '^(structure|def|theorem|lemma)\s+.*(Bridge(Data|Package)|_bridge_package|from_packages)' PhysicsLogic/StringTheory/SingularityCFTBridge.lean
check_has_matches "AdS5 integrability packages require source claims" 'StringSourceClaim' PhysicsLogic/StringTheory/AdS5Integrability.lean
check_has_matches "AdS5 mirror/TBA/QSC packages require source claims" 'StringSourceClaim' PhysicsLogic/StringTheory/AdS5MirrorTBAQSC.lean
check_has_matches "Geometric singularity packages require source claims" 'StringSourceClaim' PhysicsLogic/StringTheory/GeometricSingularities.lean
check_has_matches "AdS3/CFT2 packages require source claims" 'StringSourceClaim' PhysicsLogic/StringTheory/AdS3CFT2.lean
check_no_matches "AdS3/CFT2 bridge wrapper layer remains retired" '^(structure|def|theorem|lemma)\s+.*(Bridge(Data|Package)|_bridge_package|from_packages)' PhysicsLogic/StringTheory/AdS3CFTBridge.lean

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
