import PhysicsLogic.Framework.EffectiveRangeBoundStateExtraction
import PhysicsLogic.Framework.LargeScatteringLengthResummation
import PhysicsLogic.Philosophy.Measurement
import Mathlib.Tactic.NormNum

/-!
Journal p. 28, equations (6.5)-(6.6): the epithermal cross section is a
spin-weighted mean of squared lengths, whereas the coherent amplitude is
twice the spin-weighted mean of lengths. The physical sign branch selects
one root. These equations reduce ideal values or reported central values;
they do not turn finite-accuracy measurements into exact physical knowledge.
Journal pp. 27-29: the selected length and binding momentum then give the
shape-independent range estimate via (5.3). The experimental qualification
of that estimate remains separate from its arithmetic and rounding error.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace PhysicsLogic.Papers.BlattJackson1949.ThresholdExtraction

open PhysicsLogic.Philosophy.Measurement
open PhysicsLogic.Framework

noncomputable section

structure Lengths where
  triplet : Real
  singlet : Real

def crossSection (lengths : Lengths) : Real :=
  (3 / 4 : Real) * (4 * Real.pi * lengths.triplet ^ 2) +
    (1 / 4 : Real) * (4 * Real.pi * lengths.singlet ^ 2)

def coherentAmplitude (lengths : Lengths) : Real :=
  2 * ((3 / 4 : Real) * lengths.triplet + (1 / 4 : Real) * lengths.singlet)

def PhysicalSignBranch (lengths : Lengths) : Prop :=
  0 < lengths.triplet ∧ lengths.singlet < 0

def centralTriplet (record : Real × Real) : Real :=
  record.2 / 2 + Real.sqrt ((record.1 / Real.pi - record.2 ^ 2) / 12)

def records : RecordAccessContext Lengths Unit (Real × Real) Real where
  admissible := PhysicalSignBranch
  recordAt := fun _ lengths => (crossSection lengths, coherentAmplitude lengths)
  valueAt := Lengths.triplet

theorem the_source_moments_retain_the_squared_channel_difference (lengths : Lengths) :
    (crossSection lengths / Real.pi - coherentAmplitude lengths ^ 2) / 12 =
      ((lengths.triplet - lengths.singlet) / 4) ^ 2 := by
  dsimp [crossSection, coherentAmplitude]
  field_simp [Real.pi_ne_zero]
  ring

theorem the_selected_branch_calibrates_the_triplet_decoder
    (lengths : Lengths) (branch : PhysicalSignBranch lengths) :
    centralTriplet (records.recordAt () lengths) = lengths.triplet := by
  change coherentAmplitude lengths / 2 +
    Real.sqrt ((crossSection lengths / Real.pi - coherentAmplitude lengths ^ 2) / 12) = _
  rw [the_source_moments_retain_the_squared_channel_difference,
    Real.sqrt_sq (show 0 ≤ (lengths.triplet - lengths.singlet) / 4 by
      rcases branch with ⟨positive, negative⟩
      linarith)]
  dsimp [coherentAmplitude]
  ring

theorem exact_selected_records_determine_the_central_triplet
    (lengths : Lengths) (branch : PhysicalSignBranch lengths) :
    records.RecordDeterminesValueAt () (records.recordAt () lengths) lengths.triplet :=
  records.calibrated_decoder_determines_record_value () centralTriplet
    the_selected_branch_calibrates_the_triplet_decoder lengths branch

theorem the_same_two_records_determine_both_lengths_on_the_selected_branch
    (first second : Lengths) (firstBranch : PhysicalSignBranch first)
    (secondBranch : PhysicalSignBranch second)
    (same : records.recordAt () first = records.recordAt () second) : first = second := by
  have triplet : first.triplet = second.triplet := by
    rw [← the_selected_branch_calibrates_the_triplet_decoder first firstBranch,
      same, the_selected_branch_calibrates_the_triplet_decoder second secondBranch]
  have coherent := congrArg Prod.snd same
  change coherentAmplitude first = coherentAmplitude second at coherent
  have singlet : first.singlet = second.singlet := by
    dsimp [coherentAmplitude] at coherent
    linarith
  cases first
  cases second
  simp_all

structure Readout where
  epithermalCentral : Real
  coherentCentral : Real
  bindingMomentumCentral : Real
  rangeRoundingBudget : Real

def Readout.record (readout : Readout) : Real × Real :=
  (readout.epithermalCentral, readout.coherentCentral)

def Readout.tripletCentral (readout : Readout) : Real := centralTriplet readout.record

def Readout.rangeCentral (readout : Readout) : Real :=
  NeutralBoundState.extractedRange readout.tripletCentral⁻¹ readout.bindingMomentumCentral

/-- Numerical reduction supplies raw scalar equations, not identifiability. -/
def Readout.ArithmeticReductionAt (readout : Readout) (reportedRange : Real) : Prop :=
  0 < readout.bindingMomentumCentral ∧ 0 ≤ readout.rangeRoundingBudget ∧
    ∃ lengths, PhysicalSignBranch lengths ∧
      crossSection lengths = readout.epithermalCentral ∧
      coherentAmplitude lengths = readout.coherentCentral ∧
      |reportedRange - NeutralBoundState.extractedRange lengths.triplet⁻¹
        readout.bindingMomentumCentral| ≤ readout.rangeRoundingBudget

/-- This identifies a central-value reduction, not the actual finite-error range. -/
def Readout.ExtractedAt (readout : Readout) (reportedRange : Real) : Prop :=
  0 < readout.bindingMomentumCentral ∧ 0 ≤ readout.rangeRoundingBudget ∧
    records.RecordDeterminesValueAt () readout.record readout.tripletCentral ∧
      |reportedRange - readout.rangeCentral| ≤ readout.rangeRoundingBudget

theorem arithmetic_inputs_derive_a_unique_central_range
    (readout : Readout) (reportedRange : Real)
    (inputs : readout.ArithmeticReductionAt reportedRange) :
    readout.ExtractedAt reportedRange := by
  rcases inputs with ⟨bindingPositive, budgetNonnegative, lengths, branch, rate, coherent, rounded⟩
  have same : records.recordAt () lengths = readout.record := Prod.ext rate coherent
  have decoded : readout.tripletCentral = lengths.triplet := by
    change centralTriplet readout.record = _
    rw [← same]
    exact the_selected_branch_calibrates_the_triplet_decoder lengths branch
  refine ⟨bindingPositive, budgetNonnegative, ?_, ?_⟩
  · rw [decoded, ← same]
    exact exact_selected_records_determine_the_central_triplet lengths branch
  · simpa [Readout.rangeCentral, decoded] using rounded

theorem an_extracted_central_range_retains_its_arithmetic_inputs
    (readout : Readout) (reportedRange : Real)
    (extracted : readout.ExtractedAt reportedRange) :
    readout.ArithmeticReductionAt reportedRange := by
  rcases extracted with ⟨bindingPositive, budgetNonnegative, determined, rounded⟩
  obtain ⟨lengths, branch, same⟩ := determined.1
  have value : lengths.triplet = readout.tripletCentral := determined.2 lengths ⟨branch, same⟩
  refine ⟨bindingPositive, budgetNonnegative, lengths, branch,
    congrArg Prod.fst same, congrArg Prod.snd same, ?_⟩
  simpa [Readout.rangeCentral, value] using rounded

theorem extracted_central_range_retains_the_shared_inverse_bound_formula
    (readout : Readout) (reportedRange : Real)
    (extracted : readout.ExtractedAt reportedRange) :
    |reportedRange - 2 * (readout.bindingMomentumCentral - readout.tripletCentral⁻¹) /
      readout.bindingMomentumCentral ^ 2| ≤ readout.rangeRoundingBudget :=
  extracted.2.2.2

/-- Rounding and the bound-state truncation residual are distinct errors. -/
theorem reported_range_error_combines_rounding_and_binding_residual
    (readout : Readout) (reportedRange effectiveRange residualBound : Real)
    (extracted : readout.ExtractedAt reportedRange)
    (controlled : |NeutralBoundState.effectiveRangeResidual readout.tripletCentral⁻¹
      effectiveRange readout.bindingMomentumCentral| ≤ residualBound) :
    |reportedRange - effectiveRange| ≤ readout.rangeRoundingBudget +
      2 / readout.bindingMomentumCentral ^ 2 * residualBound := by
  have modelError := NeutralBoundState.controlled_binding_residual_bounds_range_error
    readout.tripletCentral⁻¹ effectiveRange readout.bindingMomentumCentral residualBound
    extracted.1 controlled
  exact (abs_sub_le reportedRange readout.rangeCentral effectiveRange).trans
    (add_le_add extracted.2.2.2 modelError)

namespace Countermodels

def physicalLengths : Lengths := ⟨2, -10⟩
def otherRoot : Lengths := ⟨-4, 8⟩
def sameRateLengths : Lengths := ⟨4, -8⟩

theorem the_two_source_equations_alone_do_not_select_the_triplet_root :
    records.recordAt () physicalLengths = records.recordAt () otherRoot ∧
      physicalLengths.triplet ≠ otherRoot.triplet ∧
      PhysicalSignBranch physicalLengths ∧ ¬PhysicalSignBranch otherRoot := by
  norm_num [records, crossSection, coherentAmplitude, PhysicalSignBranch,
    physicalLengths, otherRoot]
  ring

theorem rate_data_alone_fail_even_on_the_physical_sign_branch :
    PhysicalSignBranch physicalLengths ∧ PhysicalSignBranch sameRateLengths ∧
      crossSection physicalLengths = crossSection sameRateLengths ∧
      coherentAmplitude physicalLengths ≠ coherentAmplitude sameRateLengths ∧
      physicalLengths.triplet ≠ sameRateLengths.triplet := by
  norm_num [PhysicalSignBranch, crossSection, coherentAmplitude, physicalLengths, sameRateLengths]
  ring

def centralExample : Readout := ⟨112 * Real.pi, -2, 1, 0⟩

theorem the_complete_central_reduction_has_an_inhabited_instance :
    centralExample.ExtractedAt 1 := by
  apply arithmetic_inputs_derive_a_unique_central_range
  refine ⟨by norm_num [centralExample], by norm_num [centralExample], physicalLengths,
    by norm_num [PhysicalSignBranch, physicalLengths], ?_, ?_, ?_⟩
  · norm_num [crossSection, physicalLengths, centralExample]
    ring
  · norm_num [coherentAmplitude, physicalLengths, centralExample]
  · norm_num [NeutralBoundState.extractedRange, physicalLengths, centralExample]

theorem a_wrong_report_is_not_an_extracted_central_range :
    ¬centralExample.ExtractedAt 2 := by
  intro wrong
  have correct := the_complete_central_reduction_has_an_inhabited_instance
  have first := correct.2.2.2
  have second := wrong.2.2.2
  norm_num [centralExample] at first second
  linarith

def separateErrors : Readout := ⟨112 * Real.pi, -2, 8 / 15, 1 / 1000⟩

theorem rounding_and_model_error_can_both_be_nonzero :
    separateErrors.ExtractedAt (15 / 64 + 1 / 1000) ∧
      NeutralBoundState.effectiveRangeResidual (1 / 2) (15 / 64 - 1 / 100) (8 / 15) = 8 / 5625 := by
  refine ⟨?_, ?_⟩
  · apply arithmetic_inputs_derive_a_unique_central_range
    refine ⟨by norm_num [separateErrors], by norm_num [separateErrors], physicalLengths,
      by norm_num [PhysicalSignBranch, physicalLengths], ?_, ?_, ?_⟩
    · norm_num [crossSection, physicalLengths, separateErrors]
      ring
    · norm_num [coherentAmplitude, physicalLengths, separateErrors]
    · norm_num [NeutralBoundState.extractedRange, physicalLengths, separateErrors]
  · norm_num [NeutralBoundState.effectiveRangeResidual]

theorem the_total_error_can_exceed_both_component_budgets :
    |(15 / 64 + 1 / 1000 : Real) - (15 / 64 - 1 / 100)| = 11 / 1000 ∧
      ¬|(15 / 64 + 1 / 1000 : Real) - (15 / 64 - 1 / 100)| ≤ max (1 / 1000) (1 / 100) := by
  norm_num

end Countermodels

/-!
Journal p. 28, discussion after (6.8): the orthohydrogen contamination affects
the parahydrogen method, not the crystal method. The following additive
comparison makes the conditional inference explicit. A common offset is a
diagnostic alternative, not an assertion that the historical measurements
had such a bias. The noiseless controls below deliberately retain this one
uncontrolled calibration freedom; no stochastic independence is assumed.
-/
namespace CoherentComparison

structure Configuration where
  lengths : Lengths
  commonOffset : Real
  paraOnlyOffset : Real
  paraError : Real
  crystalError : Real

def Configuration.parahydrogen (configuration : Configuration) : Real :=
  coherentAmplitude configuration.lengths + configuration.commonOffset +
    configuration.paraOnlyOffset + configuration.paraError

def Configuration.crystal (configuration : Configuration) : Real :=
  coherentAmplitude configuration.lengths + configuration.commonOffset + configuration.crystalError

theorem comparing_methods_cancels_the_common_offset (configuration : Configuration) :
    configuration.parahydrogen - configuration.crystal =
      configuration.paraOnlyOffset + configuration.paraError - configuration.crystalError := by
  dsimp [Configuration.parahydrogen, Configuration.crystal]
  ring

theorem agreement_and_error_bounds_control_the_method_specific_contamination
    (configuration : Configuration) (agreement paraBound crystalBound : Real)
    (agree : |configuration.parahydrogen - configuration.crystal| ≤ agreement)
    (para : |configuration.paraError| ≤ paraBound)
    (crystal : |configuration.crystalError| ≤ crystalBound) :
    |configuration.paraOnlyOffset| ≤ agreement + paraBound + crystalBound := by
  rw [comparing_methods_cancels_the_common_offset] at agree
  rcases abs_le.mp agree with ⟨lower, upper⟩
  rcases abs_le.mp para with ⟨paraLower, paraUpper⟩
  rcases abs_le.mp crystal with ⟨crystalLower, crystalUpper⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem absolute_accuracy_additionally_requires_reference_control
    (configuration : Configuration) (agreement commonBound crystalBound : Real)
    (agree : |configuration.parahydrogen - configuration.crystal| ≤ agreement)
    (common : |configuration.commonOffset| ≤ commonBound)
    (crystal : |configuration.crystalError| ≤ crystalBound) :
    |configuration.parahydrogen - coherentAmplitude configuration.lengths| ≤
      agreement + commonBound + crystalBound := by
  rcases abs_le.mp agree with ⟨lower, upper⟩
  rcases abs_le.mp common with ⟨commonLower, commonUpper⟩
  rcases abs_le.mp crystal with ⟨crystalLower, crystalUpper⟩
  dsimp [Configuration.parahydrogen, Configuration.crystal] at *
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def Configuration.rangeValue (configuration : Configuration) (bindingMomentum : Real) : Real :=
  NeutralBoundState.extractedRange configuration.lengths.triplet⁻¹ bindingMomentum

def Configuration.phaseFunction (configuration : Configuration) (bindingMomentum momentum : Real) : Real :=
  -configuration.lengths.triplet⁻¹ + configuration.rangeValue bindingMomentum / 2 * momentum ^ 2

def Configuration.scatteringAmplitude (configuration : Configuration)
    (bindingMomentum momentum : Real) : Complex :=
  ElasticSWave.reducedAmplitude (configuration.phaseFunction bindingMomentum momentum) momentum

theorem the_real_phase_function_supplies_actual_elastic_scattering
    (configuration : Configuration) (bindingMomentum momentum : Real) (positive : 0 < momentum) :
    ElasticSWave.NonvacuousElasticSWaveAt (configuration.phaseFunction bindingMomentum momentum)
      momentum (configuration.scatteringAmplitude bindingMomentum momentum) :=
  ElasticSWave.real_effective_range_function_realizes_elastic_scattering _ _ positive

def Configuration.IdealComparisonAt (configuration : Configuration) (bindingMomentum : Real) : Prop :=
  PhysicalSignBranch configuration.lengths ∧ 0 < bindingMomentum ∧
    configuration.paraOnlyOffset = 0 ∧ configuration.paraError = 0 ∧ configuration.crystalError = 0

structure Readings where
  rate : Real
  parahydrogen : Real
  crystal : Real
  referenceOffset : Real

def records (bindingMomentum : Real) : RecordAccessContext Configuration Bool Readings Real where
  admissible := fun configuration => configuration.IdealComparisonAt bindingMomentum
  recordAt := fun referenceAccess configuration =>
    ⟨crossSection configuration.lengths, configuration.parahydrogen, configuration.crystal,
      if referenceAccess then configuration.commonOffset else 0⟩
  valueAt := fun configuration => configuration.rangeValue bindingMomentum

def calibratedRange (bindingMomentum : Real) (readings : Readings) : Real :=
  NeutralBoundState.extractedRange
    (centralTriplet (readings.rate, readings.crystal - readings.referenceOffset))⁻¹ bindingMomentum

theorem the_reference_corrected_amplitude_calibrates_the_range
    (bindingMomentum : Real) (configuration : Configuration)
    (ideal : configuration.IdealComparisonAt bindingMomentum) :
    calibratedRange bindingMomentum ((records bindingMomentum).recordAt true configuration) =
      configuration.rangeValue bindingMomentum := by
  rcases ideal with ⟨branch, _positive, _paraOnly, _paraError, crystalZero⟩
  have corrected : configuration.crystal - configuration.commonOffset =
      coherentAmplitude configuration.lengths := by
    simp [Configuration.crystal, crystalZero]
  have decoded : centralTriplet (crossSection configuration.lengths,
      coherentAmplitude configuration.lengths) = configuration.lengths.triplet :=
    the_selected_branch_calibrates_the_triplet_decoder configuration.lengths branch
  change NeutralBoundState.extractedRange
    (centralTriplet (crossSection configuration.lengths,
      configuration.crystal - configuration.commonOffset))⁻¹ bindingMomentum = _
  rw [corrected, decoded]
  rfl

theorem reference_access_determines_the_selected_range
    (bindingMomentum : Real) (configuration : Configuration)
    (ideal : configuration.IdealComparisonAt bindingMomentum) :
    (records bindingMomentum).RecordDeterminesValueAt true
      ((records bindingMomentum).recordAt true configuration) (configuration.rangeValue bindingMomentum) :=
  (records bindingMomentum).calibrated_decoder_determines_record_value true
    (calibratedRange bindingMomentum)
    (the_reference_corrected_amplitude_calibrates_the_range bindingMomentum) configuration ideal

theorem reference_access_refines_the_two_method_record (bindingMomentum : Real) :
    (records bindingMomentum).RecordsRefineAt true false := by
  intro first second _firstAllowed _secondAllowed same
  have rate := congrArg Readings.rate same
  have para := congrArg Readings.parahydrogen same
  have crystal := congrArg Readings.crystal same
  change (⟨crossSection first.lengths, first.parahydrogen, first.crystal, 0⟩ : Readings) =
    ⟨crossSection second.lengths, second.parahydrogen, second.crystal, 0⟩
  change crossSection first.lengths = crossSection second.lengths at rate
  change first.parahydrogen = second.parahydrogen at para
  change first.crystal = second.crystal at crystal
  rw [rate, para, crystal]

namespace Countermodels

def calibrated : Configuration := ⟨⟨2, -10⟩, 0, 0, 0, 0⟩
def sharedBias : Configuration := ⟨⟨466 / 217, -2150 / 217⟩, -58 / 217, 0, 0, 0⟩
def bindingMomentum : Real := 8 / 15

theorem the_two_candidates_have_the_same_reported_data :
    calibrated.IdealComparisonAt bindingMomentum ∧
      sharedBias.IdealComparisonAt bindingMomentum ∧
      (records bindingMomentum).recordAt false calibrated =
        (records bindingMomentum).recordAt false sharedBias ∧
      calibrated.parahydrogen = calibrated.crystal ∧
      sharedBias.parahydrogen = sharedBias.crystal := by
  refine ⟨by norm_num [Configuration.IdealComparisonAt, PhysicalSignBranch, calibrated, bindingMomentum],
    by norm_num [Configuration.IdealComparisonAt, PhysicalSignBranch, sharedBias, bindingMomentum],
    ?_, ?_, ?_⟩
  · change (⟨crossSection calibrated.lengths, calibrated.parahydrogen, calibrated.crystal, 0⟩ : Readings) =
      ⟨crossSection sharedBias.lengths, sharedBias.parahydrogen, sharedBias.crystal, 0⟩
    congr 1
    · norm_num [crossSection, calibrated, sharedBias]
      ring
    · norm_num [Configuration.parahydrogen, coherentAmplitude, calibrated, sharedBias]
    · norm_num [Configuration.crystal, coherentAmplitude, calibrated, sharedBias]
  · norm_num [Configuration.parahydrogen, Configuration.crystal, calibrated]
  · norm_num [Configuration.parahydrogen, Configuration.crystal, sharedBias]

theorem the_same_binding_momentum_leaves_distinct_positive_ranges :
    calibrated.rangeValue bindingMomentum = 15 / 64 ∧
      sharedBias.rangeValue bindingMomentum = 7095 / 14912 ∧
      calibrated.rangeValue bindingMomentum ≠ sharedBias.rangeValue bindingMomentum ∧
      0 < calibrated.rangeValue bindingMomentum ∧ 0 < sharedBias.rangeValue bindingMomentum := by
  norm_num [Configuration.rangeValue, NeutralBoundState.extractedRange,
    calibrated, sharedBias, bindingMomentum]

theorem both_candidates_retain_the_zero_residual_and_small_range_branch :
    ∀ candidate ∈ [calibrated, sharedBias],
      NeutralBoundState.effectiveRangeResidual candidate.lengths.triplet⁻¹
        (candidate.rangeValue bindingMomentum) bindingMomentum = 0 ∧
      candidate.rangeValue bindingMomentum * candidate.lengths.triplet⁻¹ ≤ 1 / 4 ∧
      bindingMomentum ≤ 2 * candidate.lengths.triplet⁻¹ := by
  intro candidate member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  <;> norm_num [NeutralBoundState.effectiveRangeResidual, Configuration.rangeValue,
    NeutralBoundState.extractedRange, calibrated, sharedBias, bindingMomentum]

theorem the_agreeing_methods_do_not_determine_the_range :
    ¬∃ value, (records bindingMomentum).RecordDeterminesValueAt false
      ((records bindingMomentum).recordAt false calibrated) value :=
  (records bindingMomentum).ambiguous_record_does_not_determine_a_value false calibrated sharedBias
    the_two_candidates_have_the_same_reported_data.1
    the_two_candidates_have_the_same_reported_data.2.1
    the_two_candidates_have_the_same_reported_data.2.2.1
    the_same_binding_momentum_leaves_distinct_positive_ranges.2.2.1

theorem absolute_calibration_distinguishes_the_same_two_candidates :
    (records bindingMomentum).RecordDeterminesValueAt true
      ((records bindingMomentum).recordAt true calibrated) (calibrated.rangeValue bindingMomentum) ∧
    (records bindingMomentum).RecordDeterminesValueAt true
      ((records bindingMomentum).recordAt true sharedBias) (sharedBias.rangeValue bindingMomentum) :=
  ⟨reference_access_determines_the_selected_range _ _ the_two_candidates_have_the_same_reported_data.1,
    reference_access_determines_the_selected_range _ _ the_two_candidates_have_the_same_reported_data.2.1⟩

theorem agreement_controls_the_specific_error_but_not_the_common_error :
    |sharedBias.paraOnlyOffset| ≤ 0 ∧ sharedBias.commonOffset ≠ 0 := by
  refine ⟨?_, by norm_num [sharedBias]⟩
  have bound := agreement_and_error_bounds_control_the_method_specific_contamination sharedBias 0 0 0
    (by rw [the_two_candidates_have_the_same_reported_data.2.2.2.2]; norm_num)
    (by norm_num [sharedBias]) (by norm_num [sharedBias])
  simpa using bound

theorem actual_elastic_phase_functions_are_not_identified_by_these_records :
    (∀ momentum : Real, 0 < momentum →
      ElasticSWave.NonvacuousElasticSWaveAt (calibrated.phaseFunction bindingMomentum momentum)
        momentum (calibrated.scatteringAmplitude bindingMomentum momentum) ∧
      ElasticSWave.NonvacuousElasticSWaveAt (sharedBias.phaseFunction bindingMomentum momentum)
        momentum (sharedBias.scatteringAmplitude bindingMomentum momentum)) ∧
      calibrated.phaseFunction bindingMomentum 1 ≠ sharedBias.phaseFunction bindingMomentum 1 := by
  refine ⟨fun momentum positive =>
    ⟨the_real_phase_function_supplies_actual_elastic_scattering _ _ _ positive,
      the_real_phase_function_supplies_actual_elastic_scattering _ _ _ positive⟩, ?_⟩
  norm_num [Configuration.phaseFunction, Configuration.rangeValue, NeutralBoundState.extractedRange,
    calibrated, sharedBias, bindingMomentum]

def centralReadout : Readout := ⟨112 * Real.pi, -2, bindingMomentum, 0⟩

theorem the_nominal_readout_still_has_a_unique_central_reduction :
    centralReadout.ExtractedAt (15 / 64) ∧ centralReadout.tripletCentral = 2 := by
  have branch : PhysicalSignBranch calibrated.lengths :=
    the_two_candidates_have_the_same_reported_data.1.1
  have same : ThresholdExtraction.records.recordAt () calibrated.lengths = centralReadout.record := by
    apply Prod.ext
    · change crossSection calibrated.lengths = centralReadout.epithermalCentral
      norm_num [crossSection, calibrated, centralReadout]
      ring
    · change coherentAmplitude calibrated.lengths = centralReadout.coherentCentral
      norm_num [coherentAmplitude, calibrated, centralReadout]
  have decoded := the_selected_branch_calibrates_the_triplet_decoder calibrated.lengths branch
  rw [same] at decoded
  refine ⟨?_, decoded⟩
  apply arithmetic_inputs_derive_a_unique_central_range
  refine ⟨by norm_num [centralReadout, bindingMomentum], by norm_num [centralReadout],
    calibrated.lengths, branch, congrArg Prod.fst same, congrArg Prod.snd same, ?_⟩
  norm_num [centralReadout, bindingMomentum, calibrated, NeutralBoundState.extractedRange]

theorem a_correct_central_reduction_does_not_supply_absolute_calibration :
    (centralReadout.ExtractedAt (15 / 64) ∧
      crossSection sharedBias.lengths = centralReadout.epithermalCentral ∧
      sharedBias.parahydrogen = centralReadout.coherentCentral ∧
      sharedBias.crystal = centralReadout.coherentCentral) ∧
      centralReadout.tripletCentral⁻¹ ≠ sharedBias.lengths.triplet⁻¹ := by
  refine ⟨⟨the_nominal_readout_still_has_a_unique_central_reduction.1, ?_, ?_, ?_⟩, ?_⟩
  · norm_num [crossSection, sharedBias, centralReadout]
    ring
  · norm_num [Configuration.parahydrogen, coherentAmplitude, sharedBias, centralReadout]
  · norm_num [Configuration.crystal, coherentAmplitude, sharedBias, centralReadout]
  · rw [the_nominal_readout_still_has_a_unique_central_reduction.2]
    norm_num [sharedBias]

end Countermodels

end CoherentComparison

/-!
Journal pp. 28-29: finite reported input errors are not zero-error calibration.
These conservative interval enclosures are conditional on bounds for the
actual input errors. They do not reproduce the historical graphical fit or
assign a sampling distribution to the quoted uncertainties.
-/
namespace FiniteAccuracy

structure Box where
  rateLower : Real
  rateUpper : Real
  coherentLower : Real
  coherentUpper : Real
  momentumLower : Real
  momentumUpper : Real

def Box.tripletLower (box : Box) : Real := centralTriplet (box.rateLower, box.coherentLower)
def Box.tripletUpper (box : Box) : Real := centralTriplet (box.rateUpper, box.coherentUpper)

def Box.Contains (box : Box) (lengths : Lengths) (momentum : Real) : Prop :=
  PhysicalSignBranch lengths ∧
    box.rateLower ≤ crossSection lengths ∧ crossSection lengths ≤ box.rateUpper ∧
    box.coherentLower ≤ coherentAmplitude lengths ∧ coherentAmplitude lengths ≤ box.coherentUpper ∧
    box.momentumLower ≤ momentum ∧ momentum ≤ box.momentumUpper

/-- A sufficient domain for a conservative positive-denominator enclosure. -/
def Box.Regular (box : Box) : Prop :=
  box.coherentUpper ≤ 0 ∧ 0 < box.tripletLower ∧ 0 < box.momentumLower ∧
    box.tripletLower⁻¹ ≤ box.momentumLower

def Box.rangeLower (box : Box) : Real :=
  2 * (box.momentumLower - box.tripletLower⁻¹) / box.momentumUpper ^ 2

def Box.rangeUpper (box : Box) : Real :=
  2 * (box.momentumUpper - box.tripletUpper⁻¹) / box.momentumLower ^ 2

theorem negative_coherent_inputs_order_the_selected_decoder
    (rateLow rateHigh coherentLow coherentHigh : Real)
    (rates : rateLow ≤ rateHigh) (amplitudes : coherentLow ≤ coherentHigh)
    (negative : coherentHigh ≤ 0) :
    centralTriplet (rateLow, coherentLow) ≤ centralTriplet (rateHigh, coherentHigh) := by
  have rateBound := div_le_div_of_nonneg_right rates Real.pi_pos.le
  have squares : coherentHigh ^ 2 ≤ coherentLow ^ 2 := by
    nlinarith [sq_nonneg (coherentHigh - coherentLow)]
  have radicands : (rateLow / Real.pi - coherentLow ^ 2) / 12 ≤
      (rateHigh / Real.pi - coherentHigh ^ 2) / 12 := by linarith
  exact add_le_add (div_le_div_of_nonneg_right amplitudes (by norm_num))
    (Real.sqrt_le_sqrt radicands)

theorem accepted_inputs_bound_the_actual_triplet_length
    (box : Box) (lengths : Lengths) (momentum : Real)
    (regular : box.Regular) (within : box.Contains lengths momentum) :
    box.tripletLower ≤ lengths.triplet ∧ lengths.triplet ≤ box.tripletUpper := by
  have decoded := the_selected_branch_calibrates_the_triplet_decoder lengths within.1
  change centralTriplet (crossSection lengths, coherentAmplitude lengths) = lengths.triplet at decoded
  constructor
  · have bound := negative_coherent_inputs_order_the_selected_decoder _ _ _ _
      within.2.1 within.2.2.2.1 (within.2.2.2.2.1.trans regular.1)
    simpa [Box.tripletLower, decoded] using bound
  · have bound := negative_coherent_inputs_order_the_selected_decoder _ _ _ _
      within.2.2.1 within.2.2.2.2.1 regular.1
    simpa [Box.tripletUpper, decoded] using bound

theorem accepted_inputs_enclose_the_nonlinear_range
    (box : Box) (lengths : Lengths) (momentum : Real)
    (regular : box.Regular) (within : box.Contains lengths momentum) :
    box.rangeLower ≤ NeutralBoundState.extractedRange lengths.triplet⁻¹ momentum ∧
      NeutralBoundState.extractedRange lengths.triplet⁻¹ momentum ≤ box.rangeUpper := by
  have lengthsBound := accepted_inputs_bound_the_actual_triplet_length box lengths momentum regular within
  have momentumBound := within.2.2.2.2.2
  have positive := regular.2.2.1.trans_le momentumBound.1
  have upperPositive := positive.trans_le momentumBound.2
  have inverseLower : box.tripletUpper⁻¹ ≤ lengths.triplet⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le within.1.1 lengthsBound.2
  have inverseUpper : lengths.triplet⁻¹ ≤ box.tripletLower⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le regular.2.1 lengthsBound.1
  have numeratorLow : 0 ≤ 2 * (box.momentumLower - box.tripletLower⁻¹) := by
    linarith [regular.2.2.2]
  have numerator : 0 ≤ 2 * (momentum - lengths.triplet⁻¹) := by
    linarith [regular.2.2.2]
  have numeratorHigh : 0 ≤ 2 * (box.momentumUpper - box.tripletUpper⁻¹) := by
    linarith
  have squaresLow : box.momentumLower ^ 2 ≤ momentum ^ 2 := by
    exact (sq_le_sq₀ regular.2.2.1.le positive.le).mpr momentumBound.1
  have squaresHigh : momentum ^ 2 ≤ box.momentumUpper ^ 2 := by
    exact (sq_le_sq₀ positive.le upperPositive.le).mpr momentumBound.2
  constructor
  · change 2 * (box.momentumLower - box.tripletLower⁻¹) / box.momentumUpper ^ 2 ≤
      2 * (momentum - lengths.triplet⁻¹) / momentum ^ 2
    calc
      _ ≤ 2 * (box.momentumLower - box.tripletLower⁻¹) / momentum ^ 2 :=
        div_le_div_of_nonneg_left numeratorLow (sq_pos_of_pos positive) squaresHigh
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (sq_nonneg momentum)
  · change 2 * (momentum - lengths.triplet⁻¹) / momentum ^ 2 ≤
      2 * (box.momentumUpper - box.tripletUpper⁻¹) / box.momentumLower ^ 2
    calc
      _ ≤ 2 * (box.momentumUpper - box.tripletUpper⁻¹) / momentum ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (sq_nonneg momentum)
      _ ≤ _ := div_le_div_of_nonneg_left numeratorHigh (sq_pos_of_pos regular.2.2.1) squaresLow

structure Budgets where
  rate : Real
  coherent : Real
  momentum : Real

structure Configuration where
  lengths : Lengths
  momentum : Real
  rateError : Real
  coherentError : Real
  momentumError : Real

def records (budgets : Budgets) :
    RecordAccessContext Configuration Unit (Real × Real × Real) Real where
  admissible := fun configuration =>
    PhysicalSignBranch configuration.lengths ∧ 0 < configuration.momentum ∧
      |configuration.rateError| ≤ budgets.rate ∧
      |configuration.coherentError| ≤ budgets.coherent ∧
      |configuration.momentumError| ≤ budgets.momentum
  recordAt := fun _ configuration =>
    (crossSection configuration.lengths + configuration.rateError,
      coherentAmplitude configuration.lengths + configuration.coherentError,
      configuration.momentum + configuration.momentumError)
  valueAt := fun configuration =>
    NeutralBoundState.extractedRange configuration.lengths.triplet⁻¹ configuration.momentum

def reportedInputs (readout : Readout) : Real × Real × Real :=
  (readout.epithermalCentral, readout.coherentCentral, readout.bindingMomentumCentral)

def inputBox (readout : Readout) (budgets : Budgets) : Box where
  rateLower := readout.epithermalCentral - budgets.rate
  rateUpper := readout.epithermalCentral + budgets.rate
  coherentLower := readout.coherentCentral - budgets.coherent
  coherentUpper := readout.coherentCentral + budgets.coherent
  momentumLower := readout.bindingMomentumCentral - budgets.momentum
  momentumUpper := readout.bindingMomentumCentral + budgets.momentum

theorem a_compatible_record_places_the_physical_inputs_in_the_box
    (readout : Readout) (budgets : Budgets) (configuration : Configuration)
    (compatible : (records budgets).RecordFiberAt () (reportedInputs readout) configuration) :
    (inputBox readout budgets).Contains configuration.lengths configuration.momentum := by
  rcases compatible.1 with ⟨branch, _positive, rateError, coherentError, momentumError⟩
  have rate := congrArg Prod.fst compatible.2
  have coherent := congrArg (fun reading : Real × Real × Real => reading.2.1) compatible.2
  have momentum := congrArg (fun reading : Real × Real × Real => reading.2.2) compatible.2
  change crossSection configuration.lengths + configuration.rateError = readout.epithermalCentral at rate
  change coherentAmplitude configuration.lengths + configuration.coherentError = readout.coherentCentral at coherent
  change configuration.momentum + configuration.momentumError = readout.bindingMomentumCentral at momentum
  rcases abs_le.mp rateError with ⟨rateLow, rateHigh⟩
  rcases abs_le.mp coherentError with ⟨coherentLow, coherentHigh⟩
  rcases abs_le.mp momentumError with ⟨momentumLow, momentumHigh⟩
  refine ⟨branch, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [inputBox] <;> linarith

theorem an_inhabited_finite_accuracy_record_constrains_the_range
    (readout : Readout) (budgets : Budgets) (regular : (inputBox readout budgets).Regular)
    (realized : ∃ configuration, (records budgets).RecordFiberAt () (reportedInputs readout) configuration) :
    (records budgets).RecordConstrainsValueAt () (reportedInputs readout)
      (fun range => (inputBox readout budgets).rangeLower ≤ range ∧
        range ≤ (inputBox readout budgets).rangeUpper) := by
  refine ⟨realized, ?_⟩
  intro configuration compatible
  exact accepted_inputs_enclose_the_nonlinear_range _ _ _ regular
    (a_compatible_record_places_the_physical_inputs_in_the_box readout budgets configuration compatible)

theorem a_controlled_model_error_enlarges_the_input_enclosure
    (box : Box) (lengths : Lengths) (momentum effectiveRange errorBudget : Real)
    (regular : box.Regular) (within : box.Contains lengths momentum)
    (controlled : |NeutralBoundState.extractedRange lengths.triplet⁻¹ momentum - effectiveRange| ≤ errorBudget) :
    box.rangeLower - errorBudget ≤ effectiveRange ∧ effectiveRange ≤ box.rangeUpper + errorBudget := by
  have enclosure := accepted_inputs_enclose_the_nonlinear_range box lengths momentum regular within
  have error := abs_le.mp controlled
  constructor <;> linarith [enclosure.1, enclosure.2, error.1, error.2]


namespace Countermodels

def readout : Readout := ⟨5681 / 50 * Real.pi, -39 / 20, 13 / 25, 0⟩
def budgets : Budgets := ⟨81 / 50 * Real.pi, 1 / 20, 1 / 100⟩
def lowerLengths : Lengths := ⟨2, -10⟩
def upperLengths : Lengths := ⟨21 / 10, -101 / 10⟩
def first : Configuration := ⟨lowerLengths, 51 / 100, 81 / 50 * Real.pi, 1 / 20, 1 / 100⟩
def second : Configuration := ⟨upperLengths, 53 / 100, -81 / 50 * Real.pi, -1 / 20, -1 / 100⟩

theorem the_source_decoder_certifies_both_interval_endpoints :
    (inputBox readout budgets).tripletLower = 2 ∧
      (inputBox readout budgets).tripletUpper = 21 / 10 ∧
      (inputBox readout budgets).Regular := by
  have lower := the_selected_branch_calibrates_the_triplet_decoder lowerLengths
    (by norm_num [PhysicalSignBranch, lowerLengths])
  have upper := the_selected_branch_calibrates_the_triplet_decoder upperLengths
    (by norm_num [PhysicalSignBranch, upperLengths])
  have lowerRecord : (inputBox readout budgets).rateLower = crossSection lowerLengths ∧
      (inputBox readout budgets).coherentLower = coherentAmplitude lowerLengths := by
    norm_num [inputBox, readout, budgets, crossSection, coherentAmplitude, lowerLengths]
    ring
  have upperRecord : (inputBox readout budgets).rateUpper = crossSection upperLengths ∧
      (inputBox readout budgets).coherentUpper = coherentAmplitude upperLengths := by
    norm_num [inputBox, readout, budgets, crossSection, coherentAmplitude, upperLengths]
    ring
  have low : (inputBox readout budgets).tripletLower = 2 := by
    unfold Box.tripletLower
    rw [lowerRecord.1, lowerRecord.2]
    exact lower
  have high : (inputBox readout budgets).tripletUpper = 21 / 10 := by
    unfold Box.tripletUpper
    rw [upperRecord.1, upperRecord.2]
    exact upper
  refine ⟨low, high, ?_⟩
  unfold Box.Regular
  rw [low]
  norm_num [inputBox, readout, budgets]

theorem both_candidates_realize_the_same_finite_accuracy_record :
    (records budgets).RecordFiberAt () (reportedInputs readout) first ∧
      (records budgets).RecordFiberAt () (reportedInputs readout) second := by
  constructor
  all_goals
    constructor
    · norm_num [records, PhysicalSignBranch, first, second, lowerLengths, upperLengths, budgets,
        abs_mul, abs_of_pos Real.pi_pos]
    · apply Prod.ext
      · change crossSection _ + _ = readout.epithermalCentral
        norm_num [crossSection, first, second, lowerLengths, upperLengths, readout]
        ring
      · apply Prod.ext <;>
          norm_num [records, reportedInputs, coherentAmplitude, first, second,
            lowerLengths, upperLengths, readout]

theorem all_three_observation_errors_are_nonzero :
    first.rateError ≠ 0 ∧ first.coherentError ≠ 0 ∧ first.momentumError ≠ 0 ∧
      second.rateError ≠ 0 ∧ second.coherentError ≠ 0 ∧ second.momentumError ≠ 0 := by
  norm_num [first, second, Real.pi_ne_zero]

theorem the_conservative_enclosure_has_nonzero_width :
    (inputBox readout budgets).rangeLower = 200 / 2809 ∧
      (inputBox readout budgets).rangeUpper = 22600 / 54621 ∧
      (inputBox readout budgets).rangeLower < (inputBox readout budgets).rangeUpper := by
  dsimp [Box.rangeLower, Box.rangeUpper]
  rw [the_source_decoder_certifies_both_interval_endpoints.1,
    the_source_decoder_certifies_both_interval_endpoints.2.1]
  norm_num [inputBox, readout, budgets]

theorem finite_input_errors_constrain_but_do_not_determine_the_range :
    (records budgets).RecordConstrainsValueAt () (reportedInputs readout)
      (fun range => 200 / 2809 ≤ range ∧ range ≤ 22600 / 54621) ∧
      ¬∃ range, (records budgets).RecordDeterminesValueAt () (reportedInputs readout) range := by
  constructor
  · have bounded := an_inhabited_finite_accuracy_record_constrains_the_range readout budgets
      the_source_decoder_certifies_both_interval_endpoints.2.2
      ⟨first, both_candidates_realize_the_same_finite_accuracy_record.1⟩
    simpa only [the_conservative_enclosure_has_nonzero_width.1,
      the_conservative_enclosure_has_nonzero_width.2.1] using bounded
  · have ambiguity := (records budgets).ambiguous_record_does_not_determine_a_value
      () first second both_candidates_realize_the_same_finite_accuracy_record.1.1
      both_candidates_realize_the_same_finite_accuracy_record.2.1
      (both_candidates_realize_the_same_finite_accuracy_record.1.2.trans
        both_candidates_realize_the_same_finite_accuracy_record.2.2.symm)
      (by norm_num [records, NeutralBoundState.extractedRange, first, second, lowerLengths, upperLengths])
    rw [both_candidates_realize_the_same_finite_accuracy_record.1.2] at ambiguity
    exact ambiguity

def outsideBudget : Configuration :=
  { first with momentum := 7 / 12, momentumError := -19 / 300 }

theorem the_reported_record_alone_does_not_certify_the_physical_error_bounds :
    ((records budgets).recordAt () outsideBudget = reportedInputs readout ∧
      PhysicalSignBranch outsideBudget.lengths ∧ 0 < outsideBudget.momentum ∧
      (records budgets).valueAt outsideBudget = 24 / 49) ∧
      ¬(records budgets).admissible outsideBudget ∧
      ¬(records budgets).valueAt outsideBudget ≤ (inputBox readout budgets).rangeUpper := by
  have same := both_candidates_realize_the_same_finite_accuracy_record.1.2
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · apply Prod.ext
    · change crossSection first.lengths + first.rateError = readout.epithermalCentral
      exact congrArg Prod.fst same
    · apply Prod.ext
      · change coherentAmplitude first.lengths + first.coherentError = readout.coherentCentral
        exact congrArg (fun reading : Real × Real × Real => reading.2.1) same
      · norm_num [records, outsideBudget, reportedInputs, readout]
  · norm_num [PhysicalSignBranch, outsideBudget, first, lowerLengths]
  · norm_num [outsideBudget]
  · norm_num [records, outsideBudget, first, lowerLengths, NeutralBoundState.extractedRange]
  · intro admitted
    have bound := admitted.2.2.2.2
    norm_num [outsideBudget, budgets] at bound
  · rw [the_conservative_enclosure_has_nonzero_width.2.1]
    norm_num [records, outsideBudget, first, lowerLengths, NeutralBoundState.extractedRange]

end Countermodels

end FiniteAccuracy

end
end PhysicsLogic.Papers.BlattJackson1949.ThresholdExtraction
