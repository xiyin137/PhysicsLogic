import PhysicsLogic.Papers.Bell1964.CommonProbabilityLaw
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open MeasureTheory PhysicsLogic.Papers.Bell1964
open PhysicsLogic.Papers.Bell1964.BellFramework
open PhysicsLogic.Papers.Bell1964.CommonProbabilityLaw

namespace BellProbabilityChallenges

/-- Diagnostic, not a model Bell proposes: the exceptional hidden state equals the setting. -/
def intervalLaw : CommonProbabilityLaw Real Real where
  distribution := volume.restrict (Set.Icc 0 1)
  responses :=
    { left := fun _ _ => .plus
      right := fun setting state => if state = setting then .plus else .minus }

theorem interval_law_is_normalized : intervalLaw.Normalized := by
  norm_num [Normalized, intervalLaw, Measure.restrict_apply_univ]

theorem every_fixed_setting_has_opposite_responses_ae :
    ∀ setting, intervalLaw.OppositeAlmostEverywhereAt setting := by
  intro setting
  letI : NoAtoms intervalLaw.distribution :=
    inferInstanceAs (NoAtoms (volume.restrict (Set.Icc (0 : Real) 1)))
  filter_upwards [intervalLaw.distribution.ae_ne setting] with state h
  simp [intervalLaw, singleSpinOutcomeValue, outcomeValue, realCorrelationOrder,
    orderedRingCorrelationOrder, h]

theorem interval_law_has_measurable_responses : intervalLaw.MeasurableResponses := by
  intro setting
  letI : NoAtoms intervalLaw.distribution :=
    inferInstanceAs (NoAtoms (volume.restrict (Set.Icc (0 : Real) 1)))
  constructor
  · exact aestronglyMeasurable_const
  · apply (aestronglyMeasurable_const :
      AEStronglyMeasurable (fun _ : Real => (-1 : Real)) intervalLaw.distribution).congr
    filter_upwards [intervalLaw.distribution.ae_ne setting] with state h
    simp [intervalLaw, singleSpinOutcomeValue, outcomeValue, realCorrelationOrder,
      orderedRingCorrelationOrder, h]

theorem no_single_null_set_works_for_all_settings :
    ¬(∀ᵐ state ∂intervalLaw.distribution, ∀ setting,
      singleSpinOutcomeValue (intervalLaw.responses.left setting state) =
        -singleSpinOutcomeValue (intervalLaw.responses.right setting state)) := by
  letI : IsProbabilityMeasure intervalLaw.distribution := ⟨interval_law_is_normalized⟩
  intro h
  obtain ⟨state, hs⟩ := h.exists
  have impossible := hs state
  norm_num [intervalLaw, singleSpinOutcomeValue, outcomeValue, realCorrelationOrder,
    orderedRingCorrelationOrder] at impossible

theorem null_set_order_preserves_the_bell_bound :
    intervalLaw.Normalized ∧ intervalLaw.MeasurableResponses ∧
      intervalLaw.PerfectAnticorrelation ∧
      (∀ a b c, |intervalLaw.correlation a b - intervalLaw.correlation a c| ≤
        1 + intervalLaw.correlation b c) := by
  have anti : intervalLaw.PerfectAnticorrelation := fun setting =>
    (intervalLaw.equal_setting_correlation_iff_opposite_ae interval_law_is_normalized
      interval_law_has_measurable_responses setting).mpr
        (every_fixed_setting_has_opposite_responses_ae setting)
  exact ⟨interval_law_is_normalized, interval_law_has_measurable_responses, anti,
    intervalLaw.common_probability_law_satisfies_bell_inequality interval_law_is_normalized
      interval_law_has_measurable_responses anti⟩

/-- The same continuous example realizes the abstract average's corrected domain. -/
theorem interval_integral_realizes_the_original_average_argument :
    BellResponseAverageLaws realCorrelationOrder
        (HiddenAverage.probabilityIntegral intervalLaw.distribution) intervalLaw.responses ∧
      IsSingleResponseAverage realCorrelationOrder
        (HiddenAverage.probabilityIntegral intervalLaw.distribution) intervalLaw.responses
        intervalLaw.correlation := by
  apply intervalLaw.single_response_average_representation interval_law_is_normalized
    (fun setting => (interval_law_has_measurable_responses setting).1)
  intro a b
  exact intervalLaw.correlation_eq_single_response_integral a b
    (every_fixed_setting_has_opposite_responses_ae b)

instance : MeasurableSpace Bool := ⊤
instance : MeasurableSingletonClass Bool := ⟨fun _ => trivial⟩

/-- Diagnostic continuous readouts, not a spin-measurement model or a construction Bell proposes. -/
def continuousReadoutLaw : Measure Bool :=
  (2 : ENNReal)⁻¹ • Measure.dirac false + (2 : ENNReal)⁻¹ • Measure.dirac true

def continuousLeftA (_ : Bool) : Real := 1
def continuousLeftB (state : Bool) : Real := if state then 0 else Real.sqrt 2
def continuousLeftC (state : Bool) : Real := if state then -1 else 1
def continuousRightB (state : Bool) : Real := -continuousLeftB state
def continuousRightC (state : Bool) : Real := -continuousLeftC state

private theorem continuous_law_integral (f : Bool → Real) :
    (∫ state, f state ∂continuousReadoutLaw) = (f false + f true) / 2 := by
  have integrable : Integrable f continuousReadoutLaw := by
    unfold continuousReadoutLaw
    apply Integrable.add_measure
    all_goals exact (integrable_dirac (by simp)).smul_measure (by norm_num)
  rw [integral_fintype f integrable]
  norm_num [continuousReadoutLaw, Measure.real, Measure.dirac_apply]
  ring

theorem continuous_readouts_match_all_five_correlations :
    continuousReadoutLaw Set.univ = 1 ∧
    (AEStronglyMeasurable continuousLeftA continuousReadoutLaw ∧
      AEStronglyMeasurable continuousLeftB continuousReadoutLaw ∧
      AEStronglyMeasurable continuousLeftC continuousReadoutLaw ∧
      AEStronglyMeasurable continuousRightB continuousReadoutLaw ∧
      AEStronglyMeasurable continuousRightC continuousReadoutLaw) ∧
    ((∫ state, continuousLeftB state * continuousRightB state ∂continuousReadoutLaw) = -1 ∧
      (∫ state, continuousLeftC state * continuousRightC state ∂continuousReadoutLaw) = -1 ∧
      (∫ state, continuousLeftA state * continuousRightB state ∂continuousReadoutLaw) = -(Real.sqrt 2 / 2) ∧
      (∫ state, continuousLeftA state * continuousRightC state ∂continuousReadoutLaw) = 0 ∧
      (∫ state, continuousLeftB state * continuousRightC state ∂continuousReadoutLaw) = -(Real.sqrt 2 / 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [continuousReadoutLaw] using ENNReal.inv_two_add_inv_two
  · exact ⟨(measurable_of_finite _).aestronglyMeasurable, (measurable_of_finite _).aestronglyMeasurable,
      (measurable_of_finite _).aestronglyMeasurable, (measurable_of_finite _).aestronglyMeasurable,
      (measurable_of_finite _).aestronglyMeasurable⟩
  · have square : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals rw [continuous_law_integral]
    all_goals norm_num [continuousLeftA, continuousLeftB, continuousLeftC,
      continuousRightB, continuousRightC, mul_neg, square]
    all_goals ring

theorem continuous_readouts_are_not_binary_spin_measurements :
    ¬(∀ state, (continuousLeftA state = 1 ∨ continuousLeftA state = -1) ∧
      (continuousLeftB state = 1 ∨ continuousLeftB state = -1) ∧
      (continuousLeftC state = 1 ∨ continuousLeftC state = -1) ∧
      (continuousRightB state = 1 ∨ continuousRightB state = -1) ∧
      (continuousRightC state = 1 ∨ continuousRightC state = -1)) := by
  intro allBinary
  have zeroIsBinary := (allBinary true).2.1
  norm_num [continuousLeftB] at zeroIsBinary

def localOutcome (setting : Fin 3) (state : Bool) : Outcome :=
  if setting = 2 ∧ state = true then .minus else .plus

def oppositeOutcome : Outcome → Outcome
  | .plus => .minus
  | .minus => .plus

/-- Identical local response functions in every context; only the preparation law changes. -/
def contextLaw (a b : Fin 3) : CommonProbabilityLaw (Fin 3) Bool where
  distribution := Measure.dirac (if a = 0 ∧ b = 2 then true else false)
  responses := { left := localOutcome, right := fun s h => oppositeOutcome (localOutcome s h) }

def contextCorrelation (a b : Fin 3) : Real := (contextLaw a b).correlation a b

theorem each_context_retains_normalization_locality_and_anticorrelation :
    ∀ a b, (contextLaw a b).Normalized ∧ (contextLaw a b).MeasurableResponses ∧
      (contextLaw a b).PerfectAnticorrelation ∧ (contextLaw a b).responses = (contextLaw 0 0).responses := by
  intro a b
  have hn : (contextLaw a b).Normalized := by
    change (Measure.dirac (if a = 0 ∧ b = 2 then true else false) : Measure Bool) Set.univ = 1
    exact measure_univ
  have hm : (contextLaw a b).MeasurableResponses := by
    intro setting
    exact ⟨(measurable_of_finite _).aestronglyMeasurable, (measurable_of_finite _).aestronglyMeasurable⟩
  refine ⟨hn, hm, ?_, rfl⟩
  intro setting
  apply ((contextLaw a b).equal_setting_correlation_iff_opposite_ae hn hm setting).mpr
  filter_upwards [] with state
  change singleSpinOutcomeValue (localOutcome setting state) =
    -singleSpinOutcomeValue (oppositeOutcome (localOutcome setting state))
  cases localOutcome setting state <;>
    norm_num [singleSpinOutcomeValue, oppositeOutcome, outcomeValue,
      realCorrelationOrder, orderedRingCorrelationOrder]

theorem context_dependent_laws_violate_the_bell_bound :
    contextCorrelation 0 1 = -1 ∧ contextCorrelation 0 2 = 1 ∧ contextCorrelation 1 2 = -1 ∧
      1 + contextCorrelation 1 2 < |contextCorrelation 0 1 - contextCorrelation 0 2| := by
  norm_num [contextCorrelation, correlation, contextLaw, localOutcome, oppositeOutcome,
    singleSpinOutcomeValue, outcomeValue, realCorrelationOrder, orderedRingCorrelationOrder, Fin.ext_iff]
  norm_num [Measure.real, Measure.dirac_apply]

private theorem unit_dot_is_between_minus_one_and_one (a b : UnitSetting) :
    -1 ≤ a.val.dot b.val ∧ a.val.dot b.val ≤ 1 := by
  have ha := a.property
  have hb := b.property
  dsimp [SpinDirection.IsUnit, SpinDirection.normSquared, SpinDirection.dot] at ha hb ⊢
  constructor
  · nlinarith [sq_nonneg (a.val.x + b.val.x), sq_nonneg (a.val.y + b.val.y),
      sq_nonneg (a.val.z + b.val.z)]
  · nlinarith [sq_nonneg (a.val.x - b.val.x), sq_nonneg (a.val.y - b.val.y),
      sq_nonneg (a.val.z - b.val.z)]

private theorem interval_threshold_mean (q : Real) (range : q ∈ Set.Icc 0 1) :
    (∫ state, (if state ≤ q then (1 : Real) else -1) ∂intervalLaw.distribution) = 2 * q - 1 := by
  letI : IsProbabilityMeasure intervalLaw.distribution := ⟨interval_law_is_normalized⟩
  have intersection : Set.Iic q ∩ Set.Icc 0 1 = Set.Icc 0 q := by
    ext state
    constructor
    · rintro ⟨below, lower, _upper⟩
      exact ⟨lower, below⟩
    · rintro ⟨lower, below⟩
      exact ⟨below, lower, below.trans range.2⟩
  have weight : intervalLaw.distribution.real (Set.Iic q) = q := by
    rw [Measure.real, intervalLaw, Measure.restrict_apply measurableSet_Iic, intersection,
      Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal range.1]
  have indicatorIntegral :
      (∫ state, (Set.Iic q).indicator (fun _ => (1 : Real)) state ∂intervalLaw.distribution) = q := by
    rw [integral_indicator_const (1 : Real) measurableSet_Iic, weight]
    simp
  have indicatorIntegrable :=
    (integrable_const (1 : Real) : Integrable (fun _ : Real => (1 : Real))
      intervalLaw.distribution).indicator (measurableSet_Iic (a := q))
  have rewrite : (fun state : Real => if state ≤ q then (1 : Real) else -1) =
      fun state => 2 * (Set.Iic q).indicator (fun _ => (1 : Real)) state - 1 := by
    funext state
    by_cases below : state ≤ q <;> norm_num [Set.indicator, below]
  rw [rewrite, integral_sub (indicatorIntegrable.const_mul 2) (integrable_const (1 : Real)),
    integral_const_mul, indicatorIntegral]
  simp

/-- Our diagnostic, not Bell's section-III construction: one uniform law,
left result always plus, and the right threshold depends on both magnets. -/
def biasedSingletResponses : BipartiteResponses UnitSetting Real where
  left := fun _ _ _ => .plus
  right := fun a b state => if state ≤ (1 - a.val.dot b.val) / 2 then .plus else .minus

private theorem biased_right_value (a b : UnitSetting) (state : Real) :
    singleSpinOutcomeValue (biasedSingletResponses.right a b state) =
      if state ≤ (1 - a.val.dot b.val) / 2 then 1 else -1 := by
  by_cases below : state ≤ (1 - a.val.dot b.val) / 2 <;>
    simp [biasedSingletResponses, below, singleSpinOutcomeValue]

theorem biased_model_has_normalized_measurable_binary_readouts :
    intervalLaw.distribution Set.univ = 1 ∧
      ∀ a b, AEStronglyMeasurable
          (fun state => singleSpinOutcomeValue (biasedSingletResponses.left a b state))
          intervalLaw.distribution ∧
        AEStronglyMeasurable
          (fun state => singleSpinOutcomeValue (biasedSingletResponses.right a b state))
          intervalLaw.distribution ∧
        ∀ state,
          (singleSpinOutcomeValue (biasedSingletResponses.left a b state) = 1 ∨
            singleSpinOutcomeValue (biasedSingletResponses.left a b state) = -1) ∧
          (singleSpinOutcomeValue (biasedSingletResponses.right a b state) = 1 ∨
            singleSpinOutcomeValue (biasedSingletResponses.right a b state) = -1) := by
  refine ⟨interval_law_is_normalized, ?_⟩
  intro a b
  refine ⟨aestronglyMeasurable_const, ?_, ?_⟩
  · simp_rw [biased_right_value]
    exact (StronglyMeasurable.ite (measurableSet_Iic (a := (1 - a.val.dot b.val) / 2))
      stronglyMeasurable_const
      stronglyMeasurable_const).aestronglyMeasurable
  · intro state
    constructor
    · exact Or.inl rfl
    · rw [biased_right_value]
      by_cases below : state ≤ (1 - a.val.dot b.val) / 2 <;> simp [below]

theorem all_singlet_correlations_do_not_supply_the_singlet_joint_law :
    (∀ a b, (∫ state,
      singleSpinOutcomeValue (biasedSingletResponses.left a b state) *
      singleSpinOutcomeValue (biasedSingletResponses.right a b state) ∂intervalLaw.distribution) =
        -a.val.dot b.val) ∧
    (∀ a b, (∫ state, singleSpinOutcomeValue (biasedSingletResponses.left a b state)
      ∂intervalLaw.distribution) = 1) ∧
    ¬∀ a b, ∀ r s : Real, (r = 1 ∨ r = -1) → (s = 1 ∨ s = -1) →
      intervalLaw.distribution.real {state |
        singleSpinOutcomeValue (biasedSingletResponses.left a b state) = r ∧
        singleSpinOutcomeValue (biasedSingletResponses.right a b state) = s} =
          (1 - r * s * a.val.dot b.val) / 4 := by
  letI : IsProbabilityMeasure intervalLaw.distribution := ⟨interval_law_is_normalized⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    have bounds := unit_dot_is_between_minus_one_and_one a b
    have range : (1 - a.val.dot b.val) / 2 ∈ Set.Icc 0 1 := ⟨by linarith, by linarith⟩
    simp_rw [biased_right_value]
    simpa only [biasedSingletResponses, singleSpinOutcomeValue, one_mul] using
      (interval_threshold_mean ((1 - a.val.dot b.val) / 2) range).trans
        (by ring : 2 * ((1 - a.val.dot b.val) / 2) - 1 = -a.val.dot b.val)
  · intro a b
    simp [biasedSingletResponses, singleSpinOutcomeValue]
  · intro joint
    let a : UnitSetting := ⟨bellDirectionA, bell_directions_are_unit.1⟩
    have impossible := joint a a (-1) 1 (Or.inr rfl) (Or.inl rfl)
    have empty : {state |
        singleSpinOutcomeValue (biasedSingletResponses.left a a state) = -1 ∧
        singleSpinOutcomeValue (biasedSingletResponses.right a a state) = 1} = ∅ := by
      ext state
      change ((1 : Real) = -1 ∧ _) ↔ False
      norm_num
    rw [empty] at impossible
    have unit : a.val.dot a.val = 1 := a.property
    norm_num [unit] at impossible

/-- The diagnostic evades the local no-go by actual distant-setting dependence
throughout the open unit interval, not by changing its probability law. -/
theorem biased_model_depends_on_the_distant_setting :
    ∃ a₁ a₂ b : UnitSetting, ∀ state ∈ Set.Ioo (0 : Real) 1,
      biasedSingletResponses.right a₁ b state ≠ biasedSingletResponses.right a₂ b state := by
  let positive : UnitSetting := ⟨bellDirectionB, bell_directions_are_unit.2.1⟩
  let negative : UnitSetting := ⟨⟨-1, 0, 0⟩, by
    norm_num [SpinDirection.IsUnit, SpinDirection.normSquared, SpinDirection.dot]⟩
  refine ⟨positive, negative, positive, ?_⟩
  intro state range
  have notZero : ¬state ≤ 0 := not_le.mpr range.1
  have belowOne : state ≤ 1 := range.2.le
  norm_num [biasedSingletResponses, positive, negative, bellDirectionB,
    SpinDirection.dot, notZero, belowOne]
  exact fun equality => Outcome.noConfusion equality

end BellProbabilityChallenges
