import PhysicsLogic.Framework.LargeScatteringLengthResummation
import PhysicsLogic.Paradigm.ScaleAndRegime

/-!
Independent tests of composed error control in elastic S-wave scattering.
The phase functions are explicit low-energy polynomial models, not fits to
nuclear data or proofs that an omitted EFT term obeys a particular bound.
All momenta and phase functions are expressed in fixed reference-length units.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace PhysicsLogicConsumer.ControlledApproximation

open PhysicsLogic.Framework.ElasticSWave
open PhysicsLogic.Paradigm.ScaleAndRegime

noncomputable section

def band : Set Real := Set.Icc (1 / 4) (1 / 2)

def selected : PhysicsLogic.Philosophy.Representation.ObservableSector Real :=
  fun momentum => momentum ∈ band

def leadingPhase (_momentum : Real) : Real := -1 / 8

def rangePhase (momentum : Real) : Real := -1 / 8 + momentum ^ 2 / 2

def shapePhase (momentum : Real) : Real :=
  -1 / 8 + momentum ^ 2 / 2 + momentum ^ 4 / 4

theorem selected_band_has_positive_momentum (momentum : Real) (inside : momentum ∈ band) :
    0 < momentum := by
  change 1 / 4 ≤ momentum ∧ momentum ≤ 1 / 2 at inside
  linarith [inside.1]

theorem phase_control_from_a_uniform_computed_bound
    (left right : Real → Real) (error : Real)
    (bound : ∀ momentum ∈ band, |left momentum - right momentum| ≤ error) :
    phaseApproximationContext.ControlledApproximation left right band selected error := by
  refine ⟨selected_band_has_positive_momentum, selected_band_has_positive_momentum, ?_, ?_⟩
  · exact ⟨1 / 4, right (1 / 4), by norm_num [selected, band],
      by norm_num [phaseApproximationContext, band], rfl⟩
  · intro momentum _selected inside value predicted
    change value = right momentum at predicted
    subst value
    exact ⟨left momentum, rfl, bound momentum inside⟩

theorem effective_range_term_has_a_computed_uniform_bound :
    phaseApproximationContext.ControlledApproximation
      leadingPhase rangePhase band selected (1 / 8) := by
  apply phase_control_from_a_uniform_computed_bound
  intro momentum inside
  change 1 / 4 ≤ momentum ∧ momentum ≤ 1 / 2 at inside
  have nonnegative : 0 ≤ momentum := by linarith [inside.1]
  have squareBound : momentum ^ 2 ≤ 1 / 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr inside.2)
      (show 0 ≤ 1 / 2 + momentum by linarith)]
  apply abs_le.mpr
  constructor <;> dsimp [leadingPhase, rangePhase] <;> nlinarith [sq_nonneg momentum]

theorem shape_term_has_a_computed_uniform_bound :
    phaseApproximationContext.ControlledApproximation
      rangePhase shapePhase band selected (1 / 64) := by
  apply phase_control_from_a_uniform_computed_bound
  intro momentum inside
  change 1 / 4 ≤ momentum ∧ momentum ≤ 1 / 2 at inside
  have squareBound : momentum ^ 2 ≤ 1 / 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr inside.2)
      (show 0 ≤ 1 / 2 + momentum by linarith [inside.1])]
  have fourthBound : momentum ^ 4 ≤ 1 / 16 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr squareBound)
      (show 0 ≤ 1 / 4 + momentum ^ 2 by positivity)]
  apply abs_le.mpr
  constructor <;> dsimp [rangePhase, shapePhase] <;>
    nlinarith [sq_nonneg (momentum ^ 2)]

theorem the_library_accumulates_both_phase_errors :
    phaseApproximationContext.ControlledApproximation
      leadingPhase shapePhase band selected (9 / 64) := by
  apply controlled_approximations_compose_with_an_explicit_accuracy_rule
    phaseApproximationContext _ _ _ _ _ _ _
      (9 / 64)
      effective_range_term_has_a_computed_uniform_bound shape_term_has_a_computed_uniform_bound
  intro left middle right first second
  calc
    |left - right| ≤ |left - middle| + |middle - right| := abs_sub_le left middle right
    _ ≤ 1 / 8 + 1 / 64 := add_le_add first second
    _ = 9 / 64 := by norm_num

theorem unchanged_tolerance_is_not_preserved_by_composition :
    phaseApproximationContext.ControlledApproximation
      leadingPhase rangePhase band selected (1 / 8) ∧
    phaseApproximationContext.ControlledApproximation
      rangePhase shapePhase band selected (1 / 64) ∧
    ¬phaseApproximationContext.ControlledApproximation
      leadingPhase shapePhase band selected (1 / 8) := by
  refine ⟨effective_range_term_has_a_computed_uniform_bound,
    shape_term_has_a_computed_uniform_bound, ?_⟩
  intro controlled
  obtain ⟨value, predicted, bound⟩ := controlled.2.2.2 (1 / 2)
    (by norm_num [selected, band]) (by norm_num [phaseApproximationContext, band])
    (shapePhase (1 / 2)) rfl
  change value = leadingPhase (1 / 2) at predicted
  subst value
  norm_num [phaseApproximationContext, leadingPhase, shapePhase] at bound

theorem the_library_transfers_the_accumulated_error_to_amplitudes :
    amplitudeApproximationContext.ControlledApproximation
      leadingPhase shapePhase band selected ((1 / 8 + 1 / 64) / (1 / 4) ^ 2) := by
  apply two_phase_approximations_give_a_combined_amplitude_error
    _ rangePhase _ _ _ _ _ _ effective_range_term_has_a_computed_uniform_bound
      shape_term_has_a_computed_uniform_bound (by norm_num)
  intro momentum _selected inside
  exact inside.1

theorem the_composed_comparison_has_actual_unitary_amplitudes :
    ∃ momentum, selected momentum ∧ momentum ∈ band ∧
      NonvacuousElasticSWaveAt (leadingPhase momentum) momentum
        (reducedAmplitude (leadingPhase momentum) momentum) ∧
      NonvacuousElasticSWaveAt (shapePhase momentum) momentum
        (reducedAmplitude (shapePhase momentum) momentum) :=
  controlled_phase_approximation_contains_actual_elastic_scattering
    _ _ _ _ _ the_library_accumulates_both_phase_errors

theorem an_active_single_momentum_inherits_the_bound :
    phaseApproximationContext.ControlledApproximation
      leadingPhase shapePhase band (fun momentum => momentum = 1 / 2) (9 / 64) := by
  apply controlled_approximation_restricts_to_an_active_sector
    phaseApproximationContext _ _ _ selected _ _ the_library_accumulates_both_phase_errors
  · intro momentum equal
    subst momentum
    norm_num [selected, band]
  · exact ⟨1 / 2, shapePhase (1 / 2), rfl,
      by norm_num [phaseApproximationContext, band], rfl⟩

theorem an_empty_intersection_does_not_inherit_control :
    ¬phaseApproximationContext.ControlledApproximation
      leadingPhase shapePhase band (fun momentum => momentum < 0) (9 / 64) := by
  intro controlled
  obtain ⟨momentum, _value, negative, inside, _predicted⟩ := controlled.2.2.1
  exact (not_lt_of_ge (selected_band_has_positive_momentum momentum inside).le) negative

theorem the_selected_band_does_not_authorize_the_threshold :
    phaseApproximationContext.ControlledApproximation
      leadingPhase shapePhase band selected (9 / 64) ∧
    ¬phaseApproximationContext.validity.validAt shapePhase (insert 0 band) := by
  refine ⟨the_library_accumulates_both_phase_errors, ?_⟩
  intro valid
  have impossible := valid 0 (Set.mem_insert _ _)
  exact (lt_irrefl 0) impossible

theorem near_threshold_amplitude_difference_has_a_large_imaginary_part
    (momentum : Real) (positive : 0 < momentum) :
    (reducedAmplitude 0 momentum - reducedAmplitude momentum momentum).im =
      1 / (2 * momentum) := by
  have nonzero := ne_of_gt positive
  simp [reducedAmplitude, denominator, Complex.inv_im, Complex.normSq_apply]
  field_simp
  ring

theorem positive_momentum_and_unitarity_do_not_bound_error_amplification
    (factor momentum : Real) (positive : 0 < momentum)
    (small : 2 * factor * momentum ^ 2 < 1) :
    NonvacuousElasticSWaveAt 0 momentum (reducedAmplitude 0 momentum) ∧
    NonvacuousElasticSWaveAt momentum momentum (reducedAmplitude momentum momentum) ∧
    factor * |0 - momentum| <
      ‖reducedAmplitude 0 momentum - reducedAmplitude momentum momentum‖ := by
  refine ⟨real_effective_range_function_realizes_elastic_scattering _ _ positive,
    real_effective_range_function_realizes_elastic_scattering _ _ positive, ?_⟩
  have imaginary := near_threshold_amplitude_difference_has_a_large_imaginary_part momentum positive
  have lower := Complex.abs_im_le_norm
    (reducedAmplitude 0 momentum - reducedAmplitude momentum momentum)
  rw [imaginary, abs_of_pos (by positivity)] at lower
  apply lt_of_lt_of_le _ lower
  rw [zero_sub, abs_neg, abs_of_pos positive]
  apply (lt_div_iff₀ (by positivity : 0 < 2 * momentum)).mpr
  nlinarith

theorem there_is_no_momentum_independent_phase_to_amplitude_error_factor :
    ¬∃ factor : Real, 0 ≤ factor ∧
      ∀ momentum : Real, 0 < momentum →
        ‖reducedAmplitude 0 momentum - reducedAmplitude momentum momentum‖ ≤
          factor * |0 - momentum| := by
  rintro ⟨factor, nonnegative, bound⟩
  let momentum := 1 / (2 * (factor + 1))
  have positive : 0 < momentum := by dsimp [momentum]; positivity
  have atMostHalf : momentum ≤ 1 / 2 := by
    dsimp [momentum]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have factorBound : factor * momentum < 1 / 2 := by
    dsimp [momentum]
    rw [mul_one_div]
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  have small : 2 * factor * momentum ^ 2 < 1 := by
    nlinarith [mul_pos positive (sub_pos.mpr factorBound)]
  exact (not_lt_of_ge (bound momentum positive))
    (positive_momentum_and_unitarity_do_not_bound_error_amplification
      factor momentum positive small).2.2

/-- Each comparison is between two constant effective-range functions
K(p)=0 and K(p)=k, evaluated at p=k. The scattering length changes across
this family; no nonanalytic K(p)=p is asserted for a fixed finite-range system. -/
theorem the_library_bounds_the_error_at_each_selected_positive_momentum
    (momentum : Real) (positive : 0 < momentum) :
    ‖reducedAmplitude 0 momentum - reducedAmplitude momentum momentum‖ ≤
      momentum / momentum ^ 2 := by
  apply controlled_phase_error_bounds_amplitude_error _ _ _ _ _ positive le_rfl
  simp [abs_of_pos positive]

def totalSWaveCrossSection (phase momentum : Real) : Real :=
  4 * Real.pi * Complex.normSq (reducedAmplitude phase momentum)

theorem equal_cross_sections_do_not_reconstruct_the_phase :
    NonvacuousElasticSWaveAt 1 1 (reducedAmplitude 1 1) ∧
    NonvacuousElasticSWaveAt (-1) 1 (reducedAmplitude (-1) 1) ∧
    totalSWaveCrossSection 1 1 = totalSWaveCrossSection (-1) 1 ∧
    |(1 : Real) - (-1)| = 2 := by
  refine ⟨real_effective_range_function_realizes_elastic_scattering _ _ (by norm_num),
    real_effective_range_function_realizes_elastic_scattering _ _ (by norm_num), ?_, by norm_num⟩
  norm_num [totalSWaveCrossSection, reducedAmplitude, denominator, Complex.inv_def, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im]

end

namespace ArgumentScopeReuse

structure MechanicalReadout where
  mass : Real
  acceleration : Real
  forceBias : Real

def MechanicalReadout.recordedForce (data : MechanicalReadout) : Real :=
  data.mass * data.acceleration + data.forceBias

def MechanicalReadout.MatchesForceRecord
    (data : MechanicalReadout) (record biasBound : Real) : Prop :=
  0 < data.mass /\ data.recordedForce = record /\ abs data.forceBias <= biasBound

def positiveAccelerationArgument (record biasBound : Real) :
    ScopedArgumentContext MechanicalReadout where
  premisesHold := fun data => data.MatchesForceRecord record biasBound /\ biasBound < record
  conclusionHolds := fun data => 0 < data.acceleration

theorem the_force_inference_is_sound (record biasBound : Real) :
    (positiveAccelerationArgument record biasBound).Sound := by
  intro data premises
  have massPositive := premises.1.1
  have measured := premises.1.2.1
  have upper : data.forceBias <= biasBound := (le_abs_self _).trans premises.1.2.2
  change data.mass * data.acceleration + data.forceBias = record at measured
  change 0 < data.acceleration
  by_contra! nonpositive
  have productNonpositive := mul_nonpos_of_nonneg_of_nonpos massPositive.le nonpositive
  linarith [premises.2]

def accelerating : MechanicalReadout := ⟨2, 3, 0⟩
def stationary : MechanicalReadout := ⟨2, 0, 6⟩

theorem the_two_force_models_have_the_same_positive_mass_and_record :
    accelerating.mass = stationary.mass /\
      accelerating.MatchesForceRecord 6 6 /\ stationary.MatchesForceRecord 6 6 /\
      accelerating.recordedForce = stationary.recordedForce := by
  norm_num [accelerating, stationary, MechanicalReadout.MatchesForceRecord,
    MechanicalReadout.recordedForce]

theorem the_unresolved_force_class_has_both_acceleration_alternatives :
    (positiveAccelerationArgument 6 6).InconclusiveOn
      (fun data => data.MatchesForceRecord 6 6) := by
  exact ⟨⟨accelerating, the_two_force_models_have_the_same_positive_mass_and_record.2.1,
      by norm_num [positiveAccelerationArgument, accelerating]⟩,
    ⟨stationary, the_two_force_models_have_the_same_positive_mass_and_record.2.2.1,
      by simp [positiveAccelerationArgument, stationary]⟩⟩

theorem the_library_rejects_both_uniform_acceleration_claims :
    Not (forall data : MechanicalReadout, data.MatchesForceRecord 6 6 -> 0 < data.acceleration) /\
      Not (forall data : MechanicalReadout, data.MatchesForceRecord 6 6 -> Not (0 < data.acceleration)) :=
  (positiveAccelerationArgument 6 6).inconclusive_constraints_entail_neither_alternative
    _ the_unresolved_force_class_has_both_acceleration_alternatives

theorem the_library_requires_distinct_retained_force_realizations :
    exists first second : MechanicalReadout, Not (first = second) /\
      first.MatchesForceRecord 6 6 /\ second.MatchesForceRecord 6 6 :=
  (positiveAccelerationArgument 6 6).inconclusive_constraints_have_distinct_realizations
    _ the_unresolved_force_class_has_both_acceleration_alternatives

theorem the_library_exhibits_an_out_of_scope_force_case :
    exists data : MechanicalReadout, data.MatchesForceRecord 6 6 /\
      Not ((positiveAccelerationArgument 6 6).premisesHold data) :=
  (positiveAccelerationArgument 6 6).inconclusive_constraints_exhibit_a_case_outside_sound_scope
    (the_force_inference_is_sound 6 6) _
    the_unresolved_force_class_has_both_acceleration_alternatives

theorem the_library_infers_positive_acceleration_after_calibration
    (data : MechanicalReadout) (calibrated : data.MatchesForceRecord 6 1) :
    0 < data.acceleration :=
  (positiveAccelerationArgument 6 1).sound_argument_establishes_its_conclusion
    (the_force_inference_is_sound 6 1) data ⟨calibrated, by norm_num⟩

theorem calibration_preserves_the_record_and_excludes_the_biased_alternative :
    accelerating.MatchesForceRecord 6 1 /\
      Not (stationary.MatchesForceRecord 6 1) := by
  norm_num [MechanicalReadout.MatchesForceRecord, MechanicalReadout.recordedForce,
    accelerating, stationary]

theorem failure_of_the_argument_premises_does_not_refute_acceleration :
    Not ((positiveAccelerationArgument 6 6).premisesHold accelerating) /\
      0 < accelerating.acceleration := by
  norm_num [positiveAccelerationArgument, accelerating]

theorem an_empty_class_is_not_inconclusive :
    Not ((positiveAccelerationArgument 6 6).InconclusiveOn (fun _ => False)) := by
  rintro ⟨⟨_, impossible, _⟩, _⟩
  exact impossible

theorem a_known_accelerating_case_outside_scope_is_not_an_inconclusive_class :
    Not ((positiveAccelerationArgument 6 6).premisesHold accelerating) /\
      Not ((positiveAccelerationArgument 6 6).InconclusiveOn
        (fun data => data = accelerating)) := by
  refine ⟨failure_of_the_argument_premises_does_not_refute_acceleration.1, ?_⟩
  rintro ⟨_, ⟨data, same, fails⟩⟩
  subst data
  exact fails failure_of_the_argument_premises_does_not_refute_acceleration.2

#check_failure (positiveAccelerationArgument 6 1).validAt

end ArgumentScopeReuse

end PhysicsLogicConsumer.ControlledApproximation
