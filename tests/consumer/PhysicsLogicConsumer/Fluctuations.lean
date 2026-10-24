import PhysicsLogic.Framework.EntropyProductionFluctuationSymmetry

/-!
# Independent Weighted-Path Tests

A two-step walk on a three-site ring has a uniform initial position and
clockwise step probability 3/4. Reversing a path starts at its actual final
position and reverses the step order and directions. This is a stochastic
current model, not a claimed Hamiltonian or Anosov realization.

The separate length-dependent model conditions on the two monotone
direction histories; its normalized probabilities are not the unconditional
probabilities of all walks. Their ratio retains the per-step bias.
The two-history interpretation is for positive lengths; length zero is only
a total-function convention and is excluded from the uniform-bound domain.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogicConsumer.Fluctuations

open PhysicsLogic.Framework.WeightedReversalEvents

abbrev Path := Fin 3 × (Bool × Bool)

def step (clockwise : Bool) : Fin 3 := if clockwise then 1 else 2

def signedStep (clockwise : Bool) : Int := if clockwise then 1 else -1

def finalPosition (path : Path) : Fin 3 := path.1 + step path.2.1 + step path.2.2

def reversePath (path : Path) : Path := (finalPosition path, !path.2.2, !path.2.1)

def current (path : Path) : Int := signedStep path.2.1 + signedStep path.2.2

def stepProbability (clockwise : Bool) : Real := if clockwise then 3 / 4 else 1 / 4

def drivenWalk : Model Path where
  weight := fun path => (1 / 3) * stepProbability path.2.1 * stepProbability path.2.2
  reverse := reversePath

def clockwiseEvent : Finset Path := Finset.univ.filter (fun path => current path = 2)

theorem path_reversal_retraces_the_position_and_changes_current :
    ∀ path, finalPosition (reversePath path) = path.1 ∧ current (reversePath path) = -current path := by
  decide +kernel

theorem the_actual_path_reversal_is_involutive : drivenWalk.ReversalInvolutive := by
  intro path
  rcases path with ⟨origin, first, second⟩
  fin_cases origin <;> cases first <;> cases second <;> rfl

theorem the_driven_path_weights_are_positive : drivenWalk.PositiveWeights := by
  rintro ⟨_origin, first, second⟩
  cases first <;> cases second <;> norm_num [drivenWalk, stepProbability]

theorem the_selected_current_event_is_inhabited : clockwiseEvent.Nonempty := by
  exact ⟨(0, true, true), by decide⟩

theorem the_path_weights_already_sum_to_one : drivenWalk.totalWeight = 1 := by
  norm_num [Model.totalWeight, Model.eventWeight, drivenWalk, stepProbability,
    Fintype.sum_prod_type, Fin.sum_univ_succ, Fintype.sum_bool]
  rfl

theorem the_clockwise_event_pairs_exactly_with_counterclockwise_paths :
    drivenWalk.reverseEvent clockwiseEvent = Finset.univ.filter (fun path => current path = -2) := by
  decide +kernel

theorem actual_step_probabilities_give_ninefold_paired_path_weights :
    ∀ path ∈ clockwiseEvent, drivenWalk.weight path = 9 * drivenWalk.weight (drivenWalk.reverse path) := by
  rintro ⟨_origin, first, second⟩ inside
  cases first <;> cases second <;>
    simp_all [clockwiseEvent, current, signedStep, drivenWalk, reversePath, stepProbability]
  norm_num

theorem the_library_aggregates_the_actual_path_ratio : drivenWalk.ratio clockwiseEvent = 9 :=
  drivenWalk.constant_pair_ratios_give_the_exact_event_ratio the_driven_path_weights_are_positive
    the_actual_path_reversal_is_involutive clockwiseEvent the_selected_current_event_is_inhabited 9
      actual_step_probabilities_give_ninefold_paired_path_weights

theorem the_library_derives_nonvacuous_current_probabilities :
    drivenWalk.NonvacuousRatioBoundsAt clockwiseEvent 9 9 :=
  drivenWalk.physical_weight_inputs_derive_nonvacuous_ratio_bounds the_driven_path_weights_are_positive
    the_actual_path_reversal_is_involutive clockwiseEvent the_selected_current_event_is_inhabited 9 9
      (fun path inside => ⟨(actual_step_probabilities_give_ninefold_paired_path_weights path inside).ge,
        (actual_step_probabilities_give_ninefold_paired_path_weights path inside).le⟩)

theorem the_library_derives_actual_statistical_preference :
    drivenWalk.probability (drivenWalk.reverseEvent clockwiseEvent) < drivenWalk.probability clockwiseEvent ∧
      drivenWalk.toWeightedReversalContext.StatisticalAsymmetryAt clockwiseEvent :=
  drivenWalk.a_ratio_bound_above_one_gives_statistical_asymmetry clockwiseEvent 9 9
    the_library_derives_nonvacuous_current_probabilities (by norm_num)

theorem the_library_retains_the_reversed_observation :
    drivenWalk.toWeightedReversalContext.StatisticalAsymmetryAt (drivenWalk.reverseEvent clockwiseEvent) :=
  drivenWalk.toWeightedReversalContext.statistical_asymmetry_retains_the_reverse_pair clockwiseEvent
    the_library_derives_actual_statistical_preference.2

theorem the_library_distinguishes_the_two_current_events : clockwiseEvent ≠ drivenWalk.reverseEvent clockwiseEvent :=
  drivenWalk.toWeightedReversalContext.asymmetric_weights_distinguish_the_reversed_observations clockwiseEvent
    the_library_derives_actual_statistical_preference.2

theorem the_library_retains_the_reverse_weighted_aggregation :
    drivenWalk.ratio clockwiseEvent = drivenWalk.reverseWeightedAverage clockwiseEvent
      (fun path => drivenWalk.weight path / drivenWalk.weight (drivenWalk.reverse path)) :=
  drivenWalk.event_ratio_is_a_reverse_weighted_average_of_pair_ratios the_driven_path_weights_are_positive
    clockwiseEvent the_selected_current_event_is_inhabited

def initialProbability (origin : Fin 3) : Real :=
  if origin = 0 then 1 / 2 else if origin = 1 then 1 / 3 else 1 / 6

def preparedWeight (path : Path) : Real :=
  initialProbability path.1 * stepProbability path.2.1 * stepProbability path.2.2

def preparedWalk : Model Path := drivenWalk.reweight preparedWeight

theorem nonuniform_preparation_has_actual_relative_weight_bounds :
    drivenWalk.RelativeWeightBoundsAt preparedWeight (1 / 2) (3 / 2) := by
  rintro ⟨origin, first, second⟩
  fin_cases origin <;> cases first <;> cases second <;>
    norm_num [drivenWalk, preparedWeight, initialProbability, stepProbability]

theorem the_library_bounds_the_preparation_corrected_current_ratio :
    preparedWalk.NonvacuousRatioBoundsAt clockwiseEvent 3 27 := by
  have result := drivenWalk.bounded_reweighting_controls_actual_event_probabilities
    the_driven_path_weights_are_positive the_actual_path_reversal_is_involutive preparedWeight
    clockwiseEvent the_selected_current_event_is_inhabited 9 9 (1 / 2) (3 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun path inside => ⟨(actual_step_probabilities_give_ninefold_paired_path_weights path inside).ge,
      (actual_step_probabilities_give_ninefold_paired_path_weights path inside).le⟩)
    nonuniform_preparation_has_actual_relative_weight_bounds
  convert result using 1 <;> norm_num

theorem the_actual_current_events_include_all_initial_positions :
    clockwiseEvent = {(0, true, true), (1, true, true), (2, true, true)} ∧
      preparedWalk.reverseEvent clockwiseEvent = {(0, false, false), (1, false, false), (2, false, false)} := by
  decide +kernel

theorem nonuniform_preparation_preserves_the_aggregate_current_ratio : preparedWalk.ratio clockwiseEvent = 9 := by
  have positive := drivenWalk.a_positive_lower_comparison_retains_positive_weights
    the_driven_path_weights_are_positive preparedWeight (1 / 2) (3 / 2) (by norm_num)
    nonuniform_preparation_has_actual_relative_weight_bounds
  rw [preparedWalk.event_ratio_cancels_the_common_normalizer positive clockwiseEvent the_selected_current_event_is_inhabited,
    the_actual_current_events_include_all_initial_positions.2, the_actual_current_events_include_all_initial_positions.1]
  have forwardFirst : ((0, true, true) : Path) ∉ ({(1, true, true), (2, true, true)} : Finset Path) := by decide
  have forwardSecond : ((1, true, true) : Path) ∉ ({(2, true, true)} : Finset Path) := by decide
  have reverseFirst : ((0, false, false) : Path) ∉ ({(1, false, false), (2, false, false)} : Finset Path) := by decide
  have reverseSecond : ((1, false, false) : Path) ∉ ({(2, false, false)} : Finset Path) := by decide
  unfold Model.eventWeight
  rw [Finset.sum_insert forwardFirst, Finset.sum_insert forwardSecond, Finset.sum_singleton,
    Finset.sum_insert reverseFirst, Finset.sum_insert reverseSecond, Finset.sum_singleton]
  norm_num [preparedWalk, Model.reweight, preparedWeight, initialProbability, stepProbability, Fin.ext_iff]
  rfl

theorem the_first_prepared_path_has_a_twenty_sevenfold_ratio :
    preparedWalk.weight (0, true, true) / preparedWalk.weight (preparedWalk.reverse (0, true, true)) = 27 := by
  have endpoint : preparedWalk.reverse (0, true, true) = ((2, false, false) : Path) := rfl
  rw [endpoint]
  norm_num [preparedWalk, Model.reweight, preparedWeight, initialProbability, stepProbability, Fin.ext_iff]
  rfl

theorem preparation_changes_pair_ratios_without_changing_the_aggregate :
    (preparedWalk.NonvacuousRatioBoundsAt clockwiseEvent 3 27 ∧ preparedWalk.ratio clockwiseEvent = 9) ∧
      ¬(∀ path ∈ clockwiseEvent, preparedWalk.weight path = 9 * preparedWalk.weight (preparedWalk.reverse path)) := by
  refine ⟨⟨the_library_bounds_the_preparation_corrected_current_ratio,
    nonuniform_preparation_preserves_the_aggregate_current_ratio⟩, ?_⟩
  intro constantPairRatio
  have asserted := constantPairRatio (0, true, true) (by decide)
  have positive := drivenWalk.a_positive_lower_comparison_retains_positive_weights
    the_driven_path_weights_are_positive preparedWeight (1 / 2) (3 / 2) (by norm_num)
    nonuniform_preparation_has_actual_relative_weight_bounds
  have reversePositive : 0 < preparedWalk.weight (preparedWalk.reverse (0, true, true)) :=
    positive (preparedWalk.reverse (0, true, true))
  have ratio : preparedWalk.weight (0, true, true) /
      preparedWalk.weight (preparedWalk.reverse (0, true, true)) = 9 :=
    (div_eq_iff (ne_of_gt reversePositive)).2 asserted
  rw [the_first_prepared_path_has_a_twenty_sevenfold_ratio] at ratio
  norm_num at ratio

def unbiasedWalk : Model Path where
  weight := fun _ => (1 / 3) * (1 / 2) * (1 / 2)
  reverse := reversePath

theorem the_unbiased_walk_retains_the_actual_reversal_pair :
    unbiasedWalk.NonvacuousWeightedAggregationAt clockwiseEvent :=
  unbiasedWalk.physical_weight_inputs_derive_nonvacuous_aggregation
    (by intro path; norm_num [unbiasedWalk]) the_actual_path_reversal_is_involutive
    clockwiseEvent the_selected_current_event_is_inhabited

theorem the_library_does_not_infer_bias_from_reversal_alone :
    unbiasedWalk.NonvacuousWeightedAggregationAt clockwiseEvent ∧
      ¬unbiasedWalk.toWeightedReversalContext.StatisticalAsymmetryAt clockwiseEvent := by
  have positive : unbiasedWalk.PositiveWeights := by intro path; norm_num [unbiasedWalk]
  have ratio := unbiasedWalk.constant_pair_ratios_give_the_exact_event_ratio positive
    the_actual_path_reversal_is_involutive clockwiseEvent the_selected_current_event_is_inhabited 1
      (by intro path inside; simp [unbiasedWalk])
  have reversePositive := unbiasedWalk.an_inhabited_event_has_positive_probability positive
    (unbiasedWalk.reverseEvent clockwiseEvent)
    (unbiasedWalk.reverse_event_is_nonempty clockwiseEvent the_selected_current_event_is_inhabited)
  have sameProbability : unbiasedWalk.probability clockwiseEvent =
      unbiasedWalk.probability (unbiasedWalk.reverseEvent clockwiseEvent) :=
    (div_eq_one_iff_eq (ne_of_gt reversePositive)).1 ratio
  exact ⟨the_unbiased_walk_retains_the_actual_reversal_pair, fun asymmetry => asymmetry.2 sameProbability⟩

def monotoneHistories (length : Nat) : Model Bool where
  weight := fun clockwise => (stepProbability clockwise) ^ length
  reverse := Bool.not

theorem both_monotone_histories_have_positive_weight (length : Nat) :
    (monotoneHistories length).PositiveWeights := by
  intro clockwise
  cases clockwise <;> apply pow_pos <;> norm_num [monotoneHistories, stepProbability]

theorem the_library_recovers_the_monotone_history_ratio (length : Nat) :
    (monotoneHistories length).ratio {true} = (3 : Real) ^ length := by
  rw [(monotoneHistories length).event_ratio_cancels_the_common_normalizer
    (both_monotone_histories_have_positive_weight length) {true} (by simp)]
  simp only [Model.eventWeight, Model.reverseEvent, monotoneHistories, Finset.image_singleton,
    Finset.sum_singleton, Bool.not_true, stepProbability, Bool.false_eq_true, if_false, if_true]
  rw [← div_pow]
  norm_num
  rfl

theorem independent_steps_give_the_linear_logarithmic_exponent (length : Nat) :
    Real.exp (Real.log 3 * (length : Real)) = (3 : Real) ^ length := by
  induction length with
  | zero => simp
  | succ length inductionHypothesis =>
      rw [Nat.cast_succ, mul_add, Real.exp_add, inductionHypothesis, mul_one,
        Real.exp_log (by norm_num : (0 : Real) < 3), pow_succ]

theorem the_monotone_history_family_has_uniform_unit_correction :
    UniformCorrectionBoundsAt (fun length => (monotoneHistories length).ratio {true})
      (fun length => Real.log 3 * (length : Real)) 1 1 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro length _positive
  dsimp only
  rw [the_library_recovers_the_monotone_history_ratio, independent_steps_give_the_linear_logarithmic_exponent,
    div_self (pow_ne_zero _ (by norm_num : (3 : Real) ≠ 0))]
  exact ⟨le_rfl, le_rfl⟩

theorem the_library_derives_the_expected_per_step_logarithmic_bias :
    Filter.Tendsto (fun length : Nat => Real.log ((monotoneHistories length).ratio {true}) / (length : Real))
      Filter.atTop (nhds (Real.log 3)) :=
  a_linear_exponent_and_uniform_correction_give_the_logarithmic_rate _ (Real.log 3) 1 1
    the_monotone_history_family_has_uniform_unit_correction

def currentValue (path : Path) : Real := (current path : Real)

def coarseCurrentEvent : Finset Path := observationWindow currentValue 1 2

theorem the_actual_finite_current_bin_selects_clockwise_histories : coarseCurrentEvent = clockwiseEvent := by
  ext path
  rcases path with ⟨origin, first, second⟩
  cases first <;> cases second <;>
    norm_num [coarseCurrentEvent, observationWindow, clockwiseEvent, currentValue, current, signedStep]

theorem the_library_reflects_both_current_bin_endpoints :
    drivenWalk.reverseEvent coarseCurrentEvent = observationWindow currentValue (-2) (-1) := by
  apply drivenWalk.reversal_reflects_both_observation_window_endpoints the_actual_path_reversal_is_involutive
  intro path
  change (current (reversePath path) : Real) = -(current path : Real)
  exact_mod_cast (path_reversal_retraces_the_position_and_changes_current path).2

theorem the_current_bin_bounds_the_actual_exponent_variation :
    ∀ path ∈ coarseCurrentEvent, |currentValue path * Real.log 3 - Real.log 3| ≤ Real.log 3 := by
  intro path inside
  have resolution := membership_in_a_window_bounds_the_reference_error currentValue 1 2 1 path inside
  have deviation : |currentValue path - 1| ≤ 1 := by
    norm_num [windowReferenceRadius] at resolution
    exact resolution.elim (fun bound => bound.trans (show (0 : Real) ≤ 1 from zero_le_one)) id
  rw [show currentValue path * Real.log 3 - Real.log 3 = (currentValue path - 1) * Real.log 3 by ring,
    abs_mul, abs_of_pos (Real.log_pos (by norm_num : (1 : Real) < 3))]
  simpa using mul_le_mul_of_nonneg_right deviation (Real.log_pos (by norm_num : (1 : Real) < 3)).le

theorem the_actual_pair_weights_supply_the_current_exponents :
    drivenWalk.PairExponentBoundsAt coarseCurrentEvent (fun path => currentValue path * Real.log 3) 1 1 := by
  intro path inside
  rw [the_actual_finite_current_bin_selects_clockwise_histories] at inside
  have selected : currentValue path = 2 := by
    change (current path : Real) = 2
    exact_mod_cast (Finset.mem_filter.mp inside).2
  have paired := actual_step_probabilities_give_ninefold_paired_path_weights path inside
  have pairRatio : drivenWalk.weight path / drivenWalk.weight (drivenWalk.reverse path) = 9 :=
    (div_eq_iff (ne_of_gt (the_driven_path_weights_are_positive (drivenWalk.reverse path)))).2 paired
  have logNine := Real.log_pow (3 : Real) 2
  norm_num at logNine
  dsimp only
  rw [selected, pairRatio, ← logNine, Real.exp_log (by norm_num : (0 : Real) < 9)]
  norm_num

theorem the_library_derives_the_finite_resolution_logarithmic_estimate :
    drivenWalk.NonvacuousLogarithmicEstimateAt coarseCurrentEvent (Real.log 3) (Real.log 3) := by
  have estimate := drivenWalk.finite_resolution_inputs_derive_nonvacuous_logarithmic_estimate
    the_driven_path_weights_are_positive the_actual_path_reversal_is_involutive coarseCurrentEvent
    (by rw [the_actual_finite_current_bin_selects_clockwise_histories]; exact the_selected_current_event_is_inhabited)
    (fun path => currentValue path * Real.log 3) (Real.log 3) (Real.log 3) 1 1
    (Real.log_pos (by norm_num : (1 : Real) < 3)).le (by norm_num) (by norm_num)
    the_current_bin_bounds_the_actual_exponent_variation the_actual_pair_weights_supply_the_current_exponents
  simpa [correctionLogRadius] using estimate

theorem the_library_realizes_a_controlled_current_approximation :
    (drivenWalk.logRatioApproximationContext (Real.log 3)).ControlledApproximation false true ()
      (fun event => event = coarseCurrentEvent) (Real.log 3) :=
  drivenWalk.logarithmic_estimate_realizes_controlled_approximation the_driven_path_weights_are_positive
    the_actual_path_reversal_is_involutive coarseCurrentEvent (Real.log 3) (Real.log 3)
    the_library_derives_the_finite_resolution_logarithmic_estimate

theorem the_approximation_target_predicts_the_actual_log_ratio_not_the_reference :
    (drivenWalk.logRatioApproximationContext (Real.log 3)).predictions.predicts true coarseCurrentEvent (Real.log 9) ∧
      ¬(drivenWalk.logRatioApproximationContext (Real.log 3)).predictions.predicts true coarseCurrentEvent (Real.log 3) := by
  change (Real.log 9 = Real.log (drivenWalk.ratio coarseCurrentEvent)) ∧
    ¬(Real.log 3 = Real.log (drivenWalk.ratio coarseCurrentEvent))
  rw [the_actual_finite_current_bin_selects_clockwise_histories, the_library_aggregates_the_actual_path_ratio]
  refine ⟨rfl, ?_⟩
  intro same
  have impossible := congrArg Real.exp same
  rw [Real.exp_log (by norm_num : (0 : Real) < 3), Real.exp_log (by norm_num : (0 : Real) < 9)] at impossible
  norm_num at impossible

theorem finite_resolution_does_not_supply_a_zero_error_current_estimate :
    drivenWalk.NonvacuousLogarithmicEstimateAt coarseCurrentEvent (Real.log 3) (Real.log 3) ∧
      ¬drivenWalk.NonvacuousLogarithmicEstimateAt coarseCurrentEvent (Real.log 3) 0 := by
  refine ⟨the_library_derives_the_finite_resolution_logarithmic_estimate, ?_⟩
  intro exactEstimate
  have impossible := drivenWalk.zero_logarithmic_error_recovers_the_exact_exponential coarseCurrentEvent
    (Real.log 3) exactEstimate
  rw [the_actual_finite_current_bin_selects_clockwise_histories, the_library_aggregates_the_actual_path_ratio,
    Real.exp_log (by norm_num : (0 : Real) < 3)] at impossible
  norm_num at impossible

theorem an_inhabited_current_bin_does_not_supply_a_positive_exact_reference_probability :
    drivenWalk.NonvacuousLogarithmicEstimateAt coarseCurrentEvent (Real.log 3) (Real.log 3) ∧
      ¬(0 < drivenWalk.probability (observationWindow currentValue 1 1)) := by
  have empty : observationWindow currentValue 1 1 = ∅ := by
    ext path
    rcases path with ⟨origin, first, second⟩
    cases first <;> cases second <;> norm_num [observationWindow, currentValue, current, signedStep]
  refine ⟨the_library_derives_the_finite_resolution_logarithmic_estimate, ?_⟩
  rw [empty]
  simp [Model.probability, Model.eventWeight]

def meanOrientedCurrent (clockwise : Bool) : Real := if clockwise then 1 else -1

def fixedMeanCurrentBin : Finset Bool := observationWindow meanOrientedCurrent (1 / 2) 1

theorem the_fixed_mean_current_bin_contains_the_actual_monotone_history : fixedMeanCurrentBin = {true} := by
  ext clockwise
  cases clockwise <;> norm_num [fixedMeanCurrentBin, observationWindow, meanOrientedCurrent]

theorem the_fixed_mean_current_resolution_has_a_linear_log_error (length : Nat) :
    (monotoneHistories length).NonvacuousLogarithmicEstimateAt fixedMeanCurrentBin
      (Real.log 3 * (length : Real) / 2) (Real.log 3 * (length : Real) / 2) := by
  rw [the_fixed_mean_current_bin_contains_the_actual_monotone_history]
  have nonnegative : 0 ≤ Real.log 3 * (length : Real) / 2 :=
    div_nonneg (mul_nonneg (Real.log_pos (by norm_num : (1 : Real) < 3)).le (Nat.cast_nonneg length)) (by norm_num)
  refine ⟨(monotoneHistories length).physical_weight_inputs_derive_nonvacuous_aggregation
    (both_monotone_histories_have_positive_weight length) (by intro clockwise; cases clockwise <;> rfl)
    {true} (by simp), nonnegative, ?_⟩
  rw [the_library_recovers_the_monotone_history_ratio, ← independent_steps_give_the_linear_logarithmic_exponent,
    Real.log_exp, show Real.log 3 * (length : Real) - Real.log 3 * (length : Real) / 2 =
      Real.log 3 * (length : Real) / 2 by ring, abs_of_nonneg nonnegative]

theorem a_fixed_current_resolution_does_not_give_the_reference_rate :
    (∀ length : Nat, (monotoneHistories length).NonvacuousLogarithmicEstimateAt fixedMeanCurrentBin
      (Real.log 3 * (length : Real) / 2) (Real.log 3 * (length : Real) / 2)) ∧
      ¬Filter.Tendsto (fun length : Nat => Real.log ((monotoneHistories length).ratio fixedMeanCurrentBin) /
        (length : Real)) Filter.atTop (nhds (Real.log 3 / 2)) := by
  refine ⟨the_fixed_mean_current_resolution_has_a_linear_log_error, ?_⟩
  intro referenceRate
  rw [the_fixed_mean_current_bin_contains_the_actual_monotone_history] at referenceRate
  have impossible := tendsto_nhds_unique the_library_derives_the_expected_per_step_logarithmic_bias referenceRate
  linarith [Real.log_pos (by norm_num : (1 : Real) < 3)]

/-- The conditioned histories are reweighted by a length-dependent
preparation factor. This is not asserted to be one stationary path law. -/
def preparedMonotoneHistories (length : Nat) : Model Bool :=
  (monotoneHistories length).reweight
    (fun clockwise => (if clockwise then ((length : Real) + 1) ^ 2 else 1) *
      (monotoneHistories length).weight clockwise)

theorem prepared_monotone_histories_have_positive_weights (length : Nat) :
    (preparedMonotoneHistories length).PositiveWeights := by
  intro clockwise
  change 0 < (if clockwise then ((length : Real) + 1) ^ 2 else 1) *
    (monotoneHistories length).weight clockwise
  apply mul_pos _ (both_monotone_histories_have_positive_weight length clockwise)
  cases clockwise <;> positivity

theorem preparation_produces_the_actual_polynomial_correction (length : Nat) :
    (preparedMonotoneHistories length).ratio {true} = ((length : Real) + 1) ^ 2 * (3 : Real) ^ length := by
  rw [(preparedMonotoneHistories length).event_ratio_cancels_the_common_normalizer
    (prepared_monotone_histories_have_positive_weights length) {true} (by simp)]
  simp only [Model.eventWeight, Model.reverseEvent, preparedMonotoneHistories, Model.reweight,
    monotoneHistories, Finset.image_singleton, Finset.sum_singleton, Bool.not_true,
    stepProbability, Bool.false_eq_true, if_false, if_true, one_mul]
  rw [mul_div_assoc, ← div_pow]
  norm_num
  exact Or.inl rfl

theorem the_prepared_histories_have_a_computed_sublinear_log_error (length : Nat) :
    (preparedMonotoneHistories length).NonvacuousLogarithmicEstimateAt {true}
      (Real.log 3 * (length : Real)) (2 * Real.log ((length : Real) + 1)) := by
  have positive : 0 < (length : Real) + 1 := by positivity
  have logNonnegative : 0 ≤ Real.log ((length : Real) + 1) :=
    Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg length))
  refine ⟨(preparedMonotoneHistories length).physical_weight_inputs_derive_nonvacuous_aggregation
    (prepared_monotone_histories_have_positive_weights length) (by intro clockwise; cases clockwise <;> rfl)
    {true} (by simp), mul_nonneg (by norm_num) logNonnegative, ?_⟩
  rw [preparation_produces_the_actual_polynomial_correction,
    Real.log_mul (pow_ne_zero _ (ne_of_gt positive)) (pow_ne_zero _ (by norm_num : (3 : Real) ≠ 0)),
    Real.log_pow, Real.log_pow]
  have difference : (2 : Real) * Real.log ((length : Real) + 1) + (length : Real) * Real.log 3 -
      Real.log 3 * (length : Real) = 2 * Real.log ((length : Real) + 1) := by ring
  norm_num only [Nat.cast_ofNat] at *
  rw [difference, abs_of_nonneg (mul_nonneg (by norm_num) logNonnegative)]

theorem the_library_keeps_the_leading_bias_under_sublinear_preparation_error :
    Filter.Tendsto (fun length : Nat => Real.log ((preparedMonotoneHistories length).ratio {true}) / (length : Real))
      Filter.atTop (nhds (Real.log 3)) := by
  apply sublinear_logarithmic_error_preserves_the_leading_rate _
    (fun length => Real.log 3 * (length : Real)) (fun length => 2 * Real.log ((length : Real) + 1))
    (fun length => (length : Real)) (Real.log 3)
    (fun length positive => by change (0 : Real) < length; exact_mod_cast positive)
    (fun length _positive => (the_prepared_histories_have_a_computed_sublinear_log_error length).2.2)
  · have base : Filter.Tendsto (fun length : Nat => Real.log (length : Real) / ((length : Real) - 1))
        Filter.atTop (nhds 0) := by
      simpa [sub_eq_add_neg] using (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop : Filter.Tendsto (fun length : Nat => (length : Real)) Filter.atTop Filter.atTop)
    have shifted : Filter.Tendsto (fun length : Nat => Real.log ((length : Real) + 1) / (length : Real))
        Filter.atTop (nhds 0) := by
      simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using (Filter.tendsto_add_atTop_iff_nat 1).2 base
    simpa only [mul_zero, ← mul_div_assoc] using (tendsto_const_nhds (x := (2 : Real))).mul shifted
  · apply (tendsto_const_nhds (x := Real.log 3) :
      Filter.Tendsto (fun _ : Nat => Real.log 3) Filter.atTop (nhds (Real.log 3))).congr'
    filter_upwards [Filter.eventually_gt_atTop (0 : Nat)] with length positive
    have nonzero : (length : Real) ≠ 0 := by exact_mod_cast ne_of_gt positive
    rw [mul_div_cancel_right₀ _ nonzero]

theorem the_prepared_leading_bias_does_not_require_uniform_multiplicative_bounds :
    ((∀ length : Nat, (preparedMonotoneHistories length).NonvacuousLogarithmicEstimateAt {true}
        (Real.log 3 * (length : Real)) (2 * Real.log ((length : Real) + 1))) ∧
      Filter.Tendsto (fun length : Nat => Real.log ((preparedMonotoneHistories length).ratio {true}) / (length : Real))
        Filter.atTop (nhds (Real.log 3))) ∧
      ¬∃ lower upper, UniformCorrectionBoundsAt (fun length => (preparedMonotoneHistories length).ratio {true})
        (fun length => Real.log 3 * (length : Real)) lower upper := by
  refine ⟨⟨the_prepared_histories_have_a_computed_sublinear_log_error,
    the_library_keeps_the_leading_bias_under_sublinear_preparation_error⟩, ?_⟩
  rintro ⟨lower, upper, uniform⟩
  obtain ⟨length, above⟩ := exists_nat_gt (max (0 : Real) upper)
  have positiveReal : 0 < (length : Real) := (le_max_left _ _).trans_lt above
  have positive : 0 < length := by exact_mod_cast positiveReal
  have bounds := uniform.2.2 length positive
  dsimp only at bounds
  rw [preparation_produces_the_actual_polynomial_correction,
    independent_steps_give_the_linear_logarithmic_exponent,
    mul_div_cancel_right₀ _ (pow_ne_zero _ (by norm_num : (3 : Real) ≠ 0))] at bounds
  have aboveUpper := (le_max_right (0 : Real) upper).trans_lt above
  nlinarith [sq_nonneg (length : Real), bounds.2]

end PhysicsLogicConsumer.Fluctuations
