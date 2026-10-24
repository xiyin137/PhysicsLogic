import PhysicsLogic.Framework.EquilibriumSampling
import PhysicsLogic.Framework.CanonicalGibbsNormalization
import Mathlib.Tactic

/-!
An independent two-state sampling diagnostic with equal energies. Detailed
balance and reachability do not alone give convergence of every prepared law.
An always-switching chain is periodic, although each actual trajectory has
convergent empirical averages. A positive holding probability removes this
particular obstruction and may leave an alternating, decaying mode.

Metropolis et al., original report pp. 6-8, distinguishes ensemble approach,
sample averages including rejected moves, and the unknown rate of approach.
Creutz 1980, section II and its finite-run comparisons, uses a different
full-group heat-bath update. This diagnostic isolates abstract assumptions; it
is not either spatial algorithm, a physical-time dynamics, or a claim that
those original algorithms have this period-two failure.
-/

set_option autoImplicit false

namespace PhysicsLogicConsumer.PeriodicSampling

open PhysicsLogic.Framework
open FiniteTransitionKernel Filter
open scoped BigOperators Topology

noncomputable section

def target (_state : Bool) : Real := 1 / 2

def prepared (initial state : Bool) : Real := if state = initial then 1 else 0

def update (switching : Real) : FiniteTransitionKernel Bool where
  transition := fun initial final => if final = initial then 1 - switching else switching

def signal (state : Bool) : Real := if state then 1 else -1

def trajectory (initial : Bool) : Nat → Bool
  | 0 => initial
  | steps + 1 => !(trajectory initial steps)

def sampleMean (initial : Bool) (count : Nat) : Real :=
  (∑ step ∈ Finset.range count, signal (trajectory initial step)) / count

theorem the_target_is_the_equal_energy_canonical_distribution :
    (∀ state, (FiniteCanonicalData.mk 1 (fun _ : Bool => 0)).probability state = target state) ∧
      NormalizedWeightsAt target ∧ observableMean target signal = 0 := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro state
    simp only [FiniteCanonicalData.probability, FiniteCanonicalData.partition,
      FiniteCanonicalData.boltzmannWeight, Fintype.sum_bool]
    change Real.exp (-(1 : Real) * 0) /
      (Real.exp (-(1 : Real) * 0) + Real.exp (-(1 : Real) * 0)) = 1 / 2
    simp only [mul_zero, Real.exp_zero]
    norm_num
  · intro state
    norm_num [target]
  · norm_num [target, Fintype.sum_bool]
    rfl
  · norm_num [observableMean, target, signal, Fintype.sum_bool]

theorem stochasticity_has_exactly_the_probability_interval (switching : Real) :
    (update switching).StochasticAt ↔ 0 ≤ switching ∧ switching ≤ 1 := by
  constructor
  · intro stochastic
    have off := stochastic.1 false true
    have diagonal := stochastic.1 false false
    norm_num [update] at off diagonal
    exact ⟨off, by linarith⟩
  · intro domain
    constructor
    · intro initial final
      cases initial <;> cases final <;> norm_num [update] <;> linarith
    · intro initial
      cases initial <;> norm_num [update, Fintype.sum_bool]

theorem actual_balance_and_stationarity_hold_throughout_the_probability_interval
    (switching : Real) (domain : 0 ≤ switching ∧ switching ≤ 1) :
    (update switching).DetailedBalanceAt target ∧
      (update switching).NonvacuousFiniteStationaryUpdateAt target := by
  have balance : (update switching).DetailedBalanceAt target := by
    intro initial final
    cases initial <;> cases final <;> norm_num [update, target]
  exact ⟨balance, (update switching).detailed_balance_realizes_nonvacuous_stationary_update
    ((stochasticity_has_exactly_the_probability_interval switching).mpr domain)
    the_target_is_the_equal_energy_canonical_distribution.2.1 balance⟩

theorem the_signed_observation_is_the_actual_update_mode (switching : Real) (state : Bool) :
    (update switching).conditionalMean signal state = (1 - 2 * switching) * signal state := by
  cases state <;> norm_num [conditionalMean, update, signal, Fintype.sum_bool] <;> ring

theorem every_prepared_iterate_is_a_probability_distribution
    (switching : Real) (domain : 0 ≤ switching ∧ switching ≤ 1)
    (initial : Bool) (steps : Nat) :
    NormalizedWeightsAt ((update switching).evolveSteps steps (prepared initial)) := by
  apply (update switching).every_iterate_is_a_normalized_probability_law
    (prepared initial) ((stochasticity_has_exactly_the_probability_interval switching).mpr domain)
  constructor
  · intro state
    cases initial <;> cases state <;> norm_num [prepared]
  · cases initial <;> norm_num [prepared, Fintype.sum_bool]

theorem every_finite_preparation_has_its_actual_state_weights
    (switching : Real) (initial : Bool) (steps : Nat) (state : Bool) :
    (update switching).evolveSteps steps (prepared initial) state =
      target state + (1 - 2 * switching) ^ steps * (prepared initial state - target state) := by
  induction steps generalizing state with
  | zero => simp [evolveSteps]
  | succ steps previous =>
      rw [evolveSteps, evolve, Fintype.sum_bool, previous true, previous false]
      cases initial <;> cases state <;> norm_num [update, prepared, target, pow_succ] <;> ring

theorem a_positive_switch_can_reach_every_state
    (switching : Real) (domain : 0 < switching ∧ switching ≤ 1) :
    ∀ initial final, ∃ steps : Nat, steps ≤ 1 ∧
      0 < (update switching).evolveSteps steps (prepared initial) final := by
  intro initial final
  by_cases same : final = initial
  · subst final
    exact ⟨0, by omega, by simp [evolveSteps, prepared]⟩
  · refine ⟨1, le_rfl, ?_⟩
    cases initial <;> cases final <;> simp_all [evolveSteps, evolve, update, prepared]

theorem the_alternating_trajectory_is_the_actual_prepared_law (initial : Bool) (steps : Nat) :
    (update 1).evolveSteps steps (prepared initial) = prepared (trajectory initial steps) := by
  have step (state : Bool) : (update 1).evolve (prepared state) = prepared (!state) := by
    funext final
    cases state <;> cases final <;> norm_num [evolve, prepared, update, Fintype.sum_bool] <;> rfl
  induction steps with
  | zero => rfl
  | succ steps previous => rw [evolveSteps, previous, step]; rfl

theorem the_prepared_distribution_stays_a_fixed_distance_from_equilibrium
    (initial : Bool) (steps : Nat) :
    |(update 1).evolveSteps steps (prepared initial) true - target true| = 1 / 2 := by
  rw [the_alternating_trajectory_is_the_actual_prepared_law]
  cases trajectory initial steps <;> norm_num [prepared, target]

theorem balance_and_reachability_do_not_supply_distribution_convergence :
    (update 1).DetailedBalanceAt target ∧ (update 1).NonvacuousFiniteStationaryUpdateAt target ∧
      (∀ initial final, ∃ steps : Nat, steps ≤ 1 ∧
        0 < (update 1).evolveSteps steps (prepared initial) final) ∧
      ∀ initial, ¬Tendsto (fun steps => (update 1).evolveSteps steps (prepared initial) true)
        atTop (𝓝 (target true)) := by
  have physical := actual_balance_and_stationarity_hold_throughout_the_probability_interval 1 (by norm_num)
  refine ⟨physical.1, physical.2, a_positive_switch_can_reach_every_state 1 (by norm_num), ?_⟩
  intro initial alleged
  obtain ⟨cutoff, close⟩ := Metric.tendsto_atTop.mp alleged (1 / 4) (by norm_num)
  have impossible := close cutoff le_rfl
  rw [Real.dist_eq, the_prepared_distribution_stays_a_fixed_distance_from_equilibrium] at impossible
  norm_num at impossible

theorem the_signed_trajectory_has_the_exact_alternating_value (initial : Bool) (steps : Nat) :
    signal (trajectory initial steps) = (-1 : Real) ^ steps * signal initial := by
  have reversed (state : Bool) : signal (!state) = -signal state := by cases state <;> norm_num [signal]
  induction steps with
  | zero => simp [trajectory]
  | succ steps previous => rw [trajectory, reversed, previous, pow_succ]; ring

theorem the_actual_empirical_sum_has_a_uniform_bound (initial : Bool) (count : Nat) :
    |∑ step ∈ Finset.range count, signal (trajectory initial step)| ≤ 1 := by
  have sum : (∑ step ∈ Finset.range count, signal (trajectory initial step)) =
      (1 - (-1 : Real) ^ count) / 2 * signal initial := by
    induction count with
    | zero => simp
    | succ count previous =>
        rw [Finset.sum_range_succ, previous, the_signed_trajectory_has_the_exact_alternating_value, pow_succ]
        ring
  have signAbs : |signal initial| = 1 := by cases initial <;> norm_num [signal]
  have numerator : |1 - (-1 : Real) ^ count| ≤ 2 := by
    calc
      _ ≤ |(1 : Real)| + |(-1 : Real) ^ count| := abs_sub _ _
      _ = 2 := by norm_num [abs_pow]
  rw [sum, abs_mul, signAbs, mul_one, abs_div]
  norm_num
  linarith

theorem every_nonempty_sample_has_the_actual_inverse_count_error
    (initial : Bool) (count : Nat) (nonempty : 0 < count) :
    |sampleMean initial count - observableMean target signal| ≤ 1 / (count : Real) := by
  rw [the_target_is_the_equal_energy_canonical_distribution.2.2, sub_zero, sampleMean, abs_div]
  simpa using div_le_div_of_nonneg_right (the_actual_empirical_sum_has_a_uniform_bound initial count)
    (le_of_lt (abs_pos.mpr (ne_of_gt (Nat.cast_pos.mpr nonempty))) : 0 ≤ |(count : Real)|)

theorem all_alternating_sample_averages_converge_despite_failed_distribution_convergence :
    (∀ tolerance : Real, 0 < tolerance → ∃ cutoff : Nat, 0 < cutoff ∧
      ∀ initial count, cutoff ≤ count →
        |sampleMean initial count - observableMean target signal| < tolerance) ∧
      (∀ initial, ¬Tendsto (fun steps => (update 1).evolveSteps steps (prepared initial) true)
        atTop (𝓝 (target true))) := by
  refine ⟨?_, balance_and_reachability_do_not_supply_distribution_convergence.2.2.2⟩
  intro tolerance positive
  obtain ⟨cutoff, large⟩ := exists_nat_gt (1 / tolerance)
  have cutoffPositive : 0 < cutoff := by
    have : (0 : Real) < cutoff := lt_trans (one_div_pos.mpr positive) large
    exact_mod_cast this
  refine ⟨cutoff, cutoffPositive, ?_⟩
  intro initial count after
  have countPositive : 0 < count := lt_of_lt_of_le cutoffPositive after
  have countReal : (0 : Real) < count := by exact_mod_cast countPositive
  have grows : (cutoff : Real) ≤ count := by exact_mod_cast after
  have inverse : 1 / (count : Real) < tolerance := by
    apply (div_lt_iff₀ countReal).mpr
    have : 1 < (cutoff : Real) * tolerance := (div_lt_iff₀ positive).mp large
    nlinarith
  exact lt_of_le_of_lt (every_nonempty_sample_has_the_actual_inverse_count_error initial count countPositive) inverse

theorem positive_switching_and_holding_restore_relaxation
    (switching : Real) (domain : 0 < switching ∧ switching < 1) (initial : Bool) :
    (∀ state, Tendsto (fun steps => (update switching).evolveSteps steps (prepared initial) state)
      atTop (𝓝 (target state))) ∧
    Tendsto (fun steps => observableMean ((update switching).evolveSteps steps (prepared initial)) signal)
      atTop (𝓝 0) := by
  have contraction : |1 - 2 * switching| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  constructor
  · intro state
    simp_rw [every_finite_preparation_has_its_actual_state_weights]
    simpa using (tendsto_const_nhds : Tendsto (fun _ : Nat => target state) atTop (𝓝 (target state))).add
      (((tendsto_pow_atTop_nhds_zero_iff).mpr contraction).mul_const (prepared initial state - target state))
  · exact (update switching).an_absolutely_contracting_mode_has_zero_asymptotic_mean
      (prepared initial) signal (1 - 2 * switching)
      (the_signed_observation_is_the_actual_update_mode switching) contraction

theorem a_negative_relaxation_mode_still_converges :
    (∀ steps, (update (3 / 4)).evolveSteps steps (prepared false) true =
      1 / 2 - (1 / 2) * (-1 / 2 : Real) ^ steps) ∧
      Tendsto (fun steps => observableMean ((update (3 / 4)).evolveSteps steps (prepared false)) signal)
        atTop (𝓝 0) := by
  refine ⟨?_, (positive_switching_and_holding_restore_relaxation (3 / 4) (by norm_num) false).2⟩
  intro steps
  rw [every_finite_preparation_has_its_actual_state_weights]
  norm_num [target, prepared]
  ring

namespace UniformControl

open PhysicsLogic.Paradigm.ScaleAndRegime

/- The readout is an actual state probability. Its error is not a sampling
variance, a confidence interval, or a rate computed for either source algorithm. -/
def lawComparison : ApproximationContext (Bool → Real) Unit Bool Real Real where
  predictions := {
    observableIn := fun _ _ => True
    predicts := fun law state value => value = law state }
  validity := { validAt := fun law _ => NormalizedWeightsAt law }
  agreesWithin := fun error first second => |first - second| ≤ error

theorem law_comparison_iff_normalized_statewise_error
    (first second : Bool → Real) (error : Real) :
    lawComparison.ControlledApproximation first second () (fun _ => True) error ↔
      NormalizedWeightsAt first ∧ NormalizedWeightsAt second ∧
        ∀ state, |first state - second state| ≤ error := by
  rw [controlled_approximation_iff_explicit_prediction_matches]
  constructor
  · rintro ⟨firstValid, secondValid, _, matching⟩
    refine ⟨firstValid, secondValid, ?_⟩
    intro state
    obtain ⟨value, predicted, accurate⟩ := matching state trivial trivial (second state) rfl
    change value = first state at predicted
    simpa [lawComparison, predicted] using accurate
  · rintro ⟨firstValid, secondValid, bound⟩
    refine ⟨firstValid, secondValid, ⟨false, second false, trivial, trivial, rfl⟩, ?_⟩
    intro state _ _ value predicted
    change value = second state at predicted
    subst value
    exact ⟨first state, rfl, bound state⟩

theorem the_actual_statewise_error_is_the_mode_modulus
    (switching : Real) (initial state : Bool) (steps : Nat) :
    |(update switching).evolveSteps steps (prepared initial) state - target state| =
      |1 - 2 * switching| ^ steps / 2 := by
  rw [every_finite_preparation_has_its_actual_state_weights, add_sub_cancel_left, abs_mul, abs_pow]
  cases initial <;> cases state <;> norm_num [prepared, target] <;> ring

theorem a_gap_from_both_endpoints_bounds_every_prepared_error
    (gap switching : Real)
    (inside : gap ≤ switching ∧ switching ≤ 1 - gap) (initial state : Bool) (steps : Nat) :
    |(update switching).evolveSteps steps (prepared initial) state - target state| ≤
      (1 - 2 * gap) ^ steps / 2 := by
  rw [the_actual_statewise_error_is_the_mode_modulus]
  have modeBound : |1 - 2 * switching| ≤ 1 - 2 * gap := abs_le.mpr ⟨by linarith, by linarith⟩
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) modeBound steps) (by norm_num)

theorem a_fixed_positive_gap_gives_one_uniform_relaxation_cutoff
    (gap : Real) (positive : 0 < gap) (possible : gap ≤ 1 / 2) :
    ∀ tolerance : Real, 0 < tolerance → ∃ cutoff : Nat,
      ∀ switching, gap ≤ switching ∧ switching ≤ 1 - gap →
        ∀ initial state steps, cutoff ≤ steps →
          |(update switching).evolveSteps steps (prepared initial) state - target state| < tolerance := by
  have decay : Tendsto (fun steps : Nat => (1 - 2 * gap) ^ steps / 2) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by linarith : 0 ≤ 1 - 2 * gap) (by linarith : 1 - 2 * gap < 1)).div_const 2
  intro tolerance positiveTolerance
  obtain ⟨cutoff, close⟩ := Metric.tendsto_atTop.mp decay tolerance positiveTolerance
  refine ⟨cutoff, ?_⟩
  intro switching inside initial state steps after
  have small := close steps after
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (pow_nonneg (by linarith) _) (by norm_num))] at small
  exact lt_of_le_of_lt
    (a_gap_from_both_endpoints_bounds_every_prepared_error gap switching inside initial state steps) small

theorem the_library_certifies_eventual_control_on_every_gapped_band
    (gap : Real) (positive : 0 < gap) (possible : gap ≤ 1 / 2) :
    ∀ tolerance : Real, 0 < tolerance → ∃ cutoff : Nat,
      ∀ switching, gap ≤ switching ∧ switching ≤ 1 - gap → ∀ initial steps, cutoff ≤ steps →
        lawComparison.ControlledApproximation ((update switching).evolveSteps steps (prepared initial))
          target () (fun _ => True) tolerance := by
  intro tolerance positiveTolerance
  obtain ⟨cutoff, uniform⟩ := a_fixed_positive_gap_gives_one_uniform_relaxation_cutoff gap positive possible
    tolerance positiveTolerance
  refine ⟨cutoff, ?_⟩
  intro switching inside initial steps after
  apply (law_comparison_iff_normalized_statewise_error _ _ _).mpr
  refine ⟨every_prepared_iterate_is_a_probability_distribution switching
    ⟨by linarith, by linarith⟩ initial steps, the_target_is_the_equal_energy_canonical_distribution.2.1, ?_⟩
  intro state
  exact (uniform switching inside initial state steps after).le

theorem each_positive_update_eventually_has_controlled_equilibrium_error
    (switching : Real) (domain : 0 < switching ∧ switching < 1) :
    ∀ tolerance : Real, 0 < tolerance → ∃ cutoff : Nat, ∀ initial steps, cutoff ≤ steps →
      lawComparison.ControlledApproximation ((update switching).evolveSteps steps (prepared initial))
        target () (fun _ => True) tolerance := by
  have positive : 0 < min switching (1 - switching) := lt_min domain.1 (by linarith)
  have possible : min switching (1 - switching) ≤ 1 / 2 := by
    have left := min_le_left switching (1 - switching)
    have right := min_le_right switching (1 - switching)
    linarith
  intro tolerance positiveTolerance
  obtain ⟨cutoff, uniform⟩ := the_library_certifies_eventual_control_on_every_gapped_band
    (min switching (1 - switching)) positive possible tolerance positiveTolerance
  refine ⟨cutoff, ?_⟩
  exact uniform switching ⟨min_le_left _ _, by linarith [min_le_right switching (1 - switching)]⟩

theorem a_positive_slow_update_has_large_error_at_any_proposed_count (count : Nat) :
    let switching : Real := 1 / (8 * ((count : Real) + 1))
    0 < switching ∧ switching < 1 ∧
      3 / 8 ≤ |(update switching).evolveSteps count (prepared false) true - target true| := by
  dsimp only
  have countNonnegative : (0 : Real) ≤ count := Nat.cast_nonneg count
  have denominator : (0 : Real) < 8 * ((count : Real) + 1) := by positivity
  have positive : (0 : Real) < 1 / (8 * ((count : Real) + 1)) := one_div_pos.mpr denominator
  have small : 1 / (8 * ((count : Real) + 1)) ≤ (1 / 8 : Real) := by
    apply (div_le_iff₀ denominator).mpr
    nlinarith
  refine ⟨positive, by linarith, ?_⟩
  rw [the_actual_statewise_error_is_the_mode_modulus, abs_of_nonneg (by linarith)]
  have bernoulli := one_add_mul_le_pow (a := -(2 / (8 * ((count : Real) + 1))))
    (by rw [div_eq_mul_inv] at small ⊢; nlinarith) count
  have loss : (count : Real) * (2 / (8 * ((count : Real) + 1))) ≤ 1 / 4 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ denominator).mpr
    nlinarith
  have rate : 1 + -(2 / (8 * ((count : Real) + 1))) = 1 - 2 * (1 / (8 * ((count : Real) + 1))) := by ring
  rw [rate] at bernoulli
  nlinarith

theorem a_near_periodic_update_also_has_large_error_at_any_proposed_count (count : Nat) :
    let switching : Real := 1 - 1 / (8 * ((count : Real) + 1))
    0 < switching ∧ switching < 1 ∧
      3 / 8 ≤ |(update switching).evolveSteps count (prepared false) true - target true| := by
  dsimp only
  obtain ⟨positive, below, large⟩ := a_positive_slow_update_has_large_error_at_any_proposed_count count
  refine ⟨by linarith, by linarith, ?_⟩
  rw [the_actual_statewise_error_is_the_mode_modulus] at large ⊢
  have opposite (probability : Real) : 1 - 2 * (1 - probability) = -(1 - 2 * probability) := by ring
  rw [opposite, abs_neg]
  exact large

theorem pointwise_control_does_not_give_a_parameter_independent_burn_in :
    (∀ switching : Real, 0 < switching ∧ switching < 1 →
      ∀ tolerance : Real, 0 < tolerance → ∃ cutoff : Nat, ∀ initial steps, cutoff ≤ steps →
        lawComparison.ControlledApproximation ((update switching).evolveSteps steps (prepared initial))
          target () (fun _ => True) tolerance) ∧
    ¬∃ cutoff : Nat, ∀ switching : Real, 0 < switching ∧ switching < 1 → ∀ steps, cutoff ≤ steps →
      lawComparison.ControlledApproximation ((update switching).evolveSteps steps (prepared false))
        target () (fun _ => True) (1 / 4) := by
  refine ⟨each_positive_update_eventually_has_controlled_equilibrium_error, ?_⟩
  rintro ⟨cutoff, uniform⟩
  obtain ⟨positive, below, large⟩ := a_positive_slow_update_has_large_error_at_any_proposed_count cutoff
  have alleged := uniform (1 / (8 * ((cutoff : Real) + 1))) ⟨positive, below⟩ cutoff le_rfl
  have bound := ((law_comparison_iff_normalized_statewise_error _ _ _).mp alleged).2.2 true
  linarith

end UniformControl
end
end PhysicsLogicConsumer.PeriodicSampling
