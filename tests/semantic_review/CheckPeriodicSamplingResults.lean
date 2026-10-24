import PhysicsLogicConsumer.PeriodicSampling

open PhysicsLogicConsumer.PeriodicSampling
open PhysicsLogic.Framework
open FiniteTransitionKernel Filter
open scoped BigOperators Topology

example : (∀ state, (FiniteCanonicalData.mk 1 (fun _ : Bool => 0)).probability state = target state) ∧
    NormalizedWeightsAt target ∧ observableMean target signal = 0 :=
  the_target_is_the_equal_energy_canonical_distribution

example : ∀ switching : Real, (update switching).StochasticAt ↔ 0 ≤ switching ∧ switching ≤ 1 :=
  stochasticity_has_exactly_the_probability_interval

example : ∀ switching : Real, (0 ≤ switching ∧ switching ≤ 1) →
    (update switching).DetailedBalanceAt target ∧ (update switching).NonvacuousFiniteStationaryUpdateAt target :=
  actual_balance_and_stationarity_hold_throughout_the_probability_interval

example : ∀ (switching : Real) (state : Bool),
    (update switching).conditionalMean signal state = (1 - 2 * switching) * signal state :=
  the_signed_observation_is_the_actual_update_mode

example : ∀ switching : Real, (0 ≤ switching ∧ switching ≤ 1) → ∀ (initial : Bool) (steps : Nat),
    NormalizedWeightsAt ((update switching).evolveSteps steps (prepared initial)) :=
  every_prepared_iterate_is_a_probability_distribution

example : ∀ (switching : Real) (initial : Bool) (steps : Nat) (state : Bool),
    (update switching).evolveSteps steps (prepared initial) state =
      target state + (1 - 2 * switching) ^ steps * (prepared initial state - target state) :=
  every_finite_preparation_has_its_actual_state_weights

example : ∀ switching : Real, (0 < switching ∧ switching ≤ 1) →
    ∀ initial final, ∃ steps : Nat, steps ≤ 1 ∧
      0 < (update switching).evolveSteps steps (prepared initial) final := a_positive_switch_can_reach_every_state

example : ∀ (initial : Bool) (steps : Nat),
    (update 1).evolveSteps steps (prepared initial) = prepared (trajectory initial steps) :=
  the_alternating_trajectory_is_the_actual_prepared_law

example : ∀ (initial : Bool) (steps : Nat),
    |(update 1).evolveSteps steps (prepared initial) true - target true| = 1 / 2 :=
  the_prepared_distribution_stays_a_fixed_distance_from_equilibrium

example : (update 1).DetailedBalanceAt target ∧ (update 1).NonvacuousFiniteStationaryUpdateAt target ∧
    (∀ initial final, ∃ steps : Nat, steps ≤ 1 ∧ 0 < (update 1).evolveSteps steps (prepared initial) final) ∧
    ∀ initial, ¬Tendsto (fun steps => (update 1).evolveSteps steps (prepared initial) true)
      atTop (𝓝 (target true)) := balance_and_reachability_do_not_supply_distribution_convergence

example : ∀ (initial : Bool) (steps : Nat),
    signal (trajectory initial steps) = (-1 : Real) ^ steps * signal initial :=
  the_signed_trajectory_has_the_exact_alternating_value

example : ∀ (initial : Bool) (count : Nat),
    |∑ step ∈ Finset.range count, signal (trajectory initial step)| ≤ 1 :=
  the_actual_empirical_sum_has_a_uniform_bound

example : ∀ (initial : Bool) (count : Nat), 0 < count →
    |sampleMean initial count - observableMean target signal| ≤ 1 / (count : Real) :=
  every_nonempty_sample_has_the_actual_inverse_count_error

example : (∀ tolerance : Real, 0 < tolerance → ∃ cutoff : Nat, 0 < cutoff ∧
    ∀ initial count, cutoff ≤ count → |sampleMean initial count - observableMean target signal| < tolerance) ∧
    (∀ initial, ¬Tendsto (fun steps => (update 1).evolveSteps steps (prepared initial) true)
      atTop (𝓝 (target true))) :=
  all_alternating_sample_averages_converge_despite_failed_distribution_convergence

example : ∀ switching : Real, (0 < switching ∧ switching < 1) → ∀ initial : Bool,
    (∀ state, Tendsto (fun steps => (update switching).evolveSteps steps (prepared initial) state)
      atTop (𝓝 (target state))) ∧
    Tendsto (fun steps => observableMean ((update switching).evolveSteps steps (prepared initial)) signal)
      atTop (𝓝 0) := positive_switching_and_holding_restore_relaxation

example : (∀ steps, (update (3 / 4)).evolveSteps steps (prepared false) true =
    1 / 2 - (1 / 2) * (-1 / 2 : Real) ^ steps) ∧
    Tendsto (fun steps => observableMean ((update (3 / 4)).evolveSteps steps (prepared false)) signal)
      atTop (𝓝 0) := a_negative_relaxation_mode_still_converges

#print axioms balance_and_reachability_do_not_supply_distribution_convergence
#print axioms all_alternating_sample_averages_converge_despite_failed_distribution_convergence
#print axioms positive_switching_and_holding_restore_relaxation
