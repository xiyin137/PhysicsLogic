import PhysicsLogicConsumer.PeriodicSampling

open PhysicsLogicConsumer.PeriodicSampling
open UniformControl PhysicsLogic.Framework.FiniteTransitionKernel

example : ∀ (first second : Bool → Real) (error : Real),
    lawComparison.ControlledApproximation first second () (fun _ => True) error ↔
      NormalizedWeightsAt first ∧ NormalizedWeightsAt second ∧
        ∀ state, |first state - second state| ≤ error := law_comparison_iff_normalized_statewise_error

example : ∀ (switching : Real) (initial state : Bool) (steps : Nat),
    |(update switching).evolveSteps steps (prepared initial) state - target state| =
      |1 - 2 * switching| ^ steps / 2 := the_actual_statewise_error_is_the_mode_modulus

example : ∀ (gap switching : Real), (gap ≤ switching ∧ switching ≤ 1 - gap) →
    ∀ (initial state : Bool) (steps : Nat),
      |(update switching).evolveSteps steps (prepared initial) state - target state| ≤
        (1 - 2 * gap) ^ steps / 2 := a_gap_from_both_endpoints_bounds_every_prepared_error

example : ∀ gap : Real, 0 < gap → gap ≤ 1 / 2 →
    ∀ tolerance : Real, 0 < tolerance → ∃ cutoff : Nat,
      ∀ switching, gap ≤ switching ∧ switching ≤ 1 - gap → ∀ initial state steps, cutoff ≤ steps →
        |(update switching).evolveSteps steps (prepared initial) state - target state| < tolerance :=
  a_fixed_positive_gap_gives_one_uniform_relaxation_cutoff

example : ∀ gap : Real, 0 < gap → gap ≤ 1 / 2 →
    ∀ tolerance : Real, 0 < tolerance → ∃ cutoff : Nat,
      ∀ switching, gap ≤ switching ∧ switching ≤ 1 - gap → ∀ initial steps, cutoff ≤ steps →
        lawComparison.ControlledApproximation ((update switching).evolveSteps steps (prepared initial))
          target () (fun _ => True) tolerance := the_library_certifies_eventual_control_on_every_gapped_band

example : ∀ switching : Real, (0 < switching ∧ switching < 1) →
    ∀ tolerance : Real, 0 < tolerance → ∃ cutoff : Nat, ∀ initial steps, cutoff ≤ steps →
      lawComparison.ControlledApproximation ((update switching).evolveSteps steps (prepared initial))
        target () (fun _ => True) tolerance := each_positive_update_eventually_has_controlled_equilibrium_error

example : ∀ count : Nat, let switching : Real := 1 / (8 * ((count : Real) + 1))
    0 < switching ∧ switching < 1 ∧
      3 / 8 ≤ |(update switching).evolveSteps count (prepared false) true - target true| :=
  a_positive_slow_update_has_large_error_at_any_proposed_count

example : ∀ count : Nat, let switching : Real := 1 - 1 / (8 * ((count : Real) + 1))
    0 < switching ∧ switching < 1 ∧
      3 / 8 ≤ |(update switching).evolveSteps count (prepared false) true - target true| :=
  a_near_periodic_update_also_has_large_error_at_any_proposed_count

example : (∀ switching : Real, 0 < switching ∧ switching < 1 →
    ∀ tolerance : Real, 0 < tolerance → ∃ cutoff : Nat, ∀ initial steps, cutoff ≤ steps →
      lawComparison.ControlledApproximation ((update switching).evolveSteps steps (prepared initial))
        target () (fun _ => True) tolerance) ∧
    ¬∃ cutoff : Nat, ∀ switching : Real, 0 < switching ∧ switching < 1 → ∀ steps, cutoff ≤ steps →
      lawComparison.ControlledApproximation ((update switching).evolveSteps steps (prepared false))
        target () (fun _ => True) (1 / 4) := pointwise_control_does_not_give_a_parameter_independent_burn_in

#print axioms law_comparison_iff_normalized_statewise_error
#print axioms the_library_certifies_eventual_control_on_every_gapped_band
#print axioms pointwise_control_does_not_give_a_parameter_independent_burn_in
