import PhysicsLogicConsumer.UnitaryInfluence

open PhysicsLogicConsumer.UnitaryInfluence
open PhysicsLogic.Framework.QuantumCommutator PhysicsLogic.Framework.QuantumGroundSector
open scoped ComplexOrder

example : ‖initial‖ = 1 ∧ IsSelfAdjoint readout ∧ commutatorNorm dynamics readout operation 0 = 0 ∧
    ∀ epsilon velocity : Real, 0 < epsilon → 0 < velocity → ∃ t : Real,
      0 < t ∧ velocity * t < 1 ∧ commutatorNorm dynamics readout operation t < epsilon ∧
      after t ≠ before t ∧ ‖after t - before t‖ < epsilon :=
  small_bounds_do_not_supply_an_exact_propagation_front

example : ∀ t : Real, before t = 0 ∧ after t = -(Real.sin t : Complex) := actual_before_and_after_expectations
example : (operation : Op) initial = inputVector 1 := the_operation_flips_only_the_first_qubit
example : ‖initial‖ = 1 := the_initial_vector_is_normalized
example : Commute readout (operation : Op) := the_two_tensor_factors_commute
example : IsSelfAdjoint readout := the_readout_is_selfadjoint
example : after 0 = before 0 := the_library_excludes_an_immediate_change
example : ‖(operation : Op) initial‖ = 1 ∧ vectorState ((operation : Op) initial) 1 = 1 ∧
    ∀ a : Op, 0 ≤ vectorState ((operation : Op) initial) (star a * a) := the_library_preserves_the_prepared_state
example : ∀ t : Real, evolve dynamics t readout =
    toOp (unitaryMatrix t * readoutMatrix * unitaryMatrix (-t)) := actual_evolution_is_diagonal_conjugation
example : ∀ t b : Real, commutatorNorm dynamics readout operation t ≤ b → ‖after t - before t‖ ≤ b :=
  the_library_controls_the_actual_readout_change
example : Continuous (fun t => commutatorNorm dynamics readout operation t) := the_commutator_norm_is_continuous
example : ∀ t : Real, 0 < t → t < Real.pi → after t ≠ before t := every_time_between_zero_and_pi_changes_the_readout

#print axioms small_bounds_do_not_supply_an_exact_propagation_front
