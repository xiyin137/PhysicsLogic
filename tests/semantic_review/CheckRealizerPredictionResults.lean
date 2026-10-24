import PhysicsLogicConsumer.StatMech

open PhysicsLogic.Paradigm.ReductionAndEmergence
open PhysicsLogic.Paradigm.ReductionAndOntologyPositions
open PhysicsLogicConsumer.StatMech.StateSufficiencyReuse
open PhysicsLogicConsumer.StatMech.RealizerPrediction

example : ∀ time initial,
    retainedState time initial =
        ![(PhysicsLogicConsumer.StatMech.InitialEnsembleReuse.propagator time).mulVec initial 0,
          (PhysicsLogicConsumer.StatMech.InitialEnsembleReuse.propagator time).mulVec initial 1] ∧
      (PhysicsLogicConsumer.StatMech.InitialEnsembleReuse.propagator time).mulVec initial 2 = initial 2 :=
  the_retained_pair_is_the_actual_full_propagator_readout
example {Value : Type*} : ∀ (readout : (Fin 2 → Real) → Value) state,
    (predictionRealization readout).MultipleRealization (readout state) :=
  every_retained_pair_has_distinct_full_realizers
example {Value : Type*} : ∀ (readout : (Fin 2 → Real) → Value),
    (predictionRealization readout).DerivationBridge :=
  the_actual_projected_prediction_has_a_derivation_bridge
example {Value : Type*} : ∀ (readout : (Fin 2 → Real) → Value) state time future,
    AutonomousEmergenceAt (predictionRealization readout) (readout state) (time, future) ↔
      ∀ initial, readout (retainedState 0 initial) = readout state →
        readout (retainedState time initial) = future :=
  selected_robust_prediction_iff_every_compatible_initial_state_agrees
example : ∀ state time future,
    AutonomousEmergenceAt (predictionRealization id) state (time, future) ↔
      update time state = future := the_pair_prediction_is_exactly_the_computed_rotation
example : ∀ state, ¬(predictionRealization id).UniqueMicroRecovery state :=
  a_closed_pair_description_does_not_uniquely_recover_the_full_initial_state
example : ∀ state time,
    DerivationalReductionAt (predictionRealization id) state (time, update time state) ∧
      AutonomousEmergenceAt (predictionRealization id) state (time, update time state) :=
  the_pair_prediction_is_both_derivationally_reduced_and_robust
example : ∀ present time future,
    AutonomousEmergenceAt (predictionRealization (fun state => state 0)) present (time, future) ↔
      Real.sin time = 0 ∧ future = Real.cos time * present :=
  a_robust_scalar_prediction_requires_the_missing_momentum_coefficient_to_vanish
example : ∀ present,
    AutonomousEmergenceAt (predictionRealization (fun state => state 0)) present (Real.pi, -present) ∧
      ¬∃ predict : Real → Real, ∀ initial,
        predict (position 0 initial) = position (Real.pi / 2) initial :=
  one_robust_half_period_prediction_does_not_supply_closed_position_evolution
example : ∀ present,
    AutonomousEmergenceAt (predictionRealization (fun state => state 0)) present (Real.pi, -present) ∧
      ¬PhysicsLogic.Framework.InitialEnsemblePrediction.MeasurableStateClosureOn position (Set.Ici 0) :=
  selected_behavior_autonomy_does_not_supply_effective_state_closure
example : ∀ first second state, update first (update second state) = update (first + second) state :=
  the_selected_rotation_composes_without_the_hidden_coordinate
example : PhysicsLogic.Framework.InitialEnsemblePrediction.MeasurableStateClosureOn retainedState (Set.Ici 0) :=
  the_retained_subsystem_has_exact_measurable_prediction_closure

#print axioms selected_robust_prediction_iff_every_compatible_initial_state_agrees
#print axioms the_pair_prediction_is_both_derivationally_reduced_and_robust
#print axioms a_closed_pair_description_does_not_uniquely_recover_the_full_initial_state
#print axioms a_robust_scalar_prediction_requires_the_missing_momentum_coefficient_to_vanish
#print axioms one_robust_half_period_prediction_does_not_supply_closed_position_evolution
#print axioms selected_behavior_autonomy_does_not_supply_effective_state_closure
