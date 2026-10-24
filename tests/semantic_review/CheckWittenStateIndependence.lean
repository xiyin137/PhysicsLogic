import PhysicsLogic.Papers.WittenIndex1982.CartanFock

open Module PhysicsLogic.Papers.WittenIndex1982.CartanFock

example : ∀ (rank : Nat) (character : VacuumCharacter)
    (component : Fin (rank + 1)) (scalar : Complex),
    spinComponentScaling rank scalar (candidate rank character component) =
      scalar ^ component.val • candidate rank character component :=
  PhysicsLogic.Papers.WittenIndex1982.CartanFock.spin_component_scaling_of_actual_candidate

example : ∀ (rank : Nat) (character : VacuumCharacter),
    LinearIndependent Complex (candidate rank character) ↔
      ∀ component, candidate rank character component ≠ 0 :=
  PhysicsLogic.Papers.WittenIndex1982.CartanFock.actual_candidates_are_independent_iff_each_is_nonzero

example : ∀ {colors : Nat} (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex)
    (character : VacuumCharacter),
    SourceStateClassification frame character ↔ SourceNonzeroStateClassification frame character :=
  PhysicsLogic.Papers.WittenIndex1982.CartanFock.source_state_classification_iff_nonzero_candidates_and_complete_span

example : (∀ _component : Fin 2, vacuum 2 ≠ 0) ∧
    vacuum 2 ∈ physicalSpace ThreeColorDiagnostic.frame .invariant ∧
      ¬LinearIndependent Complex (fun _component : Fin 2 => vacuum 2) :=
  PhysicsLogic.Papers.WittenIndex1982.CartanFock.ThreeColorDiagnostic.counting_the_same_nonzero_gauge_singlet_twice_does_not_give_two_states

#print axioms PhysicsLogic.Papers.WittenIndex1982.CartanFock.spin_component_scaling_of_actual_candidate
#print axioms PhysicsLogic.Papers.WittenIndex1982.CartanFock.actual_candidates_are_independent_iff_each_is_nonzero
#print axioms PhysicsLogic.Papers.WittenIndex1982.CartanFock.source_state_classification_iff_nonzero_candidates_and_complete_span
#print axioms PhysicsLogic.Papers.WittenIndex1982.CartanFock.ThreeColorDiagnostic.counting_the_same_nonzero_gauge_singlet_twice_does_not_give_two_states
