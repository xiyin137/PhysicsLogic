import PhysicsLogic.Papers.WittenIndex1982.CartanFock

open Module PhysicsLogic.Papers.WittenIndex1982.CartanFock

example : ∀ (rank : Nat) (character : VacuumCharacter), SourceOperatorAlgebra rank →
    ∀ component, candidate rank character component ≠ 0 :=
  PhysicsLogic.Papers.WittenIndex1982.CartanFock.source_operator_algebra_derives_candidate_nonvanishing

example : ∀ {colors : Nat} (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex)
    (character : VacuumCharacter), SourceOperatorAlgebra (colors - 1) →
    (SourceStateClassification frame character ↔
      Submodule.span Complex (Set.range (candidate (colors - 1) character)) =
        physicalSpace frame character) :=
  PhysicsLogic.Papers.WittenIndex1982.CartanFock.source_operator_algebra_reduces_classification_to_complete_span

example : vOperator 1 (componentSpins 1 0) ≠ 0 ∧
    vOperator 1 (componentSpins 1 0) * vOperator 1 (componentSpins 1 0) = 0 :=
  PhysicsLogic.Papers.WittenIndex1982.CartanFock.a_nonzero_rank_one_v_component_can_have_zero_square

#print axioms PhysicsLogic.Papers.WittenIndex1982.CartanFock.source_operator_algebra_derives_candidate_nonvanishing
#print axioms PhysicsLogic.Papers.WittenIndex1982.CartanFock.source_operator_algebra_reduces_classification_to_complete_span
#print axioms PhysicsLogic.Papers.WittenIndex1982.CartanFock.a_nonzero_rank_one_v_component_can_have_zero_square

