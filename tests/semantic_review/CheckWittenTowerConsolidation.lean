import PhysicsLogic.Papers.WittenIndex1982

open PhysicsLogic.Papers.WittenIndex1982

example : ∀ (tower : InvariantPairTower) (rank : Nat),
    tower.RealizesCartanPairPowers rank ↔
      (tower.stateCount = rank + 1 ∧
        (∀ level, level < rank → tower.pairCreationNextLevel level = some (level + 1)) ∧
        tower.pairCreationNextLevel rank = none ∧
        ∀ level, level < tower.stateCount →
          tower.fermionNumberAt level = 2 * level ∧ tower.chiralChargeAt level = 2 * level) :=
  PhysicsLogic.Papers.WittenIndex1982.InvariantPairTower.realizes_pair_powers_iff_the_full_source_constraints

example : ∀ (tower : InvariantPairTower) (rank : Nat)
    (reportedNext : Nat → Option Nat) (reportedNumber reportedCharge : Nat → Nat),
    (tower.stateCount = rank + 1 ∧
      (∀ level, level < rank → reportedNext level = some (level + 1)) ∧
      reportedNext rank = none ∧
      ∀ level, level < tower.stateCount →
        reportedNumber level = 2 * level ∧ reportedCharge level = 2 * level) ↔
      (tower.RealizesCartanPairPowers rank ∧
        (∀ level, level < rank → reportedNext level = tower.pairCreationNextLevel level) ∧
        reportedNext rank = tower.pairCreationNextLevel rank ∧
        ∀ level, level < tower.stateCount →
          reportedNumber level = tower.fermionNumberAt level ∧
            reportedCharge level = tower.chiralChargeAt level) :=
  PhysicsLogic.Papers.WittenIndex1982.InvariantPairTower.legacy_readouts_satisfy_the_source_iff_they_match_the_derived_readouts

example : ∀ {colors : Nat} (tower : InvariantPairTower)
    (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex),
    tower.RealizesCartanPairPowers (colors - 1) →
    CartanFock.SourceStateClassification frame .invariant →
      ∀ component : Fin ((colors - 1) + 1),
        component.val < tower.stateCount ∧
          CartanFock.HasCreationNumber
            (CartanFock.candidate (colors - 1) .invariant component)
            (tower.fermionNumberAt component.val) :=
  PhysicsLogic.Papers.WittenIndex1982.InvariantPairTower.classified_u_states_realize_the_derived_fermion_number

example : ∀ {colors : Nat} (tower : InvariantPairTower)
    (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex),
    tower.RealizesCartanPairPowers (colors - 1) →
    CartanFock.SourceStateClassification frame .invariant →
      ∀ component : Fin ((colors - 1) + 1),
        component.val < tower.stateCount ∧
          CartanFock.HasCreationNumber
            (CartanFock.candidate (colors - 1) .invariant component)
            (tower.chiralChargeAt component.val) :=
  PhysicsLogic.Papers.WittenIndex1982.InvariantPairTower.classified_u_states_realize_the_normalized_chiral_charge

example : ∀ (tower : InvariantPairTower) (rank level : Nat),
    tower.RealizesCartanPairPowers rank → level < rank →
      tower.pairCreationNextLevel level = some (level + 1) ∧
        CartanFock.uOperator rank * CartanFock.uOperator rank ^ level =
          CartanFock.uOperator rank ^ (level + 1) :=
  PhysicsLogic.Papers.WittenIndex1982.InvariantPairTower.the_derived_successor_agrees_with_actual_u_multiplication

example : ∀ tower : InvariantPairTower, tower.HasCommonEvenFermionParity :=
  PhysicsLogic.Papers.WittenIndex1982.InvariantPairTower.cartan_pair_powers_have_common_even_parity

#print axioms PhysicsLogic.Papers.WittenIndex1982.InvariantPairTower.classified_u_states_realize_the_derived_fermion_number
#print axioms PhysicsLogic.Papers.WittenIndex1982.InvariantPairTower.classified_u_states_realize_the_normalized_chiral_charge
