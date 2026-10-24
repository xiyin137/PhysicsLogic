import PhysicsLogic.Papers.WittenIndex1982

open PhysicsLogic.Papers.WittenIndex1982

example (tower : InvariantPairTower) (level : Nat) :
    tower.pairCreationNextLevel level =
      (if level + 1 < tower.stateCount then some (level + 1) else none) := rfl

example (tower : InvariantPairTower) (level : Nat) :
    tower.fermionNumberAt level = 2 * level := rfl

example (tower : InvariantPairTower) (level : Nat) :
    tower.chiralChargeAt level = tower.fermionNumberAt level := rfl

example (tower : InvariantPairTower) (rank : Nat) :
    tower.RealizesCartanPairPowers rank ↔
      tower.stateCount = rank + 1 := Iff.rfl

example (tower : InvariantPairTower) (rank : Nat) :
    tower.HasCartanPairCreationChain rank ↔
      (∀ level, level < rank → tower.pairCreationNextLevel level = some (level + 1)) ∧
        tower.pairCreationNextLevel rank = none := Iff.rfl

example (tower : InvariantPairTower) :
    tower.HasCommonEvenFermionParity ↔
      ∀ level, level < tower.stateCount → tower.fermionNumberAt level % 2 = 0 := Iff.rfl

example (tower : InvariantPairTower) (colors : Nat) :
    tower.HasSUChiralChargeSequence colors ↔
      tower.stateCount = colors ∧ ∀ level, level < colors → tower.chiralChargeAt level = 2 * level := Iff.rfl
