import PhysicsLogic.Papers.HughesRobinsonBeltranLopez1960

open PhysicsLogic.Papers.HughesRobinsonBeltranLopez1960.RankTwoNuclearSpectrum

example (n : Nat) (w q : Real) (i : Fin (n + 1)) : levelEnergy n w q i =
    w * ((i.val : Real) - (n : Real) / 2) +
      q * (3 * ((i.val : Real) - (n : Real) / 2) ^ 2 -
        ((n : Real) / 2) * ((n : Real) / 2 + 1)) := rfl

example (n : Nat) (w q : Real) (i : Fin n) : adjacentFrequency n w q i =
    levelEnergy n w q i.succ - levelEnergy n w q i.castSucc := rfl
