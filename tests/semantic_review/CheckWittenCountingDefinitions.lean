import PhysicsLogic.Papers.WittenIndex1982

open PhysicsLogic.Papers.WittenIndex1982

example (m : PseudoInvariantMultiplet) (r : Nat) :
    m.RealizesVConstruction r = (m.componentCount = r + 1 ∧ m.twiceSpin = r) := rfl

example (m : PseudoInvariantMultiplet) :
    m.HasSpinParity = ((-1 : Int) ^ m.fermionSignExponent = (-1 : Int) ^ m.twiceSpin) := rfl

example (m : PseudoInvariantMultiplet) :
    m.IndexContribution = (-1 : Int) ^ m.fermionSignExponent * Int.ofNat m.componentCount := rfl

example (n : Nat) : pseudoInvariantBranchIndex n = (-1 : Int) ^ n * Int.ofNat n := rfl
