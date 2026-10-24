import PhysicsLogic.Papers.KaplanSavageWise1998

open PhysicsLogic.Paradigm
open PhysicsLogic.Papers.KaplanSavageWise1998.ContactPowerCounting

example {Term Order Regime : Type}
    (c : EffectiveTheory.PowerCountingContext Term Order Regime)
    (vertex : Nat -> Term) (exponent : Int -> Order) (r : Regime)
    (couplings : Nat -> Int) (loop : Int) :
    InterpretsContactCountingAt c vertex exponent r couplings loop ↔
      (∀ n q (_ : q ≤ 0), c.contributesAt (vertex n) r (exponent q) ↔
        couplings n + 2 * (n : Int) = q) ∧
      (∀ n q (_ : q ≤ 0), c.retainedThrough (vertex n) (exponent q) ↔
        ∃ v : List Nat, v ≠ [] ∧ n ∈ v ∧
          momentumOrder couplings loop v ≤ q) ∧
      (∀ n, c.resummedAt (vertex n) r ↔
        ∀ bound : Nat, ∃ v : List Nat, v ≠ [] ∧
          momentumOrder couplings loop v ≤ 0 ∧ bound < v.count n) ∧
      (∀ n, c.perturbativeAt (vertex n) r ↔
        ∃ bound : Nat, ∀ v : List Nat, v ≠ [] →
          momentumOrder couplings loop v ≤ 0 → v.count n ≤ bound) := Iff.rfl
