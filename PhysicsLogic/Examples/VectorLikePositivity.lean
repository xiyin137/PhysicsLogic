import PhysicsLogic.QFT.GaugeTheory.VectorLike

/-!
# Vector-Like Positivity Example

This example consumes the reusable vector-like gauge-theory substrate: positive
Euclidean weight factors multiply to a positive total weight, and the simplest
left/right complex-line pair has an explicit nondegenerate pairing.
-/

set_option autoImplicit false

namespace PhysicsLogic.Examples.VectorLikePositivity

open PhysicsLogic.QFT.GaugeTheory

theorem unitWeight_total :
    unitPositiveEuclideanWeight.totalWeight = 1 :=
  unitPositiveEuclideanWeight_totalWeight

theorem unitWeight_positive :
    0 < unitPositiveEuclideanWeight.totalWeight :=
  unitPositiveEuclideanWeight.totalWeight_pos

theorem positiveWeight_nonzero (weight : PositiveEuclideanWeight) :
    weight.totalWeight ≠ 0 :=
  weight.totalWeight_ne_zero

theorem trivialPair_leftAction (g : PUnit) (ψ : ℂ) :
    trivialVectorLikeFermionPair.leftAction g ψ = ψ :=
  rfl

theorem trivialPair_pairing (ψ χ : ℂ) :
    trivialVectorLikeFermionPair.conjugatePairing ψ χ = ψ * χ :=
  rfl

end PhysicsLogic.Examples.VectorLikePositivity
