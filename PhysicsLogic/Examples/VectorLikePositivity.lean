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

def reflectionPairOrderParameter : ReflectionPairObservable
  | .plus => 1
  | .minus => -1

theorem reflectionPairOrderParameter_odd :
    ReflectionOddPairObservable reflectionPairOrderParameter := by
  intro A
  cases A <;> norm_num [ReflectionPairConfig.reflect, reflectionPairOrderParameter]

theorem unitWeight_reflectionPairWeight_positive (A : ReflectionPairConfig) :
    0 < unitPositiveEuclideanWeight.reflectionPairWeight A :=
  unitPositiveEuclideanWeight.reflectionPairWeight_positive A

theorem reflectionPairOrderParameter_expectation_zero :
    reflectionPairWeightedExpectation
      unitPositiveEuclideanWeight.reflectionPairWeight
      reflectionPairOrderParameter = 0 :=
  reflectionPairWeightedExpectation_eq_zero_of_invariant_odd
    unitPositiveEuclideanWeight.reflectionPairWeight_invariant
    reflectionPairOrderParameter_odd

theorem trivialPair_leftAction (g : PUnit) (ψ : ℂ) :
    trivialVectorLikeFermionPair.leftAction g ψ = ψ :=
  rfl

theorem trivialPair_pairing (ψ χ : ℂ) :
    trivialVectorLikeFermionPair.conjugatePairing ψ χ = ψ * χ :=
  rfl

end PhysicsLogic.Examples.VectorLikePositivity
