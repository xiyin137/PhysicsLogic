import PhysicsLogic.Framework.SpectralGapClustering

open PhysicsLogic.Framework.QuantumCommutator PhysicsLogic.Framework.QuantumGroundSector

variable {A : Type*} [CStarAlgebra A]

example (a b : A) : PhysicsLogic.Framework.QuantumCommutator.commutator a b = a * b - b * a := rfl
example (d : TimeEvolution (Operator := A)) (t : Real) (a : A) :
    evolve d t a = d (Multiplicative.ofAdd t) a := rfl
example (d : TimeEvolution (Operator := A)) (t : Real) (a b : A) :
    commutatorNorm d a b t = ‖evolve d t a * b - b * evolve d t a‖ := rfl
example (h a : A) (t : Real) : finiteVolumeHeisenberg h t a =
    NormedSpace.exp ((Complex.I * (t : Complex)) • h) * a *
      NormedSpace.exp ((-Complex.I * (t : Complex)) • h) := rfl
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace Complex H]
    (v : H) (a : H →L[Complex] H) : vectorState v a = inner Complex v (a v) := rfl
