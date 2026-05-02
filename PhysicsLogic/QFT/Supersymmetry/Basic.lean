import PhysicsLogic.PaperLogic.Support
import PhysicsLogic.Quantum.Basic

/-!
# Supersymmetry Basics

Reusable metadata for supersymmetric systems. These structures record the
objects and supports needed by paper formalizations without trying to prove the
deep spectral or representation-theoretic facts.
-/

set_option autoImplicit false

namespace PhysicsLogic.QFT.Supersymmetry

open PhysicsLogic.PaperLogic
open PhysicsLogic.Quantum

universe u

inductive FermionParity where
  | bosonic
  | fermionic
deriving DecidableEq, Repr

def FermionParity.opposite : FermionParity -> FermionParity
  | .bosonic => .fermionic
  | .fermionic => .bosonic

/-- A genuinely typed `Z₂`-graded Hilbert/state space. The grading is an
operator, not a total function assigning every vector a definite boson/fermion
label. Bosonic and fermionic sectors are eigenspaces of the parity operator,
and arbitrary states decompose into sector components. -/
structure Z2GradedStateSpace where
  id : String
  State : Type u
  quantumStateSpace : QuantumStateSpace State
  parityOperator : State -> State
  parityOperatorLinear :
    letI := quantumStateSpace
    ∀ (a : ℂ) (ψ φ : State),
      parityOperator (a • ψ + φ) = a • parityOperator ψ + parityOperator φ
  parityInvolution : ∀ state, parityOperator (parityOperator state) = state
  paritySelfAdjoint :
    letI := quantumStateSpace
    ∀ ψ φ : State,
      @inner ℂ State _ ψ (parityOperator φ) =
        @inner ℂ State _ (parityOperator ψ) φ
  bosonicSector_substantive : ∃ state, parityOperator state = state
  fermionicSector_substantive :
    letI := quantumStateSpace
    ∃ state, parityOperator state = -state
  sectorIntersection_zero :
    letI := quantumStateSpace
    ∀ state, parityOperator state = state -> parityOperator state = -state -> state = 0
  sectorDecomposition :
    letI := quantumStateSpace
    ∀ state, ∃ boson fermion,
      parityOperator boson = boson ∧ parityOperator fermion = -fermion ∧
        state = boson + fermion
  gradingSupport : SupportId
  notes : String := ""

namespace Z2GradedStateSpace

/-- The bosonic sector is the `+1` eigenspace of fermion parity. -/
structure bosonicSector (space : Z2GradedStateSpace.{u})
    (state : space.State) : Prop where
  /-- The selected state is fixed by fermion parity. -/
  parity_eq_self : space.parityOperator state = state

/-- The fermionic sector is the `-1` eigenspace of fermion parity. -/
structure fermionicSector (space : Z2GradedStateSpace.{u})
    (state : space.State) : Prop where
  /-- The selected state is negated by fermion parity. -/
  parity_eq_neg :
    letI := space.quantumStateSpace
    space.parityOperator state = -state

end Z2GradedStateSpace

end PhysicsLogic.QFT.Supersymmetry
