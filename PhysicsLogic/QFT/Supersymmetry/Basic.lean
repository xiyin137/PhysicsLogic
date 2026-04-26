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
  bosonicSector : State -> Prop
  fermionicSector : State -> Prop
  bosonicSector_iff_fixed :
    ∀ state, bosonicSector state ↔ parityOperator state = state
  fermionicSector_iff_neg :
    letI := quantumStateSpace
    ∀ state, fermionicSector state ↔ parityOperator state = -state
  bosonicSector_substantive : ∃ state, bosonicSector state
  fermionicSector_substantive : ∃ state, fermionicSector state
  sectorIntersection_zero :
    letI := quantumStateSpace
    ∀ state, bosonicSector state -> fermionicSector state -> state = 0
  sectorDecomposition :
    letI := quantumStateSpace
    ∀ state, ∃ boson fermion,
      bosonicSector boson ∧ fermionicSector fermion ∧ state = boson + fermion
  gradingSupport : SupportId
  notes : String := ""

/-- Vacuum data for a typed supersymmetric state space. -/
structure SupersymmetricVacuumCriterion (space : Z2GradedStateSpace.{u}) where
  id : String
  isVacuum : space.State -> Prop
  zeroEnergyCondition : space.State -> Prop
  annihilatedBySupercharges : space.State -> Prop
  support : SupportId
  notes : String := ""

def SupersymmetricVacuumCriterion.HasVacuum
    {space : Z2GradedStateSpace.{u}}
    (criterion : SupersymmetricVacuumCriterion space) : Prop :=
  ∃ state, criterion.isVacuum state

end PhysicsLogic.QFT.Supersymmetry
