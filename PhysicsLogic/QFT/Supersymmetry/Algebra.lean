import Mathlib.Data.Fintype.Card
import PhysicsLogic.QFT.Supersymmetry.Basic

/-!
# Supersymmetry Algebra

This file must carry theorem-bearing SUSY substrate, not only records of
paper metadata.  The finite nonzero-energy block below is the first reusable
piece of the Witten-index pairing argument: once a supercharge and its adjoint
are supplied as inverse maps between the bosonic and fermionic eigenspaces of
a fixed nonzero energy, the multiplicities are derived to be equal.
-/

set_option autoImplicit false

namespace PhysicsLogic.QFT.Supersymmetry

open PhysicsLogic.PaperLogic
open PhysicsLogic.Quantum

universe u v

/-- A typed odd supercharge action on a graded Hilbert/state space. Oddness is
not a label on output states; it is anticommutation with the parity operator
and sector exchange on parity eigenspaces. -/
structure SuperchargeData (space : Z2GradedStateSpace.{u}) where
  name : String
  action : space.State -> space.State
  actionLinear :
    letI := space.quantumStateSpace
    ∀ (a : ℂ) (ψ φ : space.State),
      action (a • ψ + φ) = a • action ψ + action φ
  oddAnticommutesWithParity :
    letI := space.quantumStateSpace
    ∀ state : space.State,
      space.parityOperator (action state) = - action (space.parityOperator state)
  mapsBosonsToFermions :
    ∀ state, space.bosonicSector state -> space.fermionicSector (action state)
  mapsFermionsToBosons :
    ∀ state, space.fermionicSector state -> space.bosonicSector (action state)
  domainSupport : SupportId
  notes : String := ""

/-- Typed supersymmetry-algebra data. The closure relation is an equality of
state-space endomorphisms, not an unstructured proposition; different
dimensions and signatures can choose the right-hand side that includes
translations, Hamiltonian, central charges, or imported representation data. -/
structure SupersymmetryAlgebraData (space : Z2GradedStateSpace.{u}) where
  id : String
  CentralChargeSlot : Type v
  spacetimeDimension : Nat
  numberOfSupercharges : Nat
  supercharges : List (SuperchargeData space)
  selectedSupercharge : SuperchargeData space
  selectedSupercharge_mem : selectedSupercharge ∈ supercharges
  /-- The declared supercharge count is not a prose label; it is tied to the
      supplied algebra generators. Conventions about real versus complex
      components should be reflected in the list itself. -/
  numberOfSupercharges_eq_length : numberOfSupercharges = supercharges.length
  hamiltonian : space.State -> space.State
  hamiltonianLinear :
    letI := space.quantumStateSpace
    ∀ (a : ℂ) (ψ φ : space.State),
      hamiltonian (a • ψ + φ) = a • hamiltonian ψ + hamiltonian φ
  hamiltonianEven :
    ∀ state : space.State,
      space.parityOperator (hamiltonian state) =
        hamiltonian (space.parityOperator state)
  hamiltonianPreservesBosons :
    ∀ state, space.bosonicSector state -> space.bosonicSector (hamiltonian state)
  hamiltonianPreservesFermions :
    ∀ state, space.fermionicSector state -> space.fermionicSector (hamiltonian state)
  anticommutator :
    SuperchargeData space -> SuperchargeData space -> space.State -> space.State
  anticommutatorFormula :
    letI := space.quantumStateSpace
    ∀ Q₁ Q₂ state,
      anticommutator Q₁ Q₂ state =
        Q₁.action (Q₂.action state) + Q₂.action (Q₁.action state)
  closureRhs :
    SuperchargeData space -> SuperchargeData space -> space.State -> space.State
  closureRelation :
    ∀ Q₁, Q₁ ∈ supercharges ->
    ∀ Q₂, Q₂ ∈ supercharges ->
    ∀ state, anticommutator Q₁ Q₂ state = closureRhs Q₁ Q₂ state
  algebraSupport : SupportId
  centralChargeSlots : List CentralChargeSlot
  centralChargeSupport : SupportId
  notes : String := ""

namespace SupersymmetryAlgebraData

theorem superchargesNonempty
    {space : Z2GradedStateSpace.{u}}
    (algebra : SupersymmetryAlgebraData.{u, v} space) :
    algebra.supercharges ≠ [] := by
  intro h_empty
  have h_mem_nil :
      algebra.selectedSupercharge ∈
        ([] : List (SuperchargeData space)) := by
    simpa [h_empty] using algebra.selectedSupercharge_mem
  simp at h_mem_nil

end SupersymmetryAlgebraData

/-- Vacuum data for a typed supersymmetry algebra.

Vacua are represented by a witness carrier mapped into the ambient state space.
Their defining physics is tied to the selected Hamiltonian and supercharges,
rather than supplied as independent state predicates. -/
structure SupersymmetricVacuumCriterion
    (space : Z2GradedStateSpace.{u})
    (algebra : SupersymmetryAlgebraData.{u, v} space) where
  id : String
  VacuumLabel : Type u
  vacuumState : VacuumLabel -> space.State
  vacuumZeroEnergy :
    letI := space.quantumStateSpace
    ∀ label, algebra.hamiltonian (vacuumState label) = 0
  vacuumAnnihilatedBySupercharges :
    letI := space.quantumStateSpace
    ∀ label, ∀ Q, Q ∈ algebra.supercharges -> Q.action (vacuumState label) = 0
  support : SupportId
  notes : String := ""

namespace SupersymmetricVacuumCriterion

/-- Data witnessing that a state is a selected supersymmetric vacuum, via a
typed vacuum label. -/
structure VacuumStateWitness
    {space : Z2GradedStateSpace.{u}}
    {algebra : SupersymmetryAlgebraData.{u, v} space}
    (criterion : SupersymmetricVacuumCriterion.{u, v} space algebra)
    (state : space.State) where
  /-- The selected vacuum label whose state is the given ambient state. -/
  label : criterion.VacuumLabel
  /-- The selected vacuum label maps to the given ambient state. -/
  state_eq : criterion.vacuumState label = state

/-- Data witnessing that the criterion actually has a selected supersymmetric
vacuum.  The criterion itself does not require this witness: a target theory
may still be in the broken-SUSY branch until an index or dynamical argument
constructs such a label. -/
structure VacuumExistenceWitness
    {space : Z2GradedStateSpace.{u}}
    {algebra : SupersymmetryAlgebraData.{u, v} space}
    (criterion : SupersymmetricVacuumCriterion.{u, v} space algebra) where
  /-- A selected vacuum label satisfying the criterion's displayed laws. -/
  label : criterion.VacuumLabel

/-- Derived predicate view: a state is a selected supersymmetric vacuum when it
has a typed vacuum-label witness. -/
abbrev isVacuum
    {space : Z2GradedStateSpace.{u}}
    {algebra : SupersymmetryAlgebraData.{u, v} space}
    (criterion : SupersymmetricVacuumCriterion.{u, v} space algebra)
    (state : space.State) :=
  Nonempty (VacuumStateWitness criterion state)

def VacuumExistenceWitness.stateWitness
    {space : Z2GradedStateSpace.{u}}
    {algebra : SupersymmetryAlgebraData.{u, v} space}
    {criterion : SupersymmetricVacuumCriterion.{u, v} space algebra}
    (witness : VacuumExistenceWitness criterion) :
    VacuumStateWitness criterion (criterion.vacuumState witness.label) :=
  { label := witness.label
    state_eq := rfl }

/-- The zero-energy condition is the displayed Hamiltonian equation. -/
structure zeroEnergyCondition
    {space : Z2GradedStateSpace.{u}}
    {algebra : SupersymmetryAlgebraData.{u, v} space}
    (_criterion : SupersymmetricVacuumCriterion.{u, v} space algebra)
    (state : space.State) : Prop where
  /-- The selected Hamiltonian vanishes on the state. -/
  hamiltonian_zero :
    letI := space.quantumStateSpace
    algebra.hamiltonian state = 0

/-- Supercharge annihilation is the displayed vanishing of every listed
supercharge on the state. -/
structure annihilatedBySupercharges
    {space : Z2GradedStateSpace.{u}}
    {algebra : SupersymmetryAlgebraData.{u, v} space}
    (_criterion : SupersymmetricVacuumCriterion.{u, v} space algebra)
    (state : space.State) : Prop where
  /-- Every listed supercharge annihilates the state. -/
  all_supercharges_zero :
    letI := space.quantumStateSpace
    ∀ Q, Q ∈ algebra.supercharges -> Q.action state = 0

theorem exists_vacuum_of_witness
    {space : Z2GradedStateSpace.{u}}
    {algebra : SupersymmetryAlgebraData.{u, v} space}
    (criterion : SupersymmetricVacuumCriterion.{u, v} space algebra)
    (witness : VacuumExistenceWitness criterion) :
    ∃ state, criterion.isVacuum state := by
  exact
    ⟨criterion.vacuumState witness.label,
      ⟨witness.stateWitness⟩⟩

theorem exists_vacuum_of_label
    {space : Z2GradedStateSpace.{u}}
    {algebra : SupersymmetryAlgebraData.{u, v} space}
    (criterion : SupersymmetricVacuumCriterion.{u, v} space algebra)
    (label : criterion.VacuumLabel) :
    ∃ state, criterion.isVacuum state :=
  criterion.exists_vacuum_of_witness { label := label }

theorem exists_vacuum_of_nonempty
    {space : Z2GradedStateSpace.{u}}
    {algebra : SupersymmetryAlgebraData.{u, v} space}
    (criterion : SupersymmetricVacuumCriterion.{u, v} space algebra)
    (h_nonempty : Nonempty criterion.VacuumLabel) :
    ∃ state, criterion.isVacuum state := by
  rcases h_nonempty with ⟨label⟩
  exact criterion.exists_vacuum_of_label label

theorem isVacuum_zeroEnergy
    {space : Z2GradedStateSpace.{u}}
    {algebra : SupersymmetryAlgebraData.{u, v} space}
    (criterion : SupersymmetricVacuumCriterion.{u, v} space algebra)
    {state : space.State}
    (h_vacuum : criterion.isVacuum state) :
    criterion.zeroEnergyCondition state := by
  rcases h_vacuum with ⟨witness⟩
  exact ⟨by
    simpa [witness.state_eq] using criterion.vacuumZeroEnergy witness.label⟩

theorem isVacuum_annihilatedBySupercharges
    {space : Z2GradedStateSpace.{u}}
    {algebra : SupersymmetryAlgebraData.{u, v} space}
    (criterion : SupersymmetricVacuumCriterion.{u, v} space algebra)
    {state : space.State}
    (h_vacuum : criterion.isVacuum state) :
    criterion.annihilatedBySupercharges state := by
  rcases h_vacuum with ⟨witness⟩
  exact
    ⟨by
      intro Q hQ
      simpa [witness.state_eq] using
        criterion.vacuumAnnihilatedBySupercharges witness.label Q hQ⟩

end SupersymmetricVacuumCriterion

/-- A finite nonzero-energy SUSY pairing block.

The maps should ultimately be derived from the relations `Q² = 0` and
`H = (1 / 2) {Q, Q†}` on a concrete Hilbert-space model.  This structure is a
strictly smaller and theorem-bearing boundary: it records the two inverse maps
between one positive-energy bosonic eigenspace and its fermionic partner, and
the theorems below derive equality of multiplicities from those maps. -/
structure NonzeroEnergySUSYPairingBlock where
  BosonicEigenspace : Type u
  FermionicEigenspace : Type v
  bosonicFintype : Fintype BosonicEigenspace
  fermionicFintype : Fintype FermionicEigenspace
  energy : ℝ
  energy_ne_zero : energy ≠ 0
  superchargeMap : BosonicEigenspace -> FermionicEigenspace
  adjointSuperchargeMap : FermionicEigenspace -> BosonicEigenspace
  adjoint_supercharge_left_inverse :
    ∀ b, adjointSuperchargeMap (superchargeMap b) = b
  supercharge_adjoint_left_inverse :
    ∀ f, superchargeMap (adjointSuperchargeMap f) = f

namespace NonzeroEnergySUSYPairingBlock

/-- The supercharge map in a nonzero-energy block is injective because the
adjoint supercharge is a left inverse on the block. -/
theorem supercharge_injective (block : NonzeroEnergySUSYPairingBlock.{u, v}) :
    Function.Injective block.superchargeMap := by
  intro x y hxy
  calc
    x = block.adjointSuperchargeMap (block.superchargeMap x) :=
      (block.adjoint_supercharge_left_inverse x).symm
    _ = block.adjointSuperchargeMap (block.superchargeMap y) := by rw [hxy]
    _ = y := block.adjoint_supercharge_left_inverse y

/-- The supercharge map in a nonzero-energy block is surjective because every
fermionic eigenstate has an adjoint-supercharge preimage. -/
theorem supercharge_surjective (block : NonzeroEnergySUSYPairingBlock.{u, v}) :
    Function.Surjective block.superchargeMap := by
  intro f
  exact ⟨block.adjointSuperchargeMap f, block.supercharge_adjoint_left_inverse f⟩

/-- The paired supercharge maps are a bijection between the two eigenspaces. -/
theorem supercharge_bijective (block : NonzeroEnergySUSYPairingBlock.{u, v}) :
    Function.Bijective block.superchargeMap :=
  ⟨block.supercharge_injective, block.supercharge_surjective⟩

/-- The nonzero-energy SUSY block determines an equivalence of bosonic and
fermionic eigenspaces. -/
noncomputable def superchargeEquiv (block : NonzeroEnergySUSYPairingBlock.{u, v}) :
    block.BosonicEigenspace ≃ block.FermionicEigenspace where
  toFun := block.superchargeMap
  invFun := block.adjointSuperchargeMap
  left_inv := block.adjoint_supercharge_left_inverse
  right_inv := block.supercharge_adjoint_left_inverse

/-- Nonzero-energy paired SUSY multiplets contribute equal bosonic and
fermionic multiplicities. -/
theorem bosonic_card_eq_fermionic
    (block : NonzeroEnergySUSYPairingBlock.{u, v}) :
    letI : Fintype block.BosonicEigenspace := block.bosonicFintype
    letI : Fintype block.FermionicEigenspace := block.fermionicFintype
    Fintype.card block.BosonicEigenspace =
      Fintype.card block.FermionicEigenspace := by
  letI : Fintype block.BosonicEigenspace := block.bosonicFintype
  letI : Fintype block.FermionicEigenspace := block.fermionicFintype
  exact Fintype.card_congr block.superchargeEquiv

end NonzeroEnergySUSYPairingBlock

end PhysicsLogic.QFT.Supersymmetry
