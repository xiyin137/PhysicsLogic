import PhysicsLogic.Examples.CanonicalInstanceAudit
import PhysicsLogic.QFT.Supersymmetry.Index
import PhysicsLogic.QFT.Supersymmetry.PairedSpectrum
import Mathlib.Tactic

/-!
# Supersymmetric Quantum-Mechanics Validation Example

This module instantiates the supersymmetry interfaces on a finite-dimensional
two-mode fermionic Fock space.  The grading layer is substantive: fermion
parity, its eigensectors, and the sector decomposition are all proved.  The
file contains two SUSY-QM examples: the older zero-supercharge smoke test is
kept only for regression coverage, while the paired-spectrum model is the
substantive finite validation with a nonzero odd supercharge, Hamiltonian
computed from the anticommutator, and Witten index computed from zero-mode
imbalance.  The machine-readable audit at the end records that this file is
still not the canonical infinite-dimensional SUSY oscillator benchmark.
-/

set_option autoImplicit false

namespace PhysicsLogic.Examples.SUSYQuantumMechanics

open PhysicsLogic.PaperLogic
open PhysicsLogic.Quantum
open PhysicsLogic.QFT.Supersymmetry

private abbrev idx0 : Fin 4 := ⟨0, by decide⟩
private abbrev idx1 : Fin 4 := ⟨1, by decide⟩
private abbrev idx2 : Fin 4 := ⟨2, by decide⟩
private abbrev idx3 : Fin 4 := ⟨3, by decide⟩

/-- Two fermionic modes have four occupation-number basis states. -/
abbrev TwoModeFockState := FiniteDimQuantum 4

private def evenOccupationIndex (i : Fin 4) : Prop :=
  i = idx0 ∨ i = idx3

/-- Fermion parity: even occupation-number sectors are fixed, odd sectors pick
up a minus sign. -/
noncomputable def twoModeParityOperator (ψ : TwoModeFockState) :
    TwoModeFockState := by
  classical
  exact WithLp.toLp 2
    (fun i : Fin 4 => if evenOccupationIndex i then ψ i else -ψ i)

private noncomputable def bosonicPart (ψ : TwoModeFockState) :
    TwoModeFockState := by
  classical
  exact WithLp.toLp 2
    (fun i : Fin 4 => if evenOccupationIndex i then ψ i else 0)

private noncomputable def fermionicPart (ψ : TwoModeFockState) :
    TwoModeFockState := by
  classical
  exact WithLp.toLp 2
    (fun i : Fin 4 => if evenOccupationIndex i then 0 else ψ i)

private theorem eq_zero_of_eq_neg_complex {z : ℂ} (hz : z = -z) : z = 0 := by
  simpa using (CharZero.eq_neg_self_iff.mp hz)

private theorem twoModeParity_linear :
    ∀ (a : ℂ) (ψ φ : TwoModeFockState),
      twoModeParityOperator (a • ψ + φ) =
        a • twoModeParityOperator ψ + twoModeParityOperator φ := by
  intro a ψ φ
  ext i
  by_cases h : evenOccupationIndex i <;>
    simp [twoModeParityOperator, h, add_comm]

private theorem twoModeParity_involution :
    ∀ ψ : TwoModeFockState,
      twoModeParityOperator (twoModeParityOperator ψ) = ψ := by
  intro ψ
  ext i
  by_cases h : evenOccupationIndex i <;> simp [twoModeParityOperator, h]

private theorem twoModeParity_selfAdjoint :
    ∀ ψ φ : TwoModeFockState,
      @inner ℂ TwoModeFockState _ ψ (twoModeParityOperator φ) =
        @inner ℂ TwoModeFockState _ (twoModeParityOperator ψ) φ := by
  intro ψ φ
  simp [PiLp.inner_apply, twoModeParityOperator, evenOccupationIndex,
    idx0, idx3, Fin.sum_univ_four]

private theorem twoModeParity_zero :
    twoModeParityOperator (0 : TwoModeFockState) = 0 := by
  ext i
  simp [twoModeParityOperator]

private theorem twoMode_sectorIntersection_zero :
    ∀ state : TwoModeFockState,
      twoModeParityOperator state = state →
      twoModeParityOperator state = -state →
      state = 0 := by
  intro state hb hf
  have hneg : state = -state := by
    exact hb.symm.trans hf
  ext i
  exact eq_zero_of_eq_neg_complex (congrArg (fun ψ : TwoModeFockState => ψ i) hneg)

/-- Concrete `Z₂` grading for two fermionic modes. -/
noncomputable def twoModeFockGrading : Z2GradedStateSpace where
  id := "examples.susy_qm.two_mode_fock_grading"
  State := TwoModeFockState
  quantumStateSpace := inferInstance
  parityOperator := twoModeParityOperator
  parityOperatorLinear := twoModeParity_linear
  parityInvolution := twoModeParity_involution
  paritySelfAdjoint := twoModeParity_selfAdjoint
  bosonicSector := fun state => twoModeParityOperator state = state
  fermionicSector := fun state => twoModeParityOperator state = -state
  bosonicSector_iff_fixed := fun _ => Iff.rfl
  fermionicSector_iff_neg := fun _ => Iff.rfl
  bosonicSector_substantive := ⟨0, twoModeParity_zero⟩
  fermionicSector_substantive := ⟨0, by simpa using twoModeParity_zero⟩
  sectorIntersection_zero := twoMode_sectorIntersection_zero
  sectorDecomposition := by
    intro state
    refine ⟨bosonicPart state, fermionicPart state, ?_, ?_, ?_⟩
    · ext i
      by_cases h : evenOccupationIndex i <;>
        simp [bosonicPart, twoModeParityOperator, h]
    · ext i
      by_cases h : evenOccupationIndex i <;>
        simp [fermionicPart, twoModeParityOperator, h]
    · ext i
      by_cases h : evenOccupationIndex i <;>
        simp [bosonicPart, fermionicPart, h]
  gradingSupport := mkSupportId "examples.susy_qm.two_mode_fock_grading"
  notes := "Finite-dimensional two-mode fermion parity validation example."

noncomputable instance twoModeFockGradingQuantumStateSpace :
    QuantumStateSpace twoModeFockGrading.State :=
  twoModeFockGrading.quantumStateSpace

/-- The zero map is an odd supercharge on this grading.  It is trivial as a
Hamiltonian model, but it validates the sector-exchange and anticommutation
interfaces without adding analytic assumptions. -/
noncomputable def zeroOddSupercharge :
    SuperchargeData twoModeFockGrading where
  name := "zero odd supercharge"
  action := fun _ => 0
  actionLinear := by simp
  oddAnticommutesWithParity := by
    intro state
    change twoModeParityOperator (0 : TwoModeFockState) = -(0 : TwoModeFockState)
    simpa using twoModeParity_zero
  mapsBosonsToFermions := by
    intro state hstate
    change twoModeParityOperator (0 : TwoModeFockState) = -(0 : TwoModeFockState)
    simpa using twoModeParity_zero
  mapsFermionsToBosons := by
    intro state hstate
    change twoModeParityOperator (0 : TwoModeFockState) = (0 : TwoModeFockState)
    exact twoModeParity_zero
  domainSupport := mkSupportId "examples.susy_qm.zero_supercharge"
  notes := "Zero odd supercharge used only as a structural validation model."

/-- Trivial finite-dimensional SUSY algebra over the two-mode grading. -/
noncomputable def twoModeSUSYAlgebra :
    SupersymmetryAlgebraData.{0, 0} twoModeFockGrading where
  id := "examples.susy_qm.trivial_susy_algebra"
  CentralChargeSlot := PUnit
  spacetimeDimension := 1
  numberOfSupercharges := 1
  supercharges := [zeroOddSupercharge]
  superchargesNonempty := by simp
  numberOfSupercharges_eq_length := rfl
  hamiltonian := fun _ => 0
  hamiltonianLinear := by simp
  hamiltonianEven := by
    intro state
    change twoModeParityOperator (0 : TwoModeFockState) = (0 : TwoModeFockState)
    exact twoModeParity_zero
  hamiltonianPreservesBosons := by
    intro state hstate
    change twoModeParityOperator (0 : TwoModeFockState) = (0 : TwoModeFockState)
    exact twoModeParity_zero
  hamiltonianPreservesFermions := by
    intro state hstate
    change twoModeParityOperator (0 : TwoModeFockState) = -(0 : TwoModeFockState)
    simpa using twoModeParity_zero
  anticommutator := fun Q₁ Q₂ state => Q₁.action (Q₂.action state) + Q₂.action (Q₁.action state)
  anticommutatorFormula := by simp
  closureRhs := fun _ _ _ => 0
  closureRelation := by
    intro Q₁ hQ₁ Q₂ hQ₂ state
    simp at hQ₁ hQ₂
    simp [hQ₁, hQ₂, zeroOddSupercharge]
  algebraSupport := mkSupportId "examples.susy_qm.trivial_susy_algebra"
  centralChargeSlots := []
  centralChargeSupport := mkSupportId "examples.susy_qm.no_central_charge"
  notes := "Trivial algebra used to validate the typed SUSY algebra interface."

/-- Vacuum predicate for the trivial Hamiltonian example. -/
noncomputable def trivialVacuumCriterion :
    SupersymmetricVacuumCriterion twoModeFockGrading where
  id := "examples.susy_qm.trivial_vacuum_criterion"
  isVacuum := fun state => state = 0
  zeroEnergyCondition := fun state => twoModeSUSYAlgebra.hamiltonian state = 0
  annihilatedBySupercharges := fun state =>
    ∀ Q ∈ twoModeSUSYAlgebra.supercharges, Q.action state = 0
  support := mkSupportId "examples.susy_qm.trivial_vacuum_criterion"
  notes := "Ground-state criterion for the finite-dimensional validation model."

/-- A concrete SUSY quantum-mechanics package. -/
noncomputable def trivialSUSYQuantumMechanics : SUSYQuantumMechanics where
  id := "examples.susy_qm.trivial_system"
  stateSpace := twoModeFockGrading
  algebra := twoModeSUSYAlgebra
  traceClassSupport := mkSupportId "examples.susy_qm.finite_dimensional_trace"
  discreteSpectrumSupport := mkSupportId "examples.susy_qm.finite_dimensional_spectrum"
  vacuumCriterion := trivialVacuumCriterion
  notes := "Finite-dimensional validation model for SUSY-QM infrastructure."

/-- Positive regulator values for the finite-dimensional Witten-index example.
The positivity predicate is carried by a real scale, so the example does not
validate the index interface with a vacuous `True` condition. -/
structure ValidationBeta where
  value : ℝ
  positive : value > 0

private def validationBetaOne : ValidationBeta where
  value := 1
  positive := by norm_num

/-- Constant Witten-index data for the finite-dimensional validation model. -/
noncomputable def trivialWittenIndexData : WittenIndexData.{0, 0, 0, 0} where
  id := "examples.susy_qm.trivial_witten_index"
  system := trivialSUSYQuantumMechanics
  Beta := ValidationBeta
  TraceExpression := PUnit
  RegulatorParameter := PUnit
  positiveBeta := fun beta => beta.value > 0
  positiveBeta_nonempty := ⟨validationBetaOne, validationBetaOne.positive⟩
  indexValue := fun _ => 1
  traceExpressionAt := fun _ => PUnit.unit
  traceValue := fun _ => 1
  traceFormula := by
    intro b hb
    rfl
  regulatorParameter := PUnit.unit
  definitionSupport := mkSupportId "examples.susy_qm.trivial_index_definition"
  traceSupport := mkSupportId "examples.susy_qm.trivial_trace_evaluation"
  betaIndependenceSupport := mkSupportId "examples.susy_qm.trivial_beta_independence"
  positiveEnergyPairingSupport := mkSupportId "examples.susy_qm.trivial_pairing"
  notes := "Validation instance for typed Witten-index data."

theorem trivialWittenIndex_defined :
    WittenIndexDefined trivialWittenIndexData := by
  intro b hb
  rfl

theorem trivialWittenIndex_betaIndependent :
    WittenIndexBetaIndependent trivialWittenIndexData := by
  intro b₁ b₂ hb₁ hb₂
  rfl

theorem trivialWittenIndex_nonzero :
    WittenIndexNonzero trivialWittenIndexData := by
  refine ⟨validationBetaOne, validationBetaOne.positive, ?_⟩
  change (1 : Int) ≠ 0
  norm_num

/-- Occupation-number basis vector in the two-mode finite Fock space. -/
private noncomputable def basisState (j : Fin 4) : TwoModeFockState := by
  classical
  exact EuclideanSpace.single j 1

/-- A nonzero odd supercharge on the `|0⟩, |1⟩` paired subspace. It swaps the
bosonic `idx0` and fermionic `idx1` basis directions and annihilates the
remaining zero-mode directions. -/
private noncomputable def pairedSuperchargeAction (ψ : TwoModeFockState) :
    TwoModeFockState := by
  classical
  exact WithLp.toLp 2
    (fun i : Fin 4 =>
      if i = idx0 then ψ idx1
      else if i = idx1 then ψ idx0
      else 0)

private theorem pairedSupercharge_linear :
    ∀ (a : ℂ) (ψ φ : TwoModeFockState),
      pairedSuperchargeAction (a • ψ + φ) =
        a • pairedSuperchargeAction ψ + pairedSuperchargeAction φ := by
  intro a ψ φ
  ext i
  fin_cases i <;>
    simp [pairedSuperchargeAction, idx0, idx1]

private theorem pairedSupercharge_neg :
    ∀ state : TwoModeFockState,
      pairedSuperchargeAction (-state) = -pairedSuperchargeAction state := by
  intro state
  ext i
  fin_cases i <;>
    simp [pairedSuperchargeAction, idx0, idx1]

private theorem pairedSupercharge_odd :
    ∀ state : TwoModeFockState,
      twoModeParityOperator (pairedSuperchargeAction state) =
        - pairedSuperchargeAction (twoModeParityOperator state) := by
  intro state
  ext i
  fin_cases i <;>
    simp [pairedSuperchargeAction, twoModeParityOperator, evenOccupationIndex,
      idx0, idx1, idx3]

private theorem pairedSupercharge_mapsBosonsToFermions :
    ∀ state,
      twoModeFockGrading.bosonicSector state ->
        twoModeFockGrading.fermionicSector (pairedSuperchargeAction state) := by
  intro state hstate
  change twoModeParityOperator (pairedSuperchargeAction state) =
    -pairedSuperchargeAction state
  rw [pairedSupercharge_odd, hstate]

private theorem pairedSupercharge_mapsFermionsToBosons :
    ∀ state,
      twoModeFockGrading.fermionicSector state ->
        twoModeFockGrading.bosonicSector (pairedSuperchargeAction state) := by
  intro state hstate
  change twoModeParityOperator (pairedSuperchargeAction state) =
    pairedSuperchargeAction state
  rw [pairedSupercharge_odd, hstate]
  rw [pairedSupercharge_neg]
  simp

/-- Nonzero odd supercharge for the finite paired-spectrum validation model. -/
noncomputable def pairedOddSupercharge :
    SuperchargeData twoModeFockGrading where
  name := "paired finite-spectrum odd supercharge"
  action := pairedSuperchargeAction
  actionLinear := pairedSupercharge_linear
  oddAnticommutesWithParity := pairedSupercharge_odd
  mapsBosonsToFermions := pairedSupercharge_mapsBosonsToFermions
  mapsFermionsToBosons := pairedSupercharge_mapsFermionsToBosons
  domainSupport := mkSupportId "examples.susy_qm.paired_supercharge"
  notes := "Nonzero finite-dimensional odd supercharge swapping one boson/fermion pair."

theorem pairedOddSupercharge_nonzero :
    pairedOddSupercharge.action (basisState idx0) ≠ 0 := by
  intro h
  change pairedSuperchargeAction (basisState idx0) = (0 : TwoModeFockState) at h
  have hq : pairedSuperchargeAction (basisState idx0) = basisState idx1 := by
    ext i
    fin_cases i <;>
      simp [pairedSuperchargeAction, basisState, EuclideanSpace.single_apply,
        idx0, idx1]
  have hzero : basisState idx1 = (0 : TwoModeFockState) := hq.symm.trans h
  have hnorm := congrArg (fun ψ : TwoModeFockState => ‖ψ‖) hzero
  simp [basisState, EuclideanSpace.norm_single] at hnorm

/-- Hamiltonian computed as `{Q,Q}` for the finite paired-spectrum model. It
acts with positive energy on the paired `idx0/idx1` directions and vanishes on
the unpaired zero-mode directions. -/
private noncomputable def pairedHamiltonian (ψ : TwoModeFockState) :
    TwoModeFockState := by
  classical
  exact WithLp.toLp 2
    (fun i : Fin 4 =>
      if i = idx0 then (2 : ℂ) * ψ idx0
      else if i = idx1 then (2 : ℂ) * ψ idx1
      else 0)

private theorem pairedHamiltonian_linear :
    ∀ (a : ℂ) (ψ φ : TwoModeFockState),
      pairedHamiltonian (a • ψ + φ) =
        a • pairedHamiltonian ψ + pairedHamiltonian φ := by
  intro a ψ φ
  ext i
  fin_cases i <;>
    simp [pairedHamiltonian, idx0, idx1, mul_add] <;> ring

private theorem pairedHamiltonian_eq_anticommutator :
    ∀ state : TwoModeFockState,
      pairedSuperchargeAction (pairedSuperchargeAction state) +
          pairedSuperchargeAction (pairedSuperchargeAction state) =
        pairedHamiltonian state := by
  intro state
  ext i
  fin_cases i <;>
    simp [pairedHamiltonian, pairedSuperchargeAction, idx0, idx1, two_mul]

private theorem pairedHamiltonian_even :
    ∀ state : TwoModeFockState,
      twoModeParityOperator (pairedHamiltonian state) =
        pairedHamiltonian (twoModeParityOperator state) := by
  intro state
  ext i
  fin_cases i <;>
    simp [pairedHamiltonian, twoModeParityOperator, evenOccupationIndex,
      idx0, idx1, idx3]

private theorem pairedHamiltonian_neg :
    ∀ state : TwoModeFockState,
      pairedHamiltonian (-state) = -pairedHamiltonian state := by
  intro state
  ext i
  fin_cases i <;>
    simp [pairedHamiltonian, idx0, idx1]

private theorem pairedHamiltonian_preservesBosons :
    ∀ state,
      twoModeFockGrading.bosonicSector state ->
        twoModeFockGrading.bosonicSector (pairedHamiltonian state) := by
  intro state hstate
  change twoModeParityOperator (pairedHamiltonian state) = pairedHamiltonian state
  rw [pairedHamiltonian_even, hstate]

private theorem pairedHamiltonian_preservesFermions :
    ∀ state,
      twoModeFockGrading.fermionicSector state ->
        twoModeFockGrading.fermionicSector (pairedHamiltonian state) := by
  intro state hstate
  change twoModeParityOperator (pairedHamiltonian state) = -pairedHamiltonian state
  rw [pairedHamiltonian_even, hstate, pairedHamiltonian_neg]

/-- Nontrivial finite-dimensional SUSY algebra. The closure relation computes
the Hamiltonian from the displayed nonzero odd supercharge. -/
noncomputable def pairedSpectrumSUSYAlgebra :
    SupersymmetryAlgebraData.{0, 0} twoModeFockGrading where
  id := "examples.susy_qm.paired_spectrum_algebra"
  CentralChargeSlot := PUnit
  spacetimeDimension := 1
  numberOfSupercharges := 1
  supercharges := [pairedOddSupercharge]
  superchargesNonempty := by simp
  numberOfSupercharges_eq_length := rfl
  hamiltonian := pairedHamiltonian
  hamiltonianLinear := pairedHamiltonian_linear
  hamiltonianEven := pairedHamiltonian_even
  hamiltonianPreservesBosons := pairedHamiltonian_preservesBosons
  hamiltonianPreservesFermions := pairedHamiltonian_preservesFermions
  anticommutator := fun Q₁ Q₂ state => Q₁.action (Q₂.action state) + Q₂.action (Q₁.action state)
  anticommutatorFormula := by simp
  closureRhs := fun _ _ state => pairedHamiltonian state
  closureRelation := by
    intro Q₁ hQ₁ Q₂ hQ₂ state
    simp at hQ₁ hQ₂
    subst Q₁
    subst Q₂
    exact pairedHamiltonian_eq_anticommutator state
  algebraSupport := mkSupportId "examples.susy_qm.paired_spectrum_algebra"
  centralChargeSlots := []
  centralChargeSupport := mkSupportId "examples.susy_qm.no_central_charge"
  notes := "Finite paired-spectrum algebra with Hamiltonian computed from the supercharge anticommutator."

theorem pairedSpectrumHamiltonian_computed :
    ∀ state : TwoModeFockState,
      pairedSpectrumSUSYAlgebra.anticommutator
          pairedOddSupercharge pairedOddSupercharge state =
        pairedSpectrumSUSYAlgebra.hamiltonian state := by
  exact pairedHamiltonian_eq_anticommutator

/-- The single positive-energy bosonic direction in the finite model. -/
abbrev PositiveBosonicMode := PUnit

/-- The single positive-energy fermionic direction in the finite model. -/
abbrev PositiveFermionicMode := PUnit

noncomputable def positiveBosonicModeState (_ : PositiveBosonicMode) :
    TwoModeFockState :=
  basisState idx0

noncomputable def positiveFermionicModeState (_ : PositiveFermionicMode) :
    TwoModeFockState :=
  basisState idx1

/-- The displayed Hamiltonian gives the positive bosonic mode energy `2`. -/
theorem pairedPositiveBosonicMode_energy_two
    (mode : PositiveBosonicMode) :
    pairedSpectrumSUSYAlgebra.hamiltonian (positiveBosonicModeState mode) =
      (2 : ℂ) • positiveBosonicModeState mode := by
  change pairedHamiltonian (basisState idx0) = (2 : ℂ) • basisState idx0
  ext i
  fin_cases i <;>
    simp [pairedHamiltonian, basisState, EuclideanSpace.single_apply, idx0, idx1]

/-- The displayed Hamiltonian gives the positive fermionic mode energy `2`. -/
theorem pairedPositiveFermionicMode_energy_two
    (mode : PositiveFermionicMode) :
    pairedSpectrumSUSYAlgebra.hamiltonian (positiveFermionicModeState mode) =
      (2 : ℂ) • positiveFermionicModeState mode := by
  change pairedHamiltonian (basisState idx1) = (2 : ℂ) • basisState idx1
  ext i
  fin_cases i <;>
    simp [pairedHamiltonian, basisState, EuclideanSpace.single_apply, idx0, idx1]

/-- The concrete supercharge sends the positive bosonic mode to its fermionic
partner. -/
theorem pairedPositiveBoson_supercharge_to_fermion
    (mode : PositiveBosonicMode) :
    pairedOddSupercharge.action (positiveBosonicModeState mode) =
      positiveFermionicModeState PUnit.unit := by
  change pairedSuperchargeAction (basisState idx0) = basisState idx1
  ext i
  fin_cases i <;>
    simp [pairedSuperchargeAction, basisState, EuclideanSpace.single_apply,
      idx0, idx1]

/-- The concrete supercharge sends the positive fermionic mode back to its
bosonic partner. -/
theorem pairedPositiveFermion_supercharge_to_boson
    (mode : PositiveFermionicMode) :
    pairedOddSupercharge.action (positiveFermionicModeState mode) =
      positiveBosonicModeState PUnit.unit := by
  change pairedSuperchargeAction (basisState idx1) = basisState idx0
  ext i
  fin_cases i <;>
    simp [pairedSuperchargeAction, basisState, EuclideanSpace.single_apply,
      idx0, idx1]

/-- The concrete positive-energy block extracted from the finite model.  Its
maps are witnessed above by the actual supercharge action on the displayed
basis states. -/
noncomputable def pairedPositiveEnergyBlock :
    NonzeroEnergySUSYPairingBlock where
  BosonicEigenspace := PositiveBosonicMode
  FermionicEigenspace := PositiveFermionicMode
  bosonicFintype := inferInstance
  fermionicFintype := inferInstance
  energy := 2
  energy_ne_zero := by norm_num
  superchargeMap := fun _ => PUnit.unit
  adjointSuperchargeMap := fun _ => PUnit.unit
  adjoint_supercharge_left_inverse := by
    intro mode
    cases mode
    rfl
  supercharge_adjoint_left_inverse := by
    intro mode
    cases mode
    rfl

/-- The pairing block's forward map is the concrete model supercharge on the
positive-energy bosonic mode. -/
theorem pairedPositiveEnergyBlock_supercharge_matches_model
    (mode : PositiveBosonicMode) :
    pairedOddSupercharge.action (positiveBosonicModeState mode) =
      positiveFermionicModeState
        (pairedPositiveEnergyBlock.superchargeMap mode) := by
  cases mode
  exact pairedPositiveBoson_supercharge_to_fermion PUnit.unit

/-- The pairing block's inverse map is the concrete model supercharge on the
positive-energy fermionic mode. -/
theorem pairedPositiveEnergyBlock_adjoint_matches_model
    (mode : PositiveFermionicMode) :
    pairedOddSupercharge.action (positiveFermionicModeState mode) =
      positiveBosonicModeState
        (pairedPositiveEnergyBlock.adjointSuperchargeMap mode) := by
  cases mode
  exact pairedPositiveFermion_supercharge_to_boson PUnit.unit

/-- The concrete positive-energy block derives equal bosonic and fermionic
multiplicities from the reusable SUSY algebra theorem. -/
theorem pairedPositiveEnergyBlock_multiplicities_equal :
    letI : Fintype pairedPositiveEnergyBlock.BosonicEigenspace :=
      pairedPositiveEnergyBlock.bosonicFintype
    letI : Fintype pairedPositiveEnergyBlock.FermionicEigenspace :=
      pairedPositiveEnergyBlock.fermionicFintype
    Fintype.card pairedPositiveEnergyBlock.BosonicEigenspace =
      Fintype.card pairedPositiveEnergyBlock.FermionicEigenspace :=
  pairedPositiveEnergyBlock.bosonic_card_eq_fermionic

/-- The unpaired bosonic zero mode used by the finite-spectrum Witten-index
calculation. -/
noncomputable def unpairedBosonicZeroMode : TwoModeFockState :=
  basisState idx3

theorem unpairedBosonicZeroMode_isBosonic :
    twoModeFockGrading.bosonicSector unpairedBosonicZeroMode := by
  change twoModeParityOperator unpairedBosonicZeroMode = unpairedBosonicZeroMode
  ext i
  fin_cases i <;>
    simp [unpairedBosonicZeroMode, basisState, twoModeParityOperator,
      evenOccupationIndex, EuclideanSpace.single_apply, idx0, idx3]

theorem unpairedBosonicZeroMode_zeroEnergy :
    pairedSpectrumSUSYAlgebra.hamiltonian unpairedBosonicZeroMode = 0 := by
  change pairedHamiltonian unpairedBosonicZeroMode = (0 : TwoModeFockState)
  ext i
  fin_cases i <;>
    simp [pairedHamiltonian, unpairedBosonicZeroMode, basisState,
      EuclideanSpace.single_apply, idx0, idx1, idx3]

theorem unpairedBosonicZeroMode_superchargeAnnihilated :
    pairedOddSupercharge.action unpairedBosonicZeroMode = 0 := by
  change pairedSuperchargeAction unpairedBosonicZeroMode = (0 : TwoModeFockState)
  ext i
  fin_cases i <;>
    simp [pairedSuperchargeAction, unpairedBosonicZeroMode, basisState,
      EuclideanSpace.single_apply, idx0, idx1, idx3]

/-- Vacuum predicate for the nontrivial finite-spectrum model. -/
noncomputable def pairedSpectrumVacuumCriterion :
    SupersymmetricVacuumCriterion twoModeFockGrading where
  id := "examples.susy_qm.paired_spectrum_vacuum_criterion"
  isVacuum := fun state =>
    state = unpairedBosonicZeroMode ∧
      pairedSpectrumSUSYAlgebra.hamiltonian state = 0 ∧
      pairedOddSupercharge.action state = 0
  zeroEnergyCondition := fun state => pairedSpectrumSUSYAlgebra.hamiltonian state = 0
  annihilatedBySupercharges := fun state =>
    ∀ Q ∈ pairedSpectrumSUSYAlgebra.supercharges, Q.action state = 0
  support := mkSupportId "examples.susy_qm.paired_spectrum_vacuum_criterion"
  notes := "Bosonic zero mode unpaired by the positive-energy boson/fermion pair."

theorem pairedSpectrumVacuumCriterion_hasVacuum :
    pairedSpectrumVacuumCriterion.HasVacuum := by
  refine ⟨unpairedBosonicZeroMode, ?_⟩
  exact ⟨rfl, unpairedBosonicZeroMode_zeroEnergy,
    unpairedBosonicZeroMode_superchargeAnnihilated⟩

/-- Nontrivial finite-dimensional SUSY-QM package. -/
noncomputable def pairedSpectrumSUSYQuantumMechanics : SUSYQuantumMechanics where
  id := "examples.susy_qm.paired_spectrum_system"
  stateSpace := twoModeFockGrading
  algebra := pairedSpectrumSUSYAlgebra
  traceClassSupport := mkSupportId "examples.susy_qm.finite_dimensional_trace"
  discreteSpectrumSupport := mkSupportId "examples.susy_qm.finite_dimensional_spectrum"
  vacuumCriterion := pairedSpectrumVacuumCriterion
  notes := "Nontrivial finite-dimensional SUSY-QM validation model."

/-- Finite-spectrum data used to evaluate `Tr((-1)^F e^{-βH})`. Positive
boson/fermion pairs cancel, so only zero-mode imbalance contributes. -/
structure FiniteWittenTraceExpression where
  beta : ValidationBeta
  bosonicZeroModes : Nat
  fermionicZeroModes : Nat
  positiveBosonFermionPairs : Nat

def FiniteWittenTraceExpression.indexContribution
    (expr : FiniteWittenTraceExpression) : Int :=
  Int.ofNat expr.bosonicZeroModes - Int.ofNat expr.fermionicZeroModes

/-- The signed positive-energy contribution of matched boson/fermion pairs. -/
def FiniteWittenTraceExpression.positivePairContribution
    (expr : FiniteWittenTraceExpression) : Int :=
  Int.ofNat expr.positiveBosonFermionPairs -
    Int.ofNat expr.positiveBosonFermionPairs

/-- Total finite Witten trace contribution: zero-mode imbalance plus the
canceling contribution of positive-energy supermultiplets. -/
def FiniteWittenTraceExpression.signedTraceContribution
    (expr : FiniteWittenTraceExpression) : Int :=
  expr.indexContribution + expr.positivePairContribution

theorem FiniteWittenTraceExpression.positivePairs_cancel
    (expr : FiniteWittenTraceExpression) :
    expr.signedTraceContribution = expr.indexContribution := by
  simp [FiniteWittenTraceExpression.signedTraceContribution,
    FiniteWittenTraceExpression.positivePairContribution]

def pairedSpectrumTraceExpressionAt (beta : ValidationBeta) :
    FiniteWittenTraceExpression :=
  { beta := beta
    bosonicZeroModes := 1
    fermionicZeroModes := 0
    positiveBosonFermionPairs := 1 }

theorem pairedSpectrumPositivePairCancels (beta : ValidationBeta) :
    (pairedSpectrumTraceExpressionAt beta).positivePairContribution = 0 := by
  simp [pairedSpectrumTraceExpressionAt,
    FiniteWittenTraceExpression.positivePairContribution]

theorem pairedSpectrumIndexContribution_eq_one (beta : ValidationBeta) :
    (pairedSpectrumTraceExpressionAt beta).indexContribution = 1 := by
  simp [pairedSpectrumTraceExpressionAt,
    FiniteWittenTraceExpression.indexContribution]

theorem pairedSpectrumTraceValue_eq_one (beta : ValidationBeta) :
    (pairedSpectrumTraceExpressionAt beta).signedTraceContribution = 1 := by
  simp [pairedSpectrumTraceExpressionAt,
    FiniteWittenTraceExpression.signedTraceContribution,
    FiniteWittenTraceExpression.indexContribution,
    FiniteWittenTraceExpression.positivePairContribution]

/-- Witten-index data computed from finite-spectrum zero-mode counting, not
from a constant trace placeholder. -/
noncomputable def pairedSpectrumWittenIndexData :
    WittenIndexData.{0, 0, 0, 0} where
  id := "examples.susy_qm.paired_spectrum_witten_index"
  system := pairedSpectrumSUSYQuantumMechanics
  Beta := ValidationBeta
  TraceExpression := FiniteWittenTraceExpression
  RegulatorParameter := PUnit
  positiveBeta := fun beta => beta.value > 0
  positiveBeta_nonempty := ⟨validationBetaOne, validationBetaOne.positive⟩
  indexValue := fun beta => (pairedSpectrumTraceExpressionAt beta).indexContribution
  traceExpressionAt := pairedSpectrumTraceExpressionAt
  traceValue := FiniteWittenTraceExpression.signedTraceContribution
  traceFormula := by
    intro b hb
    exact FiniteWittenTraceExpression.positivePairs_cancel
      (pairedSpectrumTraceExpressionAt b)
  regulatorParameter := PUnit.unit
  definitionSupport := mkSupportId "examples.susy_qm.paired_spectrum_index_definition"
  traceSupport := mkSupportId "examples.susy_qm.paired_spectrum_trace_evaluation"
  betaIndependenceSupport := mkSupportId "examples.susy_qm.paired_spectrum_beta_independence"
  positiveEnergyPairingSupport := mkSupportId "examples.susy_qm.paired_spectrum_pairing"
  notes := "Finite-spectrum Witten index from one bosonic zero mode, no fermionic zero modes, and one cancelling positive boson/fermion pair."

theorem pairedSpectrumWittenIndex_defined :
    WittenIndexDefined pairedSpectrumWittenIndexData := by
  intro b hb
  rfl

theorem pairedSpectrumWittenIndex_betaIndependent :
    WittenIndexBetaIndependent pairedSpectrumWittenIndexData := by
  intro b₁ b₂ hb₁ hb₂
  calc
    (pairedSpectrumTraceExpressionAt b₁).indexContribution = 1 :=
      pairedSpectrumIndexContribution_eq_one b₁
    _ = (pairedSpectrumTraceExpressionAt b₂).indexContribution :=
      (pairedSpectrumIndexContribution_eq_one b₂).symm

theorem pairedSpectrumWittenIndex_nonzero :
    WittenIndexNonzero pairedSpectrumWittenIndexData := by
  refine ⟨validationBetaOne, validationBetaOne.positive, ?_⟩
  simp [pairedSpectrumWittenIndexData, pairedSpectrumTraceExpressionAt,
    FiniteWittenTraceExpression.indexContribution]

/-- The concrete finite trace value `1` proves nonzero Witten index through
the generic trace-to-index theorem. -/
theorem pairedSpectrumWittenIndex_nonzero_from_traceValue :
    WittenIndexNonzero pairedSpectrumWittenIndexData := by
  apply WittenIndexDefined.nonzero_of_traceValue_ne_zero
    pairedSpectrumWittenIndexData pairedSpectrumWittenIndex_defined
    validationBetaOne validationBetaOne.positive
  change (pairedSpectrumTraceExpressionAt validationBetaOne).signedTraceContribution ≠ 0
  rw [pairedSpectrumTraceValue_eq_one]
  norm_num

theorem pairedSpectrumWittenIndex_nonzero_at_positive
    (beta : ValidationBeta) (h_beta : beta.value > 0) :
    pairedSpectrumWittenIndexData.indexValue beta ≠ 0 :=
  WittenIndexBetaIndependent.nonzero_at_positive
    pairedSpectrumWittenIndexData
    pairedSpectrumWittenIndex_betaIndependent
    pairedSpectrumWittenIndex_nonzero_from_traceValue
    beta h_beta

/-- Block-paired finite spectral data behind the paired-spectrum validation
model.

There is one zero-energy bosonic level and one positive-energy boson/fermion
pair.  The real trace uses the actual finite Boltzmann weight `exp(-βE)`, with
energy `0` on the zero mode and energy `2` on the paired excited level. -/
noncomputable def pairedSpectrumFiniteBlockPairedSpectrum :
    FiniteBlockPairedSpectrum.{0, 0, 0, 0} ValidationBeta where
  PositiveLevel := PositiveBosonicMode
  fintypePositiveLevel := inferInstance
  BosonicZeroMode := PUnit
  FermionicZeroMode := Fin 0
  bosonicZeroModeFintype := inferInstance
  fermionicZeroModeFintype := inferInstance
  betaValue := fun beta => beta.value
  positiveBeta := fun beta => beta.value > 0
  positiveBeta_value_pos := by
    intro beta h
    exact h
  block := fun _ => pairedPositiveEnergyBlock
  block_energy_nonnegative := by
    intro level
    change 0 ≤ (2 : ℝ)
    norm_num
  support := mkSupportId "examples.susy_qm.paired_spectrum.finite_block_paired_spectrum"

/-- Ground-state interpretation of the block-paired finite spectrum.

The bosonic zero-mode sector is not only counted: its unique element is mapped
to the displayed unpaired bosonic zero-energy state of the finite SUSY-QM
model. -/
noncomputable def pairedSpectrumFiniteGroundStateSpectrum :
    FiniteBlockGroundStateSpectrum.{0, 0} ValidationBeta where
  toFiniteBlockPairedSpectrum := pairedSpectrumFiniteBlockPairedSpectrum
  State := TwoModeFockState
  bosonicSector := twoModeFockGrading.bosonicSector
  fermionicSector := twoModeFockGrading.fermionicSector
  zeroEnergyState := fun state => pairedSpectrumSUSYAlgebra.hamiltonian state = 0
  bosonicZeroModeState := fun _ => unpairedBosonicZeroMode
  fermionicZeroModeState := fun mode => Fin.elim0 mode
  bosonicZeroMode_isBosonic := by
    intro mode
    cases mode
    exact unpairedBosonicZeroMode_isBosonic
  fermionicZeroMode_isFermionic := by
    intro mode
    exact Fin.elim0 mode
  bosonicZeroMode_zeroEnergy := by
    intro mode
    cases mode
    exact unpairedBosonicZeroMode_zeroEnergy
  fermionicZeroMode_zeroEnergy := by
    intro mode
    exact Fin.elim0 mode

/-- The finite paired-spectrum interface is obtained from concrete positive
SUSY pairing blocks, not by directly asserting positive-level multiplicity
equality. -/
noncomputable def pairedSpectrumFinitePairedSpectrum :
    FinitePairedSpectrum.{0, 0} ValidationBeta :=
  pairedSpectrumFiniteBlockPairedSpectrum.toFinitePairedSpectrum

theorem pairedSpectrumFinitePairing_derived_from_block
    (level : PositiveBosonicMode) :
    pairedSpectrumFinitePairedSpectrum.bosonicMultiplicity (some level) =
      pairedSpectrumFinitePairedSpectrum.fermionicMultiplicity (some level) :=
  pairedSpectrumFiniteBlockPairedSpectrum.positiveLevel_pairing_from_block level

theorem pairedSpectrumFinitePairedSpectrum_trace_eq_index
    (beta : ValidationBeta) :
    pairedSpectrumFinitePairedSpectrum.gradedTraceReal beta =
      (pairedSpectrumFinitePairedSpectrum.zeroModeIndex : ℝ) :=
  pairedSpectrumFinitePairedSpectrum.gradedTraceReal_eq_zeroModeIndex beta

/-- The concrete finite block-derived trace is integer-valued because the
positive-energy block cancels, leaving the zero-mode index. -/
theorem pairedSpectrumFiniteTrace_integerValued (beta : ValidationBeta) :
    ∃ index : Int,
      pairedSpectrumFinitePairedSpectrum.gradedTraceReal beta = (index : ℝ) :=
  pairedSpectrumFiniteBlockPairedSpectrum.gradedTraceReal_integerValued_from_blocks beta

theorem pairedSpectrumFinitePairedSpectrum_betaIndependent
    (beta₁ beta₂ : ValidationBeta) :
    pairedSpectrumFinitePairedSpectrum.gradedTraceReal beta₁ =
      pairedSpectrumFinitePairedSpectrum.gradedTraceReal beta₂ :=
  pairedSpectrumFinitePairedSpectrum.gradedTraceReal_betaIndependent beta₁ beta₂

/-- Witten-index data derived from the finite paired-spectrum cancellation
library, rather than from a hand-written constant trace formula. -/
noncomputable def pairedSpectrumDerivedWittenIndexData :
    WittenIndexData.{0, 0, 0, 0} :=
  pairedSpectrumFinitePairedSpectrum.toWittenIndexData
    "examples.susy_qm.paired_spectrum_derived_witten_index"
    pairedSpectrumSUSYQuantumMechanics
    ⟨validationBetaOne, validationBetaOne.positive⟩
    PUnit.unit
    (mkSupportId "examples.susy_qm.paired_spectrum.index_definition")
    (mkSupportId "examples.susy_qm.paired_spectrum.derived_trace")
    (mkSupportId "examples.susy_qm.paired_spectrum.beta_independence")
    (mkSupportId "examples.susy_qm.paired_spectrum.positive_pairing")

theorem pairedSpectrumDerivedWittenIndex_defined :
    WittenIndexDefined pairedSpectrumDerivedWittenIndexData := by
  intro beta _h_beta
  rfl

theorem pairedSpectrumDerivedWittenIndex_betaIndependent :
    WittenIndexBetaIndependent pairedSpectrumDerivedWittenIndexData := by
  intro beta₁ beta₂ _h₁ _h₂
  rfl

theorem pairedSpectrumDerivedWittenTrace_real_eq_index
    (beta : ValidationBeta) :
    (pairedSpectrumDerivedWittenIndexData.traceExpressionAt beta).realTrace =
      ((pairedSpectrumDerivedWittenIndexData.traceValue
        (pairedSpectrumDerivedWittenIndexData.traceExpressionAt beta)) : ℝ) :=
  (pairedSpectrumDerivedWittenIndexData.traceExpressionAt beta).realTrace_eq_index

theorem pairedSpectrumDerivedWittenIndex_nonzero :
    WittenIndexNonzero pairedSpectrumDerivedWittenIndexData := by
  refine ⟨validationBetaOne, validationBetaOne.positive, ?_⟩
  change (pairedSpectrumFinitePairedSpectrum.zeroModeIndex) ≠ 0
  change (1 : Int) ≠ 0
  norm_num

/-- The concrete nonzero finite index has an actual zero-mode sector in the
block-derived finite spectrum. -/
theorem pairedSpectrum_nonzeroIndex_zeroMode_present :
    0 < pairedSpectrumFiniteBlockPairedSpectrum.bosonicZeroModes ∨
      0 < pairedSpectrumFiniteBlockPairedSpectrum.fermionicZeroModes := by
  have h_nonzero : pairedSpectrumFinitePairedSpectrum.zeroModeIndex ≠ 0 := by
    change (1 : Int) ≠ 0
    norm_num
  exact
    FiniteBlockPairedSpectrum.zeroModeIndex_nonzero_implies_zeroMode_present
      pairedSpectrumFiniteBlockPairedSpectrum h_nonzero

/-- The concrete nonzero finite index identifies an inhabited typed zero-mode
sector, not just a positive numeric count. -/
theorem pairedSpectrum_nonzeroIndex_zeroMode_nonempty :
    Nonempty pairedSpectrumFiniteBlockPairedSpectrum.BosonicZeroMode ∨
      Nonempty pairedSpectrumFiniteBlockPairedSpectrum.FermionicZeroMode := by
  have h_nonzero : pairedSpectrumFinitePairedSpectrum.zeroModeIndex ≠ 0 := by
    change (1 : Int) ≠ 0
    norm_num
  exact
    FiniteBlockPairedSpectrum.zeroModeIndex_nonzero_implies_zeroMode_nonempty
      pairedSpectrumFiniteBlockPairedSpectrum h_nonzero

/-- The concrete nonzero finite index produces an actual zero-energy state in a
graded sector of the finite SUSY-QM model. -/
theorem pairedSpectrum_nonzeroIndex_zeroEnergyState :
    ∃ state : TwoModeFockState,
      pairedSpectrumSUSYAlgebra.hamiltonian state = 0 ∧
        (twoModeFockGrading.bosonicSector state ∨
          twoModeFockGrading.fermionicSector state) := by
  have h_nonzero :
      (FiniteBlockPairedSpectrum.toFinitePairedSpectrum
        pairedSpectrumFiniteGroundStateSpectrum.toFiniteBlockPairedSpectrum).zeroModeIndex ≠ 0 := by
    change (1 : Int) ≠ 0
    norm_num
  exact
    FiniteBlockGroundStateSpectrum.zeroModeIndex_nonzero_implies_zeroEnergyState
      pairedSpectrumFiniteGroundStateSpectrum h_nonzero

/-- Capabilities that a SUSY-QM validation example may exercise.  This keeps
the scope of concrete examples queryable in Lean instead of burying it in a
free-text note. -/
inductive SUSYQMValidationCapability where
  | z2Grading
  | oddSuperchargeInterface
  | typedWittenIndexInterface
  | nonzeroOddSupercharge
  | computedHamiltonianFromSupercharges
  | computedWittenIndexTrace
  | nonzeroIndexGroundStateBridge
  | infiniteDimensionalOscillator
deriving DecidableEq, Repr

/-- Machine-readable audit of what a SUSY-QM example validates and what it
leaves for the canonical nonzero benchmark. -/
structure SUSYQMExampleAudit where
  exampleId : String
  validatedCapabilities : List SUSYQMValidationCapability
  missingCapabilities : List SUSYQMValidationCapability
  validated_nonempty : validatedCapabilities ≠ []
  missing_nonempty : missingCapabilities ≠ []
  gradingValidated : SUSYQMValidationCapability.z2Grading ∈ validatedCapabilities
  nonzeroSuperchargeClassified :
    SUSYQMValidationCapability.nonzeroOddSupercharge ∈ validatedCapabilities ∨
      SUSYQMValidationCapability.nonzeroOddSupercharge ∈ missingCapabilities
  computedIndexClassified :
    SUSYQMValidationCapability.computedWittenIndexTrace ∈ validatedCapabilities ∨
      SUSYQMValidationCapability.computedWittenIndexTrace ∈ missingCapabilities
  support : SupportId

namespace SUSYQMExampleAudit

/-- View a SUSY-QM scope audit through the generic canonical-instance audit
shape used by non-SUSY examples. -/
def toCanonicalInstanceAudit (audit : SUSYQMExampleAudit) :
    CanonicalInstanceAudit SUSYQMValidationCapability SUSYQMValidationCapability where
  exampleId := audit.exampleId
  maturity := InstanceValidationMaturity.partialValidation
  validatedCapabilities := audit.validatedCapabilities
  missingCanonicalCapabilities := audit.missingCapabilities
  validated_nonempty := audit.validated_nonempty
  noncanonical_has_missing := by
    intro _h
    exact audit.missing_nonempty
  canonical_has_no_missing := by
    intro h
    cases h
  support := audit.support

end SUSYQMExampleAudit

/-- The two-mode example validates the `Z₂` grading and the typed interfaces.
It explicitly does not validate a nonzero supercharge, a Hamiltonian computed
from supercharges, or a real Witten-index trace computation. -/
def twoModeSUSYQMExampleAudit : SUSYQMExampleAudit where
  exampleId := "examples.susy_qm.two_mode_scope_audit"
  validatedCapabilities :=
    [SUSYQMValidationCapability.z2Grading,
      SUSYQMValidationCapability.oddSuperchargeInterface,
      SUSYQMValidationCapability.typedWittenIndexInterface]
  missingCapabilities :=
    [SUSYQMValidationCapability.nonzeroOddSupercharge,
      SUSYQMValidationCapability.computedHamiltonianFromSupercharges,
      SUSYQMValidationCapability.computedWittenIndexTrace]
  validated_nonempty := by simp
  missing_nonempty := by simp
  gradingValidated := by simp
  nonzeroSuperchargeClassified := by right; simp
  computedIndexClassified := by right; simp
  support := mkSupportId "examples.susy_qm.two_mode_scope_audit"

/-- The paired-spectrum example validates the previously missing nonzero
finite-dimensional SUSY-QM capabilities. It still does not claim to be the
canonical infinite-dimensional harmonic oscillator benchmark. -/
def pairedSpectrumSUSYQMExampleAudit : SUSYQMExampleAudit where
  exampleId := "examples.susy_qm.paired_spectrum_scope_audit"
  validatedCapabilities :=
    [SUSYQMValidationCapability.z2Grading,
      SUSYQMValidationCapability.oddSuperchargeInterface,
      SUSYQMValidationCapability.typedWittenIndexInterface,
      SUSYQMValidationCapability.nonzeroOddSupercharge,
      SUSYQMValidationCapability.computedHamiltonianFromSupercharges,
      SUSYQMValidationCapability.computedWittenIndexTrace,
      SUSYQMValidationCapability.nonzeroIndexGroundStateBridge]
  missingCapabilities :=
    [SUSYQMValidationCapability.infiniteDimensionalOscillator]
  validated_nonempty := by simp
  missing_nonempty := by simp
  gradingValidated := by simp
  nonzeroSuperchargeClassified := by left; simp
  computedIndexClassified := by left; simp
  support := mkSupportId "examples.susy_qm.paired_spectrum_scope_audit"

def twoModeSUSYQMCanonicalAudit :
    CanonicalInstanceAudit SUSYQMValidationCapability SUSYQMValidationCapability :=
  twoModeSUSYQMExampleAudit.toCanonicalInstanceAudit

def pairedSpectrumSUSYQMCanonicalAudit :
    CanonicalInstanceAudit SUSYQMValidationCapability SUSYQMValidationCapability :=
  pairedSpectrumSUSYQMExampleAudit.toCanonicalInstanceAudit

theorem twoModeSUSYQM_validates_grading :
    SUSYQMValidationCapability.z2Grading ∈
      twoModeSUSYQMExampleAudit.validatedCapabilities :=
  twoModeSUSYQMExampleAudit.gradingValidated

theorem twoModeSUSYQM_missing_nonzero_supercharge :
    SUSYQMValidationCapability.nonzeroOddSupercharge ∈
      twoModeSUSYQMExampleAudit.missingCapabilities :=
  by simp [twoModeSUSYQMExampleAudit]

theorem twoModeSUSYQM_missing_computed_index :
    SUSYQMValidationCapability.computedWittenIndexTrace ∈
      twoModeSUSYQMExampleAudit.missingCapabilities :=
  by simp [twoModeSUSYQMExampleAudit]

theorem pairedSpectrumSUSYQM_validates_nonzero_supercharge :
    SUSYQMValidationCapability.nonzeroOddSupercharge ∈
      pairedSpectrumSUSYQMExampleAudit.validatedCapabilities :=
  by simp [pairedSpectrumSUSYQMExampleAudit]

theorem pairedSpectrumSUSYQM_validates_computed_index :
    SUSYQMValidationCapability.computedWittenIndexTrace ∈
      pairedSpectrumSUSYQMExampleAudit.validatedCapabilities :=
  by simp [pairedSpectrumSUSYQMExampleAudit]

theorem pairedSpectrumSUSYQM_validates_ground_state_bridge :
    SUSYQMValidationCapability.nonzeroIndexGroundStateBridge ∈
      pairedSpectrumSUSYQMExampleAudit.validatedCapabilities :=
  by simp [pairedSpectrumSUSYQMExampleAudit]

theorem pairedSpectrumSUSYQM_missing_infinite_oscillator :
    SUSYQMValidationCapability.infiniteDimensionalOscillator ∈
      pairedSpectrumSUSYQMExampleAudit.missingCapabilities :=
  by simp [pairedSpectrumSUSYQMExampleAudit]

/-- The audit entry for a nonzero odd supercharge is tied to the concrete
supercharge proof, so the audit cannot remain valid if the supercharge is
weakened to the zero map. -/
theorem pairedSpectrumSUSYQM_nonzero_supercharge_sound :
    SUSYQMValidationCapability.nonzeroOddSupercharge ∈
        pairedSpectrumSUSYQMExampleAudit.validatedCapabilities ∧
      ∃ state : TwoModeFockState, pairedOddSupercharge.action state ≠ 0 := by
  exact ⟨pairedSpectrumSUSYQM_validates_nonzero_supercharge,
    ⟨basisState idx0, pairedOddSupercharge_nonzero⟩⟩

/-- The audit entry for a computed Hamiltonian is tied to the displayed
anticommutator computation. -/
theorem pairedSpectrumSUSYQM_computedHamiltonian_sound :
    SUSYQMValidationCapability.computedHamiltonianFromSupercharges ∈
        pairedSpectrumSUSYQMExampleAudit.validatedCapabilities ∧
      ∀ state : TwoModeFockState,
        pairedSpectrumSUSYAlgebra.anticommutator
            pairedOddSupercharge pairedOddSupercharge state =
          pairedSpectrumSUSYAlgebra.hamiltonian state := by
  exact ⟨by simp [pairedSpectrumSUSYQMExampleAudit],
    pairedSpectrumHamiltonian_computed⟩

/-- The audit entry for a computed Witten-index trace is tied to the actual
finite trace calculation and the resulting nonzero index theorem. -/
theorem pairedSpectrumSUSYQM_computedIndex_sound :
    SUSYQMValidationCapability.computedWittenIndexTrace ∈
        pairedSpectrumSUSYQMExampleAudit.validatedCapabilities ∧
      WittenIndexDefined pairedSpectrumWittenIndexData ∧
      WittenIndexBetaIndependent pairedSpectrumWittenIndexData ∧
      WittenIndexNonzero pairedSpectrumWittenIndexData := by
  exact ⟨pairedSpectrumSUSYQM_validates_computed_index,
    pairedSpectrumWittenIndex_defined,
    pairedSpectrumWittenIndex_betaIndependent,
    pairedSpectrumWittenIndex_nonzero⟩

/-- The audit entry for the nonzero-index ground-state bridge is tied to the
general finite-spectrum theorem and the concrete zero-energy state law. -/
theorem pairedSpectrumSUSYQM_groundStateBridge_sound :
    SUSYQMValidationCapability.nonzeroIndexGroundStateBridge ∈
        pairedSpectrumSUSYQMExampleAudit.validatedCapabilities ∧
      ∃ state : TwoModeFockState,
        pairedSpectrumSUSYAlgebra.hamiltonian state = 0 ∧
          (twoModeFockGrading.bosonicSector state ∨
            twoModeFockGrading.fermionicSector state) := by
  exact ⟨pairedSpectrumSUSYQM_validates_ground_state_bridge,
    pairedSpectrum_nonzeroIndex_zeroEnergyState⟩

end PhysicsLogic.Examples.SUSYQuantumMechanics
