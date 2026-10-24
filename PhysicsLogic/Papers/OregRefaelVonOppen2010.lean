import PhysicsLogic.Framework.BoundaryMajoranaMode
import PhysicsLogic.Paradigm.ExplanationModes
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Oreg-Refael-von Oppen 2010

This module parses the logic of Yuval Oreg, Gil Refael, and Felix von Oppen,
*Helical liquids and Majorana bound states in quantum wires*
(arXiv:1003.1145v1, 2010).

The printed Bogoliubov-de Gennes Hamiltonian, spectrum, central gap,
interface oscillators, chemical-interface matching coefficients, conductance
plateaus, pairing-sign doublet, and Josephson flux periods are retained as
value-level propositions. Their mathematical derivations remain explicit
proposition-valued inputs. Lean checks their consequences while preserving
the paper's distinction between calculated Majorana modes and proposed
material, Josephson, network, and braiding realizations.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.OregRefaelVonOppen2010

open PhysicsLogic.Framework

universe u

inductive BulkPhase where
  | spinGap
  | superconductingGap
deriving DecidableEq, Repr

inductive SpatialControl where
  | zeemanField
  | pairingGap
  | chemicalPotential
  | pairingSign
deriving DecidableEq, Repr

/-- Typed token for the chemical-potential-interface BdG derivation. -/
inductive OregBoundaryMajoranaDerivation where
  | bdgPhaseBoundaryChemicalProfileAndMatchedDecayingZeroMode
deriving DecidableEq, Repr

inductive FluxPeriod where
  | hOverTwoE
  | hOverE
deriving DecidableEq, Repr

/-- Author TeX equation `H0` fixes the three mutually perpendicular axes. -/
inductive WireSpatialAxis where
  | x
  | y
  | z
deriving DecidableEq, Repr

/-- The four actual Pauli-basis terms in the printed BdG Hamiltonian. -/
inductive BdGPauliTerm where
  | particleHoleZ
  | spinZParticleHoleZ
  | spinX
  | particleHoleX
deriving DecidableEq, Repr

structure BdGHamiltonianFormulaReadout where
  electronMassValue : Real
  propagationAxis : WireSpatialAxis
  spinOrbitAxis : WireSpatialAxis
  zeemanAxis : WireSpatialAxis
  chemicalPotentialValueAt : Real -> Real
  spinOrbitVelocityValueAt : Real -> Real
  zeemanFieldValueAt : Real -> Real
  pairingGapValueAt : Real -> Real
  pauliCoefficientValueAt : BdGPauliTerm -> Real -> Real -> Real

namespace BdGHamiltonianFormulaReadout

def SourceAxesAt (readout : BdGHamiltonianFormulaReadout) : Prop :=
  readout.propagationAxis = .y ∧
    readout.spinOrbitAxis = .z ∧ readout.zeemanAxis = .x

/-- `(p^2/(2m)-mu) tau_z + u p sigma_z tau_z + B sigma_x + Delta tau_x`. -/
def EquationHZeroAt (readout : BdGHamiltonianFormulaReadout) : Prop :=
  ∀ position momentum : Real,
    readout.pauliCoefficientValueAt .particleHoleZ position momentum =
        momentum ^ 2 / (2 * readout.electronMassValue) -
          readout.chemicalPotentialValueAt position ∧
      readout.pauliCoefficientValueAt .spinZParticleHoleZ position momentum =
          readout.spinOrbitVelocityValueAt position * momentum ∧
        readout.pauliCoefficientValueAt .spinX position momentum =
            readout.zeemanFieldValueAt position ∧
          readout.pauliCoefficientValueAt .particleHoleX position momentum =
            readout.pairingGapValueAt position

def SourceFormulaAt (readout : BdGHamiltonianFormulaReadout) : Prop :=
  0 < readout.electronMassValue ∧
    readout.SourceAxesAt ∧ readout.EquationHZeroAt

noncomputable def originalBdGHamiltonianReadout :
    BdGHamiltonianFormulaReadout where
  electronMassValue := 2
  propagationAxis := .y
  spinOrbitAxis := .z
  zeemanAxis := .x
  chemicalPotentialValueAt := fun _ => 1
  spinOrbitVelocityValueAt := fun _ => 3
  zeemanFieldValueAt := fun _ => 5
  pairingGapValueAt := fun _ => 4
  pauliCoefficientValueAt := fun term _ momentum =>
    match term with
    | .particleHoleZ => momentum ^ 2 / 4 - 1
    | .spinZParticleHoleZ => 3 * momentum
    | .spinX => 5
    | .particleHoleX => 4

theorem original_bdg_hamiltonian_coefficients_are_nonvacuously_realized :
    originalBdGHamiltonianReadout.SourceFormulaAt := by
  refine ⟨by norm_num [originalBdGHamiltonianReadout],
    by simp [SourceAxesAt, originalBdGHamiltonianReadout], ?_⟩
  intro position momentum
  norm_num [originalBdGHamiltonianReadout]

end BdGHamiltonianFormulaReadout

/-- The source distinguishes the Zeeman and pairing commutator matrices. -/
inductive InterfaceGradientMatrix where
  | spinYParticleHoleZ
  | spinZParticleHoleY
deriving DecidableEq, Repr

structure LinearInterfaceFormulaReadout where
  control : SpatialControl
  gradientMatrix : InterfaceGradientMatrix
  spinOrbitVelocityValue : Real
  constantOppositeGapValue : Real
  interfaceSlopeValue : Real
  tunedGapValueAt : Real -> Real
  gradientCommutatorCoefficientValue : Real
  minusOscillatorEnergySquaredAt : Nat -> Real
  plusOscillatorEnergySquaredAt : Nat -> Real
  gaussianExponentCoefficientValue : Real
  annihilationUpReal : Real
  annihilationUpImaginary : Real
  annihilationDownReal : Real
  annihilationDownImaginary : Real
  creationUpReal : Real
  creationUpImaginary : Real
  creationDownReal : Real
  creationDownImaginary : Real

namespace LinearInterfaceFormulaReadout

def FormulaDomainAt (readout : LinearInterfaceFormulaReadout) : Prop :=
  0 < readout.spinOrbitVelocityValue ∧
    0 < readout.constantOppositeGapValue ∧
      0 < readout.interfaceSlopeValue

def SourceControlAndGradientMatrixAt
    (readout : LinearInterfaceFormulaReadout) : Prop :=
  (readout.control = .zeemanField ∧
      readout.gradientMatrix = .spinYParticleHoleZ) ∨
    (readout.control = .pairingGap ∧
      readout.gradientMatrix = .spinZParticleHoleY)

def LinearGapCrossingAt (readout : LinearInterfaceFormulaReadout) : Prop :=
  ∀ position : Real,
    readout.tunedGapValueAt position =
      readout.constantOppositeGapValue +
        readout.interfaceSlopeValue * position

/-- `u b sigma_y tau_z` versus `u d sigma_z tau_y`. -/
def SourceGradientCommutatorAt
    (readout : LinearInterfaceFormulaReadout) : Prop :=
  readout.gradientCommutatorCoefficientValue =
    readout.spinOrbitVelocityValue * readout.interfaceSlopeValue

/-- `E_n^2 = 2 u b (n+1/2) + u b` or `2 u b (n+1/2) - u b`. -/
def SourceOscillatorEnergiesAt
    (readout : LinearInterfaceFormulaReadout) : Prop :=
  ∀ level : Nat,
    readout.minusOscillatorEnergySquaredAt level =
        2 * readout.spinOrbitVelocityValue * readout.interfaceSlopeValue *
            ((level : Real) + 1 / 2) -
          readout.spinOrbitVelocityValue * readout.interfaceSlopeValue ∧
      readout.plusOscillatorEnergySquaredAt level =
        2 * readout.spinOrbitVelocityValue * readout.interfaceSlopeValue *
            ((level : Real) + 1 / 2) +
          readout.spinOrbitVelocityValue * readout.interfaceSlopeValue

def LocalizedGaussianEnvelopeAt
    (readout : LinearInterfaceFormulaReadout) : Prop :=
  readout.gaussianExponentCoefficientValue =
    readout.interfaceSlopeValue / (2 * readout.spinOrbitVelocityValue)

/-- Equation `sol`: `(psi_up-i psi_down+i psi_down^dag+psi_up^dag)/2`. -/
def SourceMajoranaOperatorCoefficientsAt
    (readout : LinearInterfaceFormulaReadout) : Prop :=
  readout.annihilationUpReal = (1 / 2 : Real) ∧
    readout.annihilationUpImaginary = 0 ∧
      readout.annihilationDownReal = 0 ∧
        readout.annihilationDownImaginary = -(1 / 2 : Real) ∧
          readout.creationUpReal = (1 / 2 : Real) ∧
            readout.creationUpImaginary = 0 ∧
              readout.creationDownReal = 0 ∧
                readout.creationDownImaginary = (1 / 2 : Real)

def SourceFormulaAt (readout : LinearInterfaceFormulaReadout) : Prop :=
  readout.FormulaDomainAt ∧
    readout.SourceControlAndGradientMatrixAt ∧
      readout.LinearGapCrossingAt ∧
        readout.SourceGradientCommutatorAt ∧
          readout.SourceOscillatorEnergiesAt ∧
            readout.LocalizedGaussianEnvelopeAt ∧
              readout.SourceMajoranaOperatorCoefficientsAt

theorem oscillator_has_one_zero_branch_and_one_gapped_branch
    (readout : LinearInterfaceFormulaReadout)
    (formula : readout.SourceFormulaAt) :
    readout.minusOscillatorEnergySquaredAt 0 = 0 ∧
      0 < readout.plusOscillatorEnergySquaredAt 0 := by
  have energies := formula.2.2.2.2.1 0
  have positive := mul_pos formula.1.1 formula.1.2.2
  constructor
  · rw [energies.1]
    ring
  · rw [energies.2]
    nlinarith

noncomputable def originalZeemanInterfaceReadout :
    LinearInterfaceFormulaReadout where
  control := .zeemanField
  gradientMatrix := .spinYParticleHoleZ
  spinOrbitVelocityValue := 2
  constantOppositeGapValue := 4
  interfaceSlopeValue := 3
  tunedGapValueAt := fun position => 4 + 3 * position
  gradientCommutatorCoefficientValue := 6
  minusOscillatorEnergySquaredAt :=
    fun level => 12 * ((level : Real) + 1 / 2) - 6
  plusOscillatorEnergySquaredAt :=
    fun level => 12 * ((level : Real) + 1 / 2) + 6
  gaussianExponentCoefficientValue := 3 / 4
  annihilationUpReal := 1 / 2
  annihilationUpImaginary := 0
  annihilationDownReal := 0
  annihilationDownImaginary := -1 / 2
  creationUpReal := 1 / 2
  creationUpImaginary := 0
  creationDownReal := 0
  creationDownImaginary := 1 / 2

theorem original_zeeman_interface_oscillator_is_nonvacuously_realized :
    originalZeemanInterfaceReadout.SourceFormulaAt := by
  refine ⟨by norm_num [FormulaDomainAt, originalZeemanInterfaceReadout],
    Or.inl ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro position
    rfl
  · norm_num [SourceGradientCommutatorAt, originalZeemanInterfaceReadout]
  · intro level
    norm_num [originalZeemanInterfaceReadout]
  · norm_num [LocalizedGaussianEnvelopeAt, originalZeemanInterfaceReadout]
  · norm_num [SourceMajoranaOperatorCoefficientsAt,
      originalZeemanInterfaceReadout]


/-! The printed spin coefficients now denote an actual linear fermionic operator. -/
noncomputable section

open FermionicModeAlgebra

def operatorCoefficients (readout : LinearInterfaceFormulaReadout) : Coefficients (Fin 2) where
  annihilation := ![
    (readout.annihilationUpReal : Complex) + Complex.I * readout.annihilationUpImaginary,
    (readout.annihilationDownReal : Complex) + Complex.I * readout.annihilationDownImaginary]
  creation := ![
    (readout.creationUpReal : Complex) + Complex.I * readout.creationUpImaginary,
    (readout.creationDownReal : Complex) + Complex.I * readout.creationDownImaginary]

theorem equation_six_fixes_actual_conjugate_operator_coefficients
    (readout : LinearInterfaceFormulaReadout)
    (printed : readout.SourceMajoranaOperatorCoefficientsAt) :
    readout.operatorCoefficients =
      Coefficients.majorana ![(1 / 2 : Complex), -Complex.I / 2] := by
  rcases printed with ⟨au, ai, ad, adi, cu, ci, cd, cdi⟩
  apply congrArg₂ Coefficients.mk <;> funext orbital <;> fin_cases orbital <;>
    simp [au, ai, ad, adi, cu, ci, cd, cdi, div_eq_mul_inv]

theorem printed_spin_coefficients_derive_actual_self_conjugacy
    {Basis : Type*} [Fintype Basis] [DecidableEq Basis]
    (readout : LinearInterfaceFormulaReadout)
    (printed : readout.SourceMajoranaOperatorCoefficientsAt)
    (family : Family (Fin 2) Basis) :
    SelfConjugateAt (family.linearOperator readout.operatorCoefficients) := by
  rw [readout.equation_six_fixes_actual_conjugate_operator_coefficients printed]
  exact family.actual_conjugate_coefficients_give_self_conjugate_operator _
    (Coefficients.majorana_coefficients_are_self_conjugate _)

theorem printed_spin_coefficients_realize_a_nonvacuous_majorana
    {Basis : Type*} [Fintype Basis] [DecidableEq Basis] [Nonempty Basis]
    (readout : LinearInterfaceFormulaReadout)
    (printed : readout.SourceMajoranaOperatorCoefficientsAt)
    (family : Family (Fin 2) Basis) (canonical : family.CARAt) :
    family.NonvacuousLinearMajoranaAt readout.operatorCoefficients := by
  rw [readout.equation_six_fixes_actual_conjugate_operator_coefficients printed]
  exact family.conjugate_nonzero_weights_realize_an_actual_majorana canonical _
    (Coefficients.majorana_coefficients_are_self_conjugate _)
    ⟨0, by norm_num [Coefficients.majorana]⟩

/-- Canonically normalized wavepacket orbitals are extra data, not unsmeared fields at a point. -/
theorem equation_six_retains_its_wavepacket_normalization
    {Basis : Type*} [Fintype Basis] [DecidableEq Basis]
    (readout : LinearInterfaceFormulaReadout)
    (printed : readout.SourceMajoranaOperatorCoefficientsAt)
    (family : Family (Fin 2) Basis) (canonical : family.CARAt) :
    family.linearOperator readout.operatorCoefficients *
        family.linearOperator readout.operatorCoefficients =
      (1 / 2 : Complex) • (1 : Operator Basis) := by
  rw [readout.equation_six_fixes_actual_conjugate_operator_coefficients printed]
  have square := family.actual_majorana_square_has_its_own_normalization canonical
    ![(1 / 2 : Complex), -Complex.I / 2]
  norm_num [Fin.sum_univ_two, Complex.normSq_apply] at square
  exact square

/-- V1, p. 3, just after equation (6), with the eta definitions substituted literally. -/
def printedSecondCrossingOperator {Basis : Type*}
    (family : Family (Fin 2) Basis) : Operator Basis :=
  (-Complex.I) • family.linearOperator
    (Coefficients.majorana ![(1 / 2 : Complex), Complex.I / 2])

theorem printed_second_crossing_needs_an_explicit_self_conjugate_phase
    {Basis : Type*} [Fintype Basis] [DecidableEq Basis] [Nonempty Basis]
    (family : Family (Fin 2) Basis) (canonical : family.CARAt) :
    let literal := printedSecondCrossingOperator family
    star literal = -literal ∧ ¬SelfConjugateAt literal ∧
      Complex.I • literal =
        family.linearOperator (Coefficients.majorana ![(1 / 2 : Complex), Complex.I / 2]) := by
  have actual := family.conjugate_nonzero_weights_realize_an_actual_majorana canonical
    (Coefficients.majorana ![(1 / 2 : Complex), Complex.I / 2])
    (Coefficients.majorana_coefficients_are_self_conjugate _)
    ⟨0, by norm_num [Coefficients.majorana]⟩
  exact imaginary_rephasing_is_not_literal_self_conjugacy _
    actual.2.2.2.2 actual.2.2.2.1

end


end LinearInterfaceFormulaReadout

inductive ChemicalInterfaceSide where
  | left
  | right
deriving DecidableEq, Repr

structure ChemicalInterfaceMatchingReadout where
  zeemanGapValue : Real
  pairingGapValue : Real
  spinOrbitVelocityValue : Real
  chemicalPotentialValueAt : ChemicalInterfaceSide -> Real
  positiveDecayRateValueAt : ChemicalInterfaceSide -> Real
  negativeDecayRateValueAt : ChemicalInterfaceSide -> Real
  phaseCosineValueAt : ChemicalInterfaceSide -> Real
  phaseSineValueAt : ChemicalInterfaceSide -> Real
  leftMatchingCoefficientImaginary : Real
  rightPositiveMatchingCoefficientReal : Real
  rightPositiveMatchingCoefficientImaginary : Real
  rightNegativeMatchingCoefficientReal : Real
  rightNegativeMatchingCoefficientImaginary : Real

namespace ChemicalInterfaceMatchingReadout

def FormulaDomainAt (readout : ChemicalInterfaceMatchingReadout) : Prop :=
  0 < readout.pairingGapValue ∧
    readout.pairingGapValue < readout.zeemanGapValue ∧
      0 < readout.spinOrbitVelocityValue

def OppositeBulkPhasesAt
    (readout : ChemicalInterfaceMatchingReadout) : Prop :=
  readout.chemicalPotentialValueAt .left ^ 2 <
      readout.zeemanGapValue ^ 2 - readout.pairingGapValue ^ 2 ∧
    readout.zeemanGapValue ^ 2 - readout.pairingGapValue ^ 2 <
        readout.chemicalPotentialValueAt .right ^ 2 ∧
      readout.chemicalPotentialValueAt .right ^ 2 <
        readout.zeemanGapValue ^ 2

/-- `u k_+ = Delta + sqrt(B^2-mu^2)`, `u k_- = Delta-sqrt(...)`. -/
def PrintedDecayRatesAt
    (readout : ChemicalInterfaceMatchingReadout) : Prop :=
  ∀ side : ChemicalInterfaceSide,
    readout.spinOrbitVelocityValue *
        readout.positiveDecayRateValueAt side =
          readout.pairingGapValue +
            Real.sqrt
              (readout.zeemanGapValue ^ 2 -
                readout.chemicalPotentialValueAt side ^ 2) ∧
      readout.spinOrbitVelocityValue *
          readout.negativeDecayRateValueAt side =
            readout.pairingGapValue -
              Real.sqrt
                (readout.zeemanGapValue ^ 2 -
                  readout.chemicalPotentialValueAt side ^ 2)

def DecayingBranchSignsAt
    (readout : ChemicalInterfaceMatchingReadout) : Prop :=
  readout.negativeDecayRateValueAt .left < 0 ∧
    0 < readout.negativeDecayRateValueAt .right

/-- `B exp(i theta) = mu + i sqrt(B^2-mu^2)`. -/
def PrintedPhaseComponentsAt
    (readout : ChemicalInterfaceMatchingReadout) : Prop :=
  ∀ side : ChemicalInterfaceSide,
    readout.zeemanGapValue * readout.phaseCosineValueAt side =
        readout.chemicalPotentialValueAt side ∧
      readout.zeemanGapValue * readout.phaseSineValueAt side =
          Real.sqrt
            (readout.zeemanGapValue ^ 2 -
              readout.chemicalPotentialValueAt side ^ 2) ∧
        readout.phaseCosineValueAt side ^ 2 +
          readout.phaseSineValueAt side ^ 2 = 1

/-- Real and imaginary parts of the piecewise coefficients in equation `mu`. -/
def EquationMuMatchingCoefficientsAt
    (readout : ChemicalInterfaceMatchingReadout) : Prop :=
  readout.leftMatchingCoefficientImaginary =
      2 * readout.phaseSineValueAt .right ∧
    readout.rightPositiveMatchingCoefficientReal =
        readout.phaseCosineValueAt .left -
          readout.phaseCosineValueAt .right ∧
      readout.rightPositiveMatchingCoefficientImaginary =
          -readout.phaseSineValueAt .left +
            readout.phaseSineValueAt .right ∧
        readout.rightNegativeMatchingCoefficientReal =
            readout.phaseCosineValueAt .right -
              readout.phaseCosineValueAt .left ∧
          readout.rightNegativeMatchingCoefficientImaginary =
            readout.phaseSineValueAt .right +
              readout.phaseSineValueAt .left

def SourceFormulaAt (readout : ChemicalInterfaceMatchingReadout) : Prop :=
  readout.FormulaDomainAt ∧
    readout.OppositeBulkPhasesAt ∧
      readout.PrintedDecayRatesAt ∧
        readout.DecayingBranchSignsAt ∧
          readout.PrintedPhaseComponentsAt ∧
            readout.EquationMuMatchingCoefficientsAt

noncomputable def originalChemicalInterfaceReadout :
    ChemicalInterfaceMatchingReadout where
  zeemanGapValue := 5
  pairingGapValue := 4
  spinOrbitVelocityValue := 1
  chemicalPotentialValueAt := fun side =>
    match side with | .left => 0 | .right => 4
  positiveDecayRateValueAt := fun side =>
    match side with | .left => 9 | .right => 7
  negativeDecayRateValueAt := fun side =>
    match side with | .left => -1 | .right => 1
  phaseCosineValueAt := fun side =>
    match side with | .left => 0 | .right => 4 / 5
  phaseSineValueAt := fun side =>
    match side with | .left => 1 | .right => 3 / 5
  leftMatchingCoefficientImaginary := 6 / 5
  rightPositiveMatchingCoefficientReal := -4 / 5
  rightPositiveMatchingCoefficientImaginary := -2 / 5
  rightNegativeMatchingCoefficientReal := 4 / 5
  rightNegativeMatchingCoefficientImaginary := 8 / 5

theorem original_chemical_matching_formula_is_nonvacuously_realized :
    originalChemicalInterfaceReadout.SourceFormulaAt := by
  have leftRoot : Real.sqrt ((5 : Real) ^ 2 - (0 : Real) ^ 2) = 5 := by
    norm_num
  have rightRoot : Real.sqrt ((5 : Real) ^ 2 - (4 : Real) ^ 2) = 3 := by
    norm_num
  refine ⟨by norm_num [FormulaDomainAt, originalChemicalInterfaceReadout],
    by
      change (0 : Real) ^ 2 < 5 ^ 2 - 4 ^ 2 ∧
        5 ^ 2 - 4 ^ 2 < (4 : Real) ^ 2 ∧
          (4 : Real) ^ 2 < 5 ^ 2
      norm_num,
    ?_, by norm_num [DecayingBranchSignsAt, originalChemicalInterfaceReadout],
    ?_, ?_⟩
  · intro side
    cases side with
    | left =>
        change (1 : Real) * 9 = 4 + Real.sqrt (5 ^ 2 - (0 : Real) ^ 2) ∧
          (1 : Real) * (-1) = 4 - Real.sqrt (5 ^ 2 - (0 : Real) ^ 2)
        rw [leftRoot]
        norm_num
    | right =>
        change (1 : Real) * 7 = 4 + Real.sqrt (5 ^ 2 - (4 : Real) ^ 2) ∧
          (1 : Real) * 1 = 4 - Real.sqrt (5 ^ 2 - (4 : Real) ^ 2)
        rw [rightRoot]
        norm_num
  · intro side
    cases side with
    | left =>
        change (5 : Real) * 0 = 0 ∧
          (5 : Real) * 1 = Real.sqrt (5 ^ 2 - (0 : Real) ^ 2) ∧
            (0 : Real) ^ 2 + 1 ^ 2 = 1
        rw [leftRoot]
        norm_num
    | right =>
        change (5 : Real) * (4 / 5) = 4 ∧
          (5 : Real) * (3 / 5) = Real.sqrt (5 ^ 2 - (4 : Real) ^ 2) ∧
            (4 / 5 : Real) ^ 2 + (3 / 5 : Real) ^ 2 = 1
        rw [rightRoot]
        norm_num
  · norm_num [EquationMuMatchingCoefficientsAt,
      originalChemicalInterfaceReadout]

end ChemicalInterfaceMatchingReadout

structure TransportAndPairingSignatureReadout where
  elementaryChargeValue : Real
  planckConstantValue : Real
  conductanceOutsideZeemanGapValue : Real
  conductanceInsideZeemanGapValue : Real
  conventionalJosephsonFluxPeriodValue : Real
  fractionalJosephsonFluxPeriodValue : Real
  zeemanGapValue : Real
  pairingMagnitudeValue : Real
  pairingSignModeCount : Nat
  effectiveSpinOrbitVelocityValue : Real
  pairingSlopeValue : Real
  excitedStateGapSquaredValue : Real
  weakCouplingStrengthValue : Real
  lowerSplitModeEnergyValue : Real
  upperSplitModeEnergyValue : Real

namespace TransportAndPairingSignatureReadout

def FormulaDomainAt
    (readout : TransportAndPairingSignatureReadout) : Prop :=
  0 < readout.elementaryChargeValue ∧ 0 < readout.planckConstantValue

def CleanConductancePlateausAt
    (readout : TransportAndPairingSignatureReadout) : Prop :=
  readout.conductanceOutsideZeemanGapValue =
      4 * readout.elementaryChargeValue ^ 2 /
        readout.planckConstantValue ∧
    readout.conductanceInsideZeemanGapValue =
      2 * readout.elementaryChargeValue ^ 2 /
        readout.planckConstantValue

def PairingSignDoubletAt
    (readout : TransportAndPairingSignatureReadout) : Prop :=
  0 < readout.pairingMagnitudeValue ∧
    readout.pairingMagnitudeValue < readout.zeemanGapValue ∧
      readout.pairingSignModeCount = 2 ∧
        0 < readout.effectiveSpinOrbitVelocityValue ∧
          0 < readout.pairingSlopeValue ∧
            readout.excitedStateGapSquaredValue =
                2 * readout.effectiveSpinOrbitVelocityValue *
                  readout.pairingSlopeValue ∧
              0 < readout.weakCouplingStrengthValue ∧
                readout.lowerSplitModeEnergyValue =
                    -readout.weakCouplingStrengthValue ∧
                  readout.upperSplitModeEnergyValue =
                    readout.weakCouplingStrengthValue

def FractionalJosephsonFluxPeriodsAt
    (readout : TransportAndPairingSignatureReadout) : Prop :=
  readout.conventionalJosephsonFluxPeriodValue =
      readout.planckConstantValue / (2 * readout.elementaryChargeValue) ∧
    readout.fractionalJosephsonFluxPeriodValue =
      readout.planckConstantValue / readout.elementaryChargeValue

def SourceFormulaAt
    (readout : TransportAndPairingSignatureReadout) : Prop :=
  readout.FormulaDomainAt ∧
    readout.CleanConductancePlateausAt ∧
      readout.PairingSignDoubletAt ∧
        readout.FractionalJosephsonFluxPeriodsAt

theorem source_fractional_flux_period_is_twice_conventional_period
    (readout : TransportAndPairingSignatureReadout)
    (domain : readout.FormulaDomainAt)
    (periods : readout.FractionalJosephsonFluxPeriodsAt) :
    readout.fractionalJosephsonFluxPeriodValue =
      2 * readout.conventionalJosephsonFluxPeriodValue := by
  rw [periods.1, periods.2]
  field_simp [ne_of_gt domain.1]

theorem helical_conductance_is_half_the_outside_gap_conductance
    (readout : TransportAndPairingSignatureReadout)
    (conductance : readout.CleanConductancePlateausAt) :
    readout.conductanceOutsideZeemanGapValue =
      2 * readout.conductanceInsideZeemanGapValue := by
  rw [conductance.1, conductance.2]
  ring

noncomputable def originalTransportAndPairingSignatureReadout :
    TransportAndPairingSignatureReadout where
  elementaryChargeValue := 1
  planckConstantValue := 2
  conductanceOutsideZeemanGapValue := 2
  conductanceInsideZeemanGapValue := 1
  conventionalJosephsonFluxPeriodValue := 1
  fractionalJosephsonFluxPeriodValue := 2
  zeemanGapValue := 5
  pairingMagnitudeValue := 4
  pairingSignModeCount := 2
  effectiveSpinOrbitVelocityValue := 2
  pairingSlopeValue := 3
  excitedStateGapSquaredValue := 12
  weakCouplingStrengthValue := 1 / 10
  lowerSplitModeEnergyValue := -1 / 10
  upperSplitModeEnergyValue := 1 / 10

theorem original_transport_and_pairing_signatures_are_nonvacuously_realized :
    originalTransportAndPairingSignatureReadout.SourceFormulaAt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [FormulaDomainAt, originalTransportAndPairingSignatureReadout]
  · change (2 : Real) = 4 * 1 ^ 2 / 2 ∧
      (1 : Real) = 2 * 1 ^ 2 / 2
    norm_num
  · norm_num [PairingSignDoubletAt,
      originalTransportAndPairingSignatureReadout]
  · change (1 : Real) = 2 / (2 * 1) ∧ (2 : Real) = 2 / 1
    norm_num

end TransportAndPairingSignatureReadout

structure OregTypes where
  Theory : Type u
  System : Type u
  Hamiltonian : Type u
  Spectrum : Type u
  Momentum : Type u
  ParameterProfile : Type u
  Interface : Type u
  Mode : Type u
  Regime : Type u
  Material : Type u
  Probe : Type u
  Network : Type u

/--
Paper-local physical vocabulary.  The structure stores physical data and
proposition-valued relations, never proofs of calculations or conclusions.
-/
structure HelicalWireFramework (T : OregTypes) where
  selectedTheory : T.Theory
  quantumWire : T.System
  homogeneousHamiltonian : T.Hamiltonian
  spinGapHamiltonian : T.Hamiltonian
  superconductingGapHamiltonian : T.Hamiltonian
  zeemanInterfaceHamiltonian : T.Hamiltonian
  pairingInterfaceHamiltonian : T.Hamiltonian
  chemicalInterfaceHamiltonian : T.Hamiltonian
  homogeneousSpectrum : T.Spectrum
  zeroMomentum : T.Momentum
  positiveFermiMomentum : T.Momentum
  negativeFermiMomentum : T.Momentum
  zeemanProfile : T.ParameterProfile
  pairingProfile : T.ParameterProfile
  chemicalPotentialProfile : T.ParameterProfile
  pairingSignProfile : T.ParameterProfile
  zeemanInterface : T.Interface
  pairingInterface : T.Interface
  chemicalPotentialInterface : T.Interface
  pairingSignInterface : T.Interface
  zeemanMode : T.Mode
  pairingMode : T.Mode
  chemicalPotentialMode : T.Mode
  firstPairingSignMode : T.Mode
  secondPairingSignMode : T.Mode
  selectedRegime : T.Regime
  inAsCandidate : T.Material
  nanotubeCandidate : T.Material
  tunnelingProbe : T.Probe
  wireNetwork : T.Network

  electronMassValue : Real
  chemicalPotentialValueAt : T.Hamiltonian → Real
  zeemanGapValueAt : T.Hamiltonian → Real
  pairingGapValueAt : T.Hamiltonian → Real
  spinOrbitVelocityValueAt : T.Hamiltonian → Real
  momentumValueAt : T.Momentum → Real
  upperBdGEnergySquaredValueAt : T.Hamiltonian → T.Momentum → Real
  lowerBdGEnergySquaredValueAt : T.Hamiltonian → T.Momentum → Real
  centralGapValueAt : T.Hamiltonian → T.Momentum → Real
  bdgHamiltonianFormulaReadout : BdGHamiltonianFormulaReadout
  zeemanInterfaceFormulaReadout : LinearInterfaceFormulaReadout
  pairingInterfaceFormulaReadout : LinearInterfaceFormulaReadout
  chemicalInterfaceMatchingReadout : ChemicalInterfaceMatchingReadout
  transportAndPairingSignatureReadout : TransportAndPairingSignatureReadout
  bdgHamiltonianReadoutRepresentsAt :
    BdGHamiltonianFormulaReadout -> T.Hamiltonian ->
      T.System -> T.Regime -> Prop
  linearInterfaceReadoutRepresentsAt :
    LinearInterfaceFormulaReadout -> SpatialControl ->
      T.Hamiltonian -> T.Interface -> T.Mode -> T.Regime -> Prop
  chemicalMatchingReadoutRepresentsAt :
    ChemicalInterfaceMatchingReadout -> T.Hamiltonian ->
      T.Interface -> T.Mode -> T.Regime -> Prop
  transportSignatureReadoutRepresentsAt :
    TransportAndPairingSignatureReadout -> T.System ->
      T.Interface -> T.Regime -> Prop

  descriptionValidInRegime :
    T.Hamiltonian → T.Regime → Prop
  singleChannelQuantumWire :
    T.System → Prop
  strongSpinOrbitCoupling :
    T.System → Prop
  proximityCoupledToConventionalSWaveSuperconductor :
    T.System → Prop
  perpendicularZeemanGapPresent :
    T.System → Prop
  hamiltonianGovernsSystem :
    T.Hamiltonian → T.System → T.Regime → Prop
  bogoliubovDeGennesHamiltonianSpecified :
    T.Hamiltonian → Prop
  particleHoleSymmetric :
    T.Hamiltonian → Prop

  parametersSpatiallyUniform :
    T.Hamiltonian → Prop
  exactBulkSpectrumCalculated :
    T.Hamiltonian → T.Spectrum → Prop
  spectrumOf :
    T.Spectrum → T.Hamiltonian → Prop
  centralGapFormulaCalculated :
    T.Spectrum → T.Momentum → Prop
  finiteMomentumGapPersists :
    T.Spectrum → T.Momentum → T.Momentum → Prop
  phaseSelectedByCriterion :
    T.Hamiltonian → BulkPhase → T.Regime → Prop
  bulkSpectrumGapped :
    T.Hamiltonian → T.Regime → Prop
  phaseTransitionCriterionCalculated :
    T.Hamiltonian → Prop
  centralGapClosesAtTransition :
    T.Hamiltonian → T.Momentum → Prop
  finiteMomentumGapRemainsOpenAtTransition :
    T.Hamiltonian → Prop

  chemicalPotentialInsideZeemanGap :
    T.System → Prop
  oppositeVelocitiesHaveOppositeSpinPrecession :
    T.System → Prop
  effectiveHelicalLiquid :
    T.System → T.Regime → Prop
  smoothBackscatteringSuppressed :
    T.System → Prop
  localBackscatteringStrictlyForbidden :
    T.System → Prop
  cleanTwoTerminalConductanceCalculated :
    T.System → Prop

  profileVariesControl :
    T.ParameterProfile → SpatialControl → Prop
  profileCrossesBulkPhaseBoundary :
    T.ParameterProfile → T.Interface → Prop
  interfaceSeparatesPhases :
    T.Interface → BulkPhase → BulkPhase → T.Regime → Prop
  interfaceHamiltonianLinearized :
    T.Hamiltonian → T.Interface → Prop
  squaredHamiltonianReduced :
    T.Hamiltonian → T.Interface → Prop
  exactBoundaryWavefunctionCalculated :
    T.Hamiltonian → T.Interface → T.Mode → Prop
  boundaryWavefunctionsMatched :
    T.Hamiltonian → T.Interface → T.Mode → Prop
  modeSolvesBoundaryEquation :
    T.Mode → T.Interface → T.Hamiltonian → T.Regime → Prop
  modeLocalizedAt :
    T.Mode → T.Interface → T.Regime → Prop
  modeAtZeroEnergyFor :
    T.Mode → T.Hamiltonian → T.Regime → Prop
  modeSelfConjugate :
    T.Mode → Prop
  modeSeparatedFromExcitationsByGap :
    T.Mode → T.Regime → Prop
  numberOfMajoranaModesAt :
    T.Interface → Nat → Prop
  weakModeCouplingSplitsDegeneracy :
    T.Mode → T.Mode → Prop

  candidateMaterial :
    T.Material → Prop
  candidateHasStrongSpinOrbitCoupling :
    T.Material → Prop
  gateCanTuneChemicalPotentialProfile :
    T.Material → T.ParameterProfile → Prop
  probeTargetsLocalZeroBiasSignature :
    T.Probe → T.Interface → Prop
  materialRealizationEstablished :
    T.Material → Prop
  pairingSignJunctionHasFluxPeriod :
    T.Interface → FluxPeriod → Prop
  lowFrequencyShotNoiseRevealsPeriod :
    T.Probe → T.Interface → Prop
  networkAllowsSeparatePhaseManipulation :
    T.Network → Prop
  vortexCrossingExpectedToActNontrivially :
    T.Network → Prop
  detailedBraidingAnalysisCompleted :
    T.Network → Prop
  faultTolerantQuantumProcessingEstablished :
    T.Network → Prop

namespace HelicalWireFramework

variable {T : OregTypes}

def UniformWireSetup
    (framework : HelicalWireFramework T) : Prop :=
  framework.singleChannelQuantumWire framework.quantumWire ∧
    framework.strongSpinOrbitCoupling framework.quantumWire ∧
      framework.proximityCoupledToConventionalSWaveSuperconductor
          framework.quantumWire ∧
        framework.perpendicularZeemanGapPresent framework.quantumWire ∧
          framework.hamiltonianGovernsSystem
              framework.homogeneousHamiltonian framework.quantumWire
                framework.selectedRegime ∧
            framework.bogoliubovDeGennesHamiltonianSpecified
                framework.homogeneousHamiltonian ∧
              framework.particleHoleSymmetric framework.homogeneousHamiltonian ∧
                framework.parametersSpatiallyUniform
                  framework.homogeneousHamiltonian

/-- Author TeX equation `Eigen`: xi_p = p^2/(2m) - mu. -/
noncomputable def bandEnergyValueAt
    (framework : HelicalWireFramework T)
    (hamiltonian : T.Hamiltonian)
    (momentum : T.Momentum) : Real :=
  framework.momentumValueAt momentum ^ 2 /
      (2 * framework.electronMassValue) -
    framework.chemicalPotentialValueAt hamiltonian

/-- The common, non-square-root part of the printed E_±^2 spectrum. -/
noncomputable def bdgSpectrumBaseValueAt
    (framework : HelicalWireFramework T)
    (hamiltonian : T.Hamiltonian)
    (momentum : T.Momentum) : Real :=
  framework.zeemanGapValueAt hamiltonian ^ 2 +
      framework.pairingGapValueAt hamiltonian ^ 2 +
    framework.bandEnergyValueAt hamiltonian momentum ^ 2 +
      (framework.spinOrbitVelocityValueAt hamiltonian *
        framework.momentumValueAt momentum) ^ 2

/-- The radicand in author TeX equation `Eigen`. -/
noncomputable def bdgSpectrumRadicandValueAt
    (framework : HelicalWireFramework T)
    (hamiltonian : T.Hamiltonian)
    (momentum : T.Momentum) : Real :=
  framework.zeemanGapValueAt hamiltonian ^ 2 *
      framework.pairingGapValueAt hamiltonian ^ 2 +
    framework.zeemanGapValueAt hamiltonian ^ 2 *
      framework.bandEnergyValueAt hamiltonian momentum ^ 2 +
    (framework.spinOrbitVelocityValueAt hamiltonian *
      framework.momentumValueAt momentum) ^ 2 *
        framework.bandEnergyValueAt hamiltonian momentum ^ 2

/-- Attach all four actual equation-`H0` coefficients to the selected wire. -/
def SelectedBdGHamiltonianFormulaAt
    (framework : HelicalWireFramework T) : Prop :=
  framework.bdgHamiltonianReadoutRepresentsAt
      framework.bdgHamiltonianFormulaReadout framework.homogeneousHamiltonian
        framework.quantumWire framework.selectedRegime ∧
    framework.bdgHamiltonianFormulaReadout.electronMassValue =
        framework.electronMassValue ∧
      framework.bdgHamiltonianFormulaReadout.SourceFormulaAt

def SelectedLinearInterfaceFormulaAt
    (framework : HelicalWireFramework T)
    (control : SpatialControl)
    (hamiltonian : T.Hamiltonian)
    (interface : T.Interface)
    (mode : T.Mode) : Prop :=
  let readout :=
    match control with
    | .zeemanField => framework.zeemanInterfaceFormulaReadout
    | .pairingGap => framework.pairingInterfaceFormulaReadout
    | _ => framework.zeemanInterfaceFormulaReadout
  framework.linearInterfaceReadoutRepresentsAt readout control
      hamiltonian interface mode framework.selectedRegime ∧
    readout.control = control ∧ readout.SourceFormulaAt

def SelectedChemicalInterfaceMatchingFormulaAt
    (framework : HelicalWireFramework T) : Prop :=
  framework.chemicalMatchingReadoutRepresentsAt
      framework.chemicalInterfaceMatchingReadout
        framework.chemicalInterfaceHamiltonian
          framework.chemicalPotentialInterface
            framework.chemicalPotentialMode framework.selectedRegime ∧
    framework.chemicalInterfaceMatchingReadout.SourceFormulaAt

def SelectedCleanConductanceFormulaAt
    (framework : HelicalWireFramework T) : Prop :=
  framework.transportSignatureReadoutRepresentsAt
      framework.transportAndPairingSignatureReadout
        framework.quantumWire framework.pairingSignInterface
          framework.selectedRegime ∧
    framework.transportAndPairingSignatureReadout.FormulaDomainAt ∧
      framework.transportAndPairingSignatureReadout.CleanConductancePlateausAt

def SelectedPairingSignDoubletFormulaAt
    (framework : HelicalWireFramework T) : Prop :=
  framework.transportSignatureReadoutRepresentsAt
      framework.transportAndPairingSignatureReadout
        framework.quantumWire framework.pairingSignInterface
          framework.selectedRegime ∧
    framework.transportAndPairingSignatureReadout.PairingSignDoubletAt

def SelectedFractionalJosephsonFormulaAt
    (framework : HelicalWireFramework T) : Prop :=
  framework.transportSignatureReadoutRepresentsAt
      framework.transportAndPairingSignatureReadout
        framework.quantumWire framework.pairingSignInterface
          framework.selectedRegime ∧
    framework.transportAndPairingSignatureReadout.FormulaDomainAt ∧
      (framework.transportAndPairingSignatureReadout
        |>.FractionalJosephsonFluxPeriodsAt)

/--
Original uniform-wire formula spine from author TeX equations `Eigen` and
`E0`. The BdG matrix specification, diagonalization, square-root evaluation, and phase
classification remain imported physics, but the printed spectrum, central
gap, critical surface, and two strict phase inequalities are value-level
propositions rather than named calculation labels.
-/
def OriginalUniformSpectrumFormulaPackageAt
    (framework : HelicalWireFramework T) : Prop :=
  0 < framework.electronMassValue ∧
    framework.momentumValueAt framework.zeroMomentum = 0 ∧
      (∀ momentum,
        0 ≤ framework.bdgSpectrumRadicandValueAt
            framework.homogeneousHamiltonian momentum ∧
          framework.upperBdGEnergySquaredValueAt
              framework.homogeneousHamiltonian momentum =
            framework.bdgSpectrumBaseValueAt
                framework.homogeneousHamiltonian momentum +
              2 * Real.sqrt
                (framework.bdgSpectrumRadicandValueAt
                  framework.homogeneousHamiltonian momentum) ∧
            framework.lowerBdGEnergySquaredValueAt
                framework.homogeneousHamiltonian momentum =
              framework.bdgSpectrumBaseValueAt
                  framework.homogeneousHamiltonian momentum -
                2 * Real.sqrt
                  (framework.bdgSpectrumRadicandValueAt
                    framework.homogeneousHamiltonian momentum)) ∧
        framework.centralGapValueAt framework.homogeneousHamiltonian
            framework.zeroMomentum =
          abs (framework.zeemanGapValueAt framework.homogeneousHamiltonian -
            Real.sqrt
              (framework.pairingGapValueAt
                  framework.homogeneousHamiltonian ^ 2 +
                framework.chemicalPotentialValueAt
                  framework.homogeneousHamiltonian ^ 2)) ∧
          (framework.zeemanGapValueAt framework.homogeneousHamiltonian ^ 2 =
              framework.pairingGapValueAt framework.homogeneousHamiltonian ^ 2 +
                framework.chemicalPotentialValueAt
                  framework.homogeneousHamiltonian ^ 2 →
            framework.centralGapValueAt framework.homogeneousHamiltonian
              framework.zeroMomentum = 0) ∧
            framework.zeemanGapValueAt framework.spinGapHamiltonian ^ 2 >
              framework.pairingGapValueAt framework.spinGapHamiltonian ^ 2 +
                framework.chemicalPotentialValueAt
                  framework.spinGapHamiltonian ^ 2 ∧
              framework.zeemanGapValueAt
                  framework.superconductingGapHamiltonian ^ 2 <
                framework.pairingGapValueAt
                    framework.superconductingGapHamiltonian ^ 2 +
                  framework.chemicalPotentialValueAt
                    framework.superconductingGapHamiltonian ^ 2 ∧
                framework.SelectedBdGHamiltonianFormulaAt

def UniformSpectrumCalculation
    (framework : HelicalWireFramework T) : Prop :=
  framework.UniformWireSetup →
    framework.exactBulkSpectrumCalculated
        framework.homogeneousHamiltonian framework.homogeneousSpectrum ∧
      framework.spectrumOf
          framework.homogeneousSpectrum framework.homogeneousHamiltonian ∧
        framework.centralGapFormulaCalculated
            framework.homogeneousSpectrum framework.zeroMomentum ∧
          framework.finiteMomentumGapPersists
              framework.homogeneousSpectrum framework.positiveFermiMomentum
                framework.negativeFermiMomentum ∧
            framework.phaseTransitionCriterionCalculated
                framework.homogeneousHamiltonian ∧
              framework.centralGapClosesAtTransition
                  framework.homogeneousHamiltonian framework.zeroMomentum ∧
                framework.finiteMomentumGapRemainsOpenAtTransition
                  framework.homogeneousHamiltonian ∧
                  framework.phaseSelectedByCriterion
                      framework.spinGapHamiltonian .spinGap
                        framework.selectedRegime ∧
                    framework.phaseSelectedByCriterion
                        framework.superconductingGapHamiltonian
                          .superconductingGap framework.selectedRegime ∧
                      framework.bulkSpectrumGapped
                          framework.spinGapHamiltonian
                            framework.selectedRegime ∧
                        framework.bulkSpectrumGapped
                          framework.superconductingGapHamiltonian
                            framework.selectedRegime ∧
                          framework.OriginalUniformSpectrumFormulaPackageAt

def UniformPhaseResult
    (framework : HelicalWireFramework T) : Prop :=
  framework.UniformWireSetup ∧
    framework.exactBulkSpectrumCalculated
        framework.homogeneousHamiltonian framework.homogeneousSpectrum ∧
      framework.spectrumOf
          framework.homogeneousSpectrum framework.homogeneousHamiltonian ∧
        framework.centralGapFormulaCalculated
            framework.homogeneousSpectrum framework.zeroMomentum ∧
          framework.finiteMomentumGapPersists
              framework.homogeneousSpectrum framework.positiveFermiMomentum
                framework.negativeFermiMomentum ∧
            framework.phaseTransitionCriterionCalculated
                framework.homogeneousHamiltonian ∧
              framework.centralGapClosesAtTransition
                  framework.homogeneousHamiltonian framework.zeroMomentum ∧
                framework.finiteMomentumGapRemainsOpenAtTransition
                    framework.homogeneousHamiltonian ∧
                  framework.phaseSelectedByCriterion
                      framework.spinGapHamiltonian .spinGap
                        framework.selectedRegime ∧
                    framework.phaseSelectedByCriterion
                        framework.superconductingGapHamiltonian
                          .superconductingGap framework.selectedRegime ∧
                      framework.bulkSpectrumGapped
                          framework.spinGapHamiltonian
                            framework.selectedRegime ∧
                        framework.bulkSpectrumGapped
                          framework.superconductingGapHamiltonian
                            framework.selectedRegime ∧
                          framework.OriginalUniformSpectrumFormulaPackageAt

theorem uniform_spectrum_calculation_distinguishes_the_two_gapped_phases
    (framework : HelicalWireFramework T)
    (setup : framework.UniformWireSetup)
    (calculation : framework.UniformSpectrumCalculation) :
    framework.UniformPhaseResult :=
  ⟨setup, calculation setup⟩

/--
The uniform calculation retains the original `Eigen` and `E0` formulas and
the strict spin-gap/superconducting-gap criterion, not only named spectrum
and phase predicates.
-/
theorem uniform_spectrum_calculation_retains_original_formula_package
    (framework : HelicalWireFramework T)
    (setup : framework.UniformWireSetup)
    (calculation : framework.UniformSpectrumCalculation) :
    framework.OriginalUniformSpectrumFormulaPackageAt := by
  rcases calculation setup with
    ⟨_, _, _, _, _, _, _, _, _, _, _, formulas⟩
  exact formulas

theorem uniform_phase_result_retains_original_formula_package
    (framework : HelicalWireFramework T)
    (result : framework.UniformPhaseResult) :
    framework.OriginalUniformSpectrumFormulaPackageAt := by
  rcases result with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, formulas⟩
  exact formulas

theorem uniform_phase_result_retains_four_term_bdg_hamiltonian
    (framework : HelicalWireFramework T)
    (result : framework.UniformPhaseResult) :
    framework.SelectedBdGHamiltonianFormulaAt := by
  rcases framework.uniform_phase_result_retains_original_formula_package result with
    ⟨_, _, _, _, _, _, _, hamiltonian⟩
  exact hamiltonian

theorem uniform_spectrum_calculation_establishes_result_and_retains_original_formula_package
    (framework : HelicalWireFramework T)
    (setup : framework.UniformWireSetup)
    (calculation : framework.UniformSpectrumCalculation) :
    framework.UniformPhaseResult ∧
      framework.OriginalUniformSpectrumFormulaPackageAt := by
  have result :=
    framework.uniform_spectrum_calculation_distinguishes_the_two_gapped_phases
      setup calculation
  exact
    ⟨result, framework.uniform_phase_result_retains_original_formula_package
      result⟩

def HelicalLiquidLocalSetup
    (framework : HelicalWireFramework T) : Prop :=
  framework.chemicalPotentialInsideZeemanGap framework.quantumWire

def HelicalLiquidSetup
    (framework : HelicalWireFramework T) : Prop :=
  framework.UniformPhaseResult ∧
    framework.HelicalLiquidLocalSetup

theorem uniform_result_and_helical_local_setup_yield_helical_setup
    (framework : HelicalWireFramework T)
    (uniform : framework.UniformPhaseResult)
    (localSetup : framework.HelicalLiquidLocalSetup) :
    framework.HelicalLiquidSetup :=
  ⟨uniform, localSetup⟩

def HelicalLiquidCalculation
    (framework : HelicalWireFramework T) : Prop :=
  framework.HelicalLiquidSetup →
    framework.oppositeVelocitiesHaveOppositeSpinPrecession
        framework.quantumWire ∧
      framework.effectiveHelicalLiquid
          framework.quantumWire framework.selectedRegime ∧
        framework.smoothBackscatteringSuppressed framework.quantumWire ∧
          ¬framework.localBackscatteringStrictlyForbidden
              framework.quantumWire ∧
            framework.cleanTwoTerminalConductanceCalculated
                framework.quantumWire ∧
              framework.SelectedCleanConductanceFormulaAt

def HelicalLiquidResult
    (framework : HelicalWireFramework T) : Prop :=
  framework.HelicalLiquidSetup ∧
    framework.oppositeVelocitiesHaveOppositeSpinPrecession
        framework.quantumWire ∧
      framework.effectiveHelicalLiquid
          framework.quantumWire framework.selectedRegime ∧
        framework.smoothBackscatteringSuppressed framework.quantumWire ∧
          ¬framework.localBackscatteringStrictlyForbidden
              framework.quantumWire ∧
            framework.cleanTwoTerminalConductanceCalculated
                framework.quantumWire ∧
              framework.SelectedCleanConductanceFormulaAt

theorem zeeman_gap_with_selected_chemical_potential_yields_effective_helical_liquid
    (framework : HelicalWireFramework T)
    (setup : framework.HelicalLiquidSetup)
    (calculation : framework.HelicalLiquidCalculation) :
    framework.HelicalLiquidResult :=
  ⟨setup, calculation setup⟩

theorem helical_liquid_result_retains_printed_conductance_plateaus
    (framework : HelicalWireFramework T)
    (result : framework.HelicalLiquidResult) :
    framework.SelectedCleanConductanceFormulaAt :=
  result.2.2.2.2.2.2

def InterfaceLocalSetup
    (framework : HelicalWireFramework T)
    (control : SpatialControl)
    (profile : T.ParameterProfile)
    (interface : T.Interface) : Prop :=
  framework.profileVariesControl profile control ∧
    framework.profileCrossesBulkPhaseBoundary profile interface ∧
      framework.interfaceSeparatesPhases
        interface .spinGap .superconductingGap framework.selectedRegime

def InterfaceSetup
    (framework : HelicalWireFramework T)
    (control : SpatialControl)
    (profile : T.ParameterProfile)
    (interface : T.Interface) : Prop :=
  framework.UniformPhaseResult ∧
    framework.InterfaceLocalSetup control profile interface

theorem uniform_result_and_interface_local_setup_yield_interface_setup
    (framework : HelicalWireFramework T)
    (control : SpatialControl)
    (profile : T.ParameterProfile)
    (interface : T.Interface)
    (uniform : framework.UniformPhaseResult)
    (localSetup : framework.InterfaceLocalSetup control profile interface) :
    framework.InterfaceSetup control profile interface :=
  ⟨uniform, localSetup⟩

def ExactInterfaceCalculation
    (framework : HelicalWireFramework T)
    (control : SpatialControl)
    (profile : T.ParameterProfile)
    (interface : T.Interface)
    (hamiltonian : T.Hamiltonian)
    (mode : T.Mode) : Prop :=
  framework.InterfaceSetup control profile interface →
    framework.interfaceHamiltonianLinearized
        hamiltonian interface ∧
      framework.squaredHamiltonianReduced
          hamiltonian interface ∧
        framework.exactBoundaryWavefunctionCalculated
            hamiltonian interface mode ∧
          framework.modeSolvesBoundaryEquation
              mode interface hamiltonian
                framework.selectedRegime ∧
            framework.modeLocalizedAt
                mode interface framework.selectedRegime ∧
              framework.modeAtZeroEnergyFor
                  mode hamiltonian framework.selectedRegime ∧
                framework.modeSelfConjugate mode ∧
                  framework.modeSeparatedFromExcitationsByGap
                      mode framework.selectedRegime ∧
                    framework.SelectedLinearInterfaceFormulaAt
                      control hamiltonian interface mode


/-- The interface dynamics before the separately derived operator-adjoint identification. -/
def ExactInterfaceDynamicsCalculation
    (framework : HelicalWireFramework T)
    (control : SpatialControl) (profile : T.ParameterProfile)
    (interface : T.Interface) (hamiltonian : T.Hamiltonian) (mode : T.Mode) : Prop :=
  framework.InterfaceSetup control profile interface →
    framework.interfaceHamiltonianLinearized hamiltonian interface ∧
      framework.squaredHamiltonianReduced hamiltonian interface ∧
        framework.exactBoundaryWavefunctionCalculated hamiltonian interface mode ∧
          framework.modeSolvesBoundaryEquation mode interface hamiltonian framework.selectedRegime ∧
            framework.modeLocalizedAt mode interface framework.selectedRegime ∧
              framework.modeAtZeroEnergyFor mode hamiltonian framework.selectedRegime ∧
                framework.modeSeparatedFromExcitationsByGap mode framework.selectedRegime ∧
                  framework.SelectedLinearInterfaceFormulaAt control hamiltonian interface mode

/-- Exact representation of the selected source operator, with no self-conjugacy proof field. -/
def LinearOperatorSelfConjugacyRepresentationAt
    {Basis : Type*} [Fintype Basis] [DecidableEq Basis]
    (framework : HelicalWireFramework T) (control : SpatialControl) (mode : T.Mode)
    (family : FermionicModeAlgebra.Family (Fin 2) Basis) : Prop :=
  let readout :=
    match control with
    | .zeemanField => framework.zeemanInterfaceFormulaReadout
    | .pairingGap => framework.pairingInterfaceFormulaReadout
    | _ => framework.zeemanInterfaceFormulaReadout
  framework.modeSelfConjugate mode ↔
    FermionicModeAlgebra.SelfConjugateAt (family.linearOperator readout.operatorCoefficients)

theorem interface_dynamics_and_actual_operator_derive_the_source_calculation
    {Basis : Type*} [Fintype Basis] [DecidableEq Basis]
    (framework : HelicalWireFramework T)
    (control : SpatialControl) (profile : T.ParameterProfile)
    (interface : T.Interface) (hamiltonian : T.Hamiltonian) (mode : T.Mode)
    (family : FermionicModeAlgebra.Family (Fin 2) Basis)
    (representation : framework.LinearOperatorSelfConjugacyRepresentationAt control mode family)
    (dynamics : framework.ExactInterfaceDynamicsCalculation
      control profile interface hamiltonian mode) :
    framework.ExactInterfaceCalculation control profile interface hamiltonian mode := by
  intro setup
  obtain ⟨linearized, squared, wavefunction, equation, localized, zero, gap, formulas⟩ :=
    dynamics setup
  let readout :=
    match control with
    | .zeemanField => framework.zeemanInterfaceFormulaReadout
    | .pairingGap => framework.pairingInterfaceFormulaReadout
    | _ => framework.zeemanInterfaceFormulaReadout
  have source : readout.SourceFormulaAt := formulas.2.2
  have coefficients := source.2.2.2.2.2.2
  have selfConjugate := readout.printed_spin_coefficients_derive_actual_self_conjugacy
    coefficients family
  exact ⟨linearized, squared, wavefunction, equation, localized, zero,
    representation.mpr selfConjugate, gap, formulas⟩


def ExactInterfaceResult
    (framework : HelicalWireFramework T)
    (control : SpatialControl)
    (profile : T.ParameterProfile)
    (interface : T.Interface)
    (hamiltonian : T.Hamiltonian)
    (mode : T.Mode) : Prop :=
  framework.InterfaceSetup control profile interface ∧
    framework.interfaceHamiltonianLinearized
        hamiltonian interface ∧
      framework.squaredHamiltonianReduced
          hamiltonian interface ∧
        framework.exactBoundaryWavefunctionCalculated
            hamiltonian interface mode ∧
          framework.modeSolvesBoundaryEquation
              mode interface hamiltonian
                framework.selectedRegime ∧
            framework.modeLocalizedAt
                mode interface framework.selectedRegime ∧
              framework.modeAtZeroEnergyFor
                  mode hamiltonian framework.selectedRegime ∧
                framework.modeSelfConjugate mode ∧
                  framework.modeSeparatedFromExcitationsByGap
                      mode framework.selectedRegime ∧
                    framework.SelectedLinearInterfaceFormulaAt
                      control hamiltonian interface mode

theorem spatially_varying_zeeman_field_yields_exact_majorana_mode
    (framework : HelicalWireFramework T)
    (setup :
      framework.InterfaceSetup
        .zeemanField framework.zeemanProfile framework.zeemanInterface)
    (calculation :
      framework.ExactInterfaceCalculation
        .zeemanField framework.zeemanProfile
          framework.zeemanInterface framework.zeemanInterfaceHamiltonian
            framework.zeemanMode) :
    framework.ExactInterfaceResult
      .zeemanField framework.zeemanProfile
        framework.zeemanInterface framework.zeemanInterfaceHamiltonian
          framework.zeemanMode :=
  ⟨setup, calculation setup⟩

theorem spatially_varying_pairing_gap_yields_exact_majorana_mode
    (framework : HelicalWireFramework T)
    (setup :
      framework.InterfaceSetup
        .pairingGap framework.pairingProfile framework.pairingInterface)
    (calculation :
      framework.ExactInterfaceCalculation
        .pairingGap framework.pairingProfile
          framework.pairingInterface framework.pairingInterfaceHamiltonian
            framework.pairingMode) :
    framework.ExactInterfaceResult
      .pairingGap framework.pairingProfile
        framework.pairingInterface framework.pairingInterfaceHamiltonian
          framework.pairingMode :=
  ⟨setup, calculation setup⟩

theorem exact_interface_result_retains_original_oscillator_and_operator
    (framework : HelicalWireFramework T)
    (control : SpatialControl)
    (profile : T.ParameterProfile)
    (interface : T.Interface)
    (hamiltonian : T.Hamiltonian)
    (mode : T.Mode)
    (result : framework.ExactInterfaceResult
      control profile interface hamiltonian mode) :
    framework.SelectedLinearInterfaceFormulaAt
      control hamiltonian interface mode := by
  rcases result with
    ⟨_, _, _, _, _, _, _, _, _, sourceFormula⟩
  exact sourceFormula

def ChemicalPotentialInterfaceCalculation
    (framework : HelicalWireFramework T) : Prop :=
  framework.InterfaceSetup
      .chemicalPotential framework.chemicalPotentialProfile
        framework.chemicalPotentialInterface →
    framework.boundaryWavefunctionsMatched
        framework.chemicalInterfaceHamiltonian
          framework.chemicalPotentialInterface
            framework.chemicalPotentialMode ∧
      framework.modeSolvesBoundaryEquation
          framework.chemicalPotentialMode
            framework.chemicalPotentialInterface
              framework.chemicalInterfaceHamiltonian
                framework.selectedRegime ∧
        framework.modeLocalizedAt
            framework.chemicalPotentialMode
              framework.chemicalPotentialInterface framework.selectedRegime ∧
          framework.modeAtZeroEnergyFor
              framework.chemicalPotentialMode
                framework.chemicalInterfaceHamiltonian
                  framework.selectedRegime ∧
            framework.modeSelfConjugate framework.chemicalPotentialMode ∧
              framework.modeSeparatedFromExcitationsByGap
                  framework.chemicalPotentialMode framework.selectedRegime ∧
                framework.SelectedChemicalInterfaceMatchingFormulaAt

def ChemicalPotentialInterfaceResult
    (framework : HelicalWireFramework T) : Prop :=
  framework.InterfaceSetup
      .chemicalPotential framework.chemicalPotentialProfile
        framework.chemicalPotentialInterface ∧
    framework.boundaryWavefunctionsMatched
        framework.chemicalInterfaceHamiltonian
          framework.chemicalPotentialInterface
            framework.chemicalPotentialMode ∧
      framework.modeSolvesBoundaryEquation
          framework.chemicalPotentialMode
            framework.chemicalPotentialInterface
              framework.chemicalInterfaceHamiltonian
                framework.selectedRegime ∧
        framework.modeLocalizedAt
            framework.chemicalPotentialMode
              framework.chemicalPotentialInterface framework.selectedRegime ∧
          framework.modeAtZeroEnergyFor
              framework.chemicalPotentialMode
                framework.chemicalInterfaceHamiltonian
                  framework.selectedRegime ∧
            framework.modeSelfConjugate framework.chemicalPotentialMode ∧
              framework.modeSeparatedFromExcitationsByGap
                  framework.chemicalPotentialMode framework.selectedRegime ∧
                framework.SelectedChemicalInterfaceMatchingFormulaAt

theorem chemical_potential_interface_matching_yields_majorana_bound_state
    (framework : HelicalWireFramework T)
    (setup :
      framework.InterfaceSetup
        .chemicalPotential framework.chemicalPotentialProfile
          framework.chemicalPotentialInterface)
    (calculation : framework.ChemicalPotentialInterfaceCalculation) :
    framework.ChemicalPotentialInterfaceResult :=
  ⟨setup, calculation setup⟩

theorem chemical_interface_result_retains_printed_decay_and_matching_formulas
    (framework : HelicalWireFramework T)
    (result : framework.ChemicalPotentialInterfaceResult) :
    framework.SelectedChemicalInterfaceMatchingFormulaAt := by
  rcases result with
    ⟨_, _, _, _, _, _, _, sourceFormula⟩
  exact sourceFormula

def PairingSignLocalSetup
    (framework : HelicalWireFramework T) : Prop :=
  framework.profileVariesControl
      framework.pairingSignProfile .pairingSign ∧
    framework.profileCrossesBulkPhaseBoundary
      framework.pairingSignProfile framework.pairingSignInterface

def PairingSignSetup
    (framework : HelicalWireFramework T) : Prop :=
  framework.UniformPhaseResult ∧
    framework.PairingSignLocalSetup

theorem uniform_result_and_pairing_sign_local_setup_yield_pairing_sign_setup
    (framework : HelicalWireFramework T)
    (uniform : framework.UniformPhaseResult)
    (localSetup : framework.PairingSignLocalSetup) :
    framework.PairingSignSetup :=
  ⟨uniform, localSetup⟩

def PairingSignCalculation
    (framework : HelicalWireFramework T) : Prop :=
  framework.PairingSignSetup →
    framework.numberOfMajoranaModesAt framework.pairingSignInterface 2 ∧
      framework.modeAtZeroEnergyFor
          framework.firstPairingSignMode framework.spinGapHamiltonian
            framework.selectedRegime ∧
        framework.modeAtZeroEnergyFor
            framework.secondPairingSignMode framework.spinGapHamiltonian
              framework.selectedRegime ∧
          framework.modeSelfConjugate framework.firstPairingSignMode ∧
            framework.modeSelfConjugate framework.secondPairingSignMode ∧
              framework.weakModeCouplingSplitsDegeneracy
                  framework.firstPairingSignMode
                    framework.secondPairingSignMode ∧
                framework.SelectedPairingSignDoubletFormulaAt

def PairingSignResult
    (framework : HelicalWireFramework T) : Prop :=
  framework.PairingSignSetup ∧
    framework.numberOfMajoranaModesAt framework.pairingSignInterface 2 ∧
      framework.modeAtZeroEnergyFor
          framework.firstPairingSignMode framework.spinGapHamiltonian
            framework.selectedRegime ∧
        framework.modeAtZeroEnergyFor
            framework.secondPairingSignMode framework.spinGapHamiltonian
              framework.selectedRegime ∧
          framework.modeSelfConjugate framework.firstPairingSignMode ∧
            framework.modeSelfConjugate framework.secondPairingSignMode ∧
              framework.weakModeCouplingSplitsDegeneracy
                  framework.firstPairingSignMode
                    framework.secondPairingSignMode ∧
                framework.SelectedPairingSignDoubletFormulaAt

theorem pairing_sign_change_yields_two_split_majorana_modes
    (framework : HelicalWireFramework T)
    (setup : framework.PairingSignSetup)
    (calculation : framework.PairingSignCalculation) :
    framework.PairingSignResult :=
  ⟨setup, calculation setup⟩

theorem pairing_sign_result_retains_two_modes_and_their_weak_splitting
    (framework : HelicalWireFramework T)
    (result : framework.PairingSignResult) :
    framework.SelectedPairingSignDoubletFormulaAt := by
  rcases result with
    ⟨_, _, _, _, _, _, _, sourceFormula⟩
  exact sourceFormula

def ExperimentalLocalSetup
    (framework : HelicalWireFramework T) : Prop :=
  framework.candidateMaterial framework.inAsCandidate ∧
    framework.candidateHasStrongSpinOrbitCoupling
        framework.inAsCandidate ∧
      framework.gateCanTuneChemicalPotentialProfile
        framework.inAsCandidate framework.chemicalPotentialProfile ∧
        framework.probeTargetsLocalZeroBiasSignature
          framework.tunnelingProbe framework.chemicalPotentialInterface

def ExperimentalSetup
    (framework : HelicalWireFramework T) : Prop :=
  framework.ChemicalPotentialInterfaceResult ∧
    framework.PairingSignResult ∧
      framework.ExperimentalLocalSetup

theorem chemical_sign_results_and_experimental_local_setup_yield_experimental_setup
    (framework : HelicalWireFramework T)
    (chemical : framework.ChemicalPotentialInterfaceResult)
    (sign : framework.PairingSignResult)
    (localSetup : framework.ExperimentalLocalSetup) :
    framework.ExperimentalSetup :=
  ⟨chemical, sign, localSetup⟩

def ExperimentalResponseCalculation
    (framework : HelicalWireFramework T) : Prop :=
  framework.ExperimentalSetup →
    framework.pairingSignJunctionHasFluxPeriod
        framework.pairingSignInterface .hOverE ∧
      framework.lowFrequencyShotNoiseRevealsPeriod
          framework.tunnelingProbe framework.pairingSignInterface ∧
        framework.networkAllowsSeparatePhaseManipulation
            framework.wireNetwork ∧
          framework.SelectedFractionalJosephsonFormulaAt

def ExperimentalVortexExpectation
    (framework : HelicalWireFramework T) : Prop :=
  framework.vortexCrossingExpectedToActNontrivially
    framework.wireNetwork

def DeferredExperimentalScope
    (framework : HelicalWireFramework T) : Prop :=
  ¬framework.detailedBraidingAnalysisCompleted framework.wireNetwork ∧
    ¬framework.materialRealizationEstablished framework.inAsCandidate ∧
      ¬framework.faultTolerantQuantumProcessingEstablished
        framework.wireNetwork

def QualifiedExperimentalResult
    (framework : HelicalWireFramework T) : Prop :=
  framework.ExperimentalSetup ∧
    framework.pairingSignJunctionHasFluxPeriod
        framework.pairingSignInterface .hOverE ∧
      framework.lowFrequencyShotNoiseRevealsPeriod
          framework.tunnelingProbe framework.pairingSignInterface ∧
        framework.networkAllowsSeparatePhaseManipulation
            framework.wireNetwork ∧
          framework.SelectedFractionalJosephsonFormulaAt ∧
            framework.vortexCrossingExpectedToActNontrivially
                framework.wireNetwork ∧
              ¬framework.detailedBraidingAnalysisCompleted
                  framework.wireNetwork ∧
                ¬framework.materialRealizationEstablished
                    framework.inAsCandidate ∧
                  ¬framework.faultTolerantQuantumProcessingEstablished
                    framework.wireNetwork

theorem calculated_modes_support_only_qualified_experimental_proposals
    (framework : HelicalWireFramework T)
    (setup : framework.ExperimentalSetup)
    (calculation : framework.ExperimentalResponseCalculation)
    (vortexExpectation :
      framework.vortexCrossingExpectedToActNontrivially
        framework.wireNetwork)
    (braidingDeferred :
      ¬framework.detailedBraidingAnalysisCompleted framework.wireNetwork)
    (materialOpen :
      ¬framework.materialRealizationEstablished framework.inAsCandidate)
    (faultToleranceOpen :
      ¬framework.faultTolerantQuantumProcessingEstablished
        framework.wireNetwork) :
    framework.QualifiedExperimentalResult := by
  rcases calculation setup with
    ⟨period, shotNoise, manipulation, sourceFormula⟩
  exact
    ⟨setup, period, shotNoise, manipulation, sourceFormula, vortexExpectation,
      braidingDeferred, materialOpen, faultToleranceOpen⟩

theorem experimental_inputs_yield_qualified_assessment
    (framework : HelicalWireFramework T)
    (setup : framework.ExperimentalSetup)
    (calculation : framework.ExperimentalResponseCalculation)
    (vortexExpectation : framework.ExperimentalVortexExpectation)
    (openScope : framework.DeferredExperimentalScope) :
    framework.QualifiedExperimentalResult :=
  framework.calculated_modes_support_only_qualified_experimental_proposals
    setup calculation vortexExpectation openScope.1 openScope.2.1
    openScope.2.2

theorem experimental_result_retains_doubled_josephson_flux_period
    (framework : HelicalWireFramework T)
    (result : framework.QualifiedExperimentalResult) :
    framework.SelectedFractionalJosephsonFormulaAt :=
  result.2.2.2.2.1

def toBoundaryMajoranaModeContext
    (framework : HelicalWireFramework T) :
    BoundaryMajoranaModeContext
      T.Hamiltonian T.System T.Hamiltonian BulkPhase
        T.Interface T.Mode T.Regime where
  selectedDescription := framework.chemicalInterfaceHamiltonian
  selectedSystem := framework.quantumWire
  selectedMajoranaHamiltonian := framework.spinGapHamiltonian
  selectedTrivialHamiltonian := framework.superconductingGapHamiltonian
  selectedMajoranaPhase := .spinGap
  selectedTrivialPhase := .superconductingGap
  selectedInterface := framework.chemicalPotentialInterface
  selectedMode := framework.chemicalPotentialMode
  selectedRegime := framework.selectedRegime
  validity := { validAt := framework.descriptionValidInRegime }
  descriptionModelsSystem := framework.hamiltonianGovernsSystem
  hamiltonianGovernsSystem := framework.hamiltonianGovernsSystem
  superconductingSystem := fun system _ =>
    framework.proximityCoupledToConventionalSWaveSuperconductor system
  phasesPhysicallyDistinct := fun first second => first ≠ second
  interfaceSeparatesPhases := framework.interfaceSeparatesPhases
  phaseSelectedByBulkCriterion := fun _ hamiltonian phase regime =>
    framework.phaseSelectedByCriterion hamiltonian phase regime
  bulkSpectrumGapped := framework.bulkSpectrumGapped
  modeSolvesBoundaryEquation := framework.modeSolvesBoundaryEquation
  modeLocalizedAt := framework.modeLocalizedAt
  modeAtZeroEnergyFor := framework.modeAtZeroEnergyFor
  modeSelfConjugate := framework.modeSelfConjugate

def boundaryMajoranaModel
    (framework : HelicalWireFramework T) :
    BoundaryMajoranaCalculationModel
      T.Hamiltonian T.System T.Hamiltonian BulkPhase
        T.Interface T.Mode T.Regime :=
  framework.toBoundaryMajoranaModeContext.modelAt
    framework.chemicalInterfaceHamiltonian framework.quantumWire
      framework.spinGapHamiltonian framework.superconductingGapHamiltonian
        .spinGap .superconductingGap framework.chemicalPotentialInterface
          framework.chemicalPotentialMode framework.selectedRegime

theorem boundary_majorana_model_retains_paper_semantics
    (framework : HelicalWireFramework T) :
    framework.toBoundaryMajoranaModeContext
      |>.SelectedBoundaryMajoranaSemanticsAt
        framework.boundaryMajoranaModel :=
  rfl

/-!
Author TeX lines 82-146: the source relation retains the homogeneous BdG
spectrum and gap criterion, the chemical-potential profile crossing from the
spin-gap to superconducting-gap regime, and the matched decaying zero-energy
self-adjoint solution. It stores no terminal chemical-interface result or
shared boundary-Majorana endpoint.
-/
def oregBoundaryMajoranaDerivationObtains
    (framework : HelicalWireFramework T) :
    OregBoundaryMajoranaDerivation -> Prop
  | .bdgPhaseBoundaryChemicalProfileAndMatchedDecayingZeroMode =>
      framework.UniformWireSetup ∧
        framework.UniformSpectrumCalculation ∧
          framework.profileVariesControl
              framework.chemicalPotentialProfile .chemicalPotential ∧
            framework.profileCrossesBulkPhaseBoundary
                framework.chemicalPotentialProfile
                  framework.chemicalPotentialInterface ∧
              framework.interfaceSeparatesPhases
                  framework.chemicalPotentialInterface .spinGap
                    .superconductingGap framework.selectedRegime ∧
                framework.ChemicalPotentialInterfaceCalculation ∧
                  framework.descriptionValidInRegime
                      framework.chemicalInterfaceHamiltonian
                        framework.selectedRegime ∧
                    framework.hamiltonianGovernsSystem
                        framework.chemicalInterfaceHamiltonian
                          framework.quantumWire framework.selectedRegime ∧
                      framework.hamiltonianGovernsSystem
                          framework.spinGapHamiltonian framework.quantumWire
                            framework.selectedRegime ∧
                        framework.hamiltonianGovernsSystem
                          framework.superconductingGapHamiltonian
                            framework.quantumWire framework.selectedRegime

/--
The source-facing physical setup needed to ground the selected shared model,
without bulk phase classification, gap outputs, or a boundary-mode result.
-/
def ChemicalInterfaceGroundingSetup
    (framework : HelicalWireFramework T) : Prop :=
  framework.descriptionValidInRegime
      framework.chemicalInterfaceHamiltonian framework.selectedRegime ∧
    framework.hamiltonianGovernsSystem
        framework.chemicalInterfaceHamiltonian framework.quantumWire
          framework.selectedRegime ∧
      framework.hamiltonianGovernsSystem
          framework.spinGapHamiltonian framework.quantumWire
            framework.selectedRegime ∧
        framework.hamiltonianGovernsSystem
            framework.superconductingGapHamiltonian framework.quantumWire
              framework.selectedRegime ∧
          framework.proximityCoupledToConventionalSWaveSuperconductor
              framework.quantumWire ∧
            framework.interfaceSeparatesPhases
              framework.chemicalPotentialInterface .spinGap
                .superconductingGap framework.selectedRegime

theorem chemical_interface_result_realizes_grounding_setup
    (framework : HelicalWireFramework T)
    (result : framework.ChemicalPotentialInterfaceResult)
    (descriptionValid :
      framework.descriptionValidInRegime
        framework.chemicalInterfaceHamiltonian framework.selectedRegime)
    (descriptionGoverns :
      framework.hamiltonianGovernsSystem
        framework.chemicalInterfaceHamiltonian framework.quantumWire
          framework.selectedRegime)
    (spinGapGoverns :
      framework.hamiltonianGovernsSystem
        framework.spinGapHamiltonian framework.quantumWire
          framework.selectedRegime)
    (superconductingGapGoverns :
      framework.hamiltonianGovernsSystem
        framework.superconductingGapHamiltonian framework.quantumWire
          framework.selectedRegime) :
    framework.ChemicalInterfaceGroundingSetup := by
  rcases result.1.1.1 with
    ⟨_, _, proximity, _, _, _, _, _⟩
  exact
    ⟨descriptionValid, descriptionGoverns, spinGapGoverns,
      superconductingGapGoverns, proximity, result.1.2.2.2⟩

def toBoundaryMajoranaInterpretation
    (framework : HelicalWireFramework T) :
    BoundaryMajoranaInterpretation
      (HelicalWireFramework T) T.System
      T.Hamiltonian T.System T.Hamiltonian BulkPhase
        T.Interface T.Mode T.Regime where
  theoryUsesBoundaryMajoranaModel := fun theory model =>
    theory = framework ∧
      model = framework.boundaryMajoranaModel
  boundaryMajoranaModelRepresentsWorld := fun model world =>
    model = framework.boundaryMajoranaModel ∧
      world = framework.quantumWire
  theoryClaim := fun theory model claim =>
    theory = framework ∧
      framework.toBoundaryMajoranaModeContext.SharedClaimHoldsAt
        model claim
  physicalClaim := fun world model claim =>
    world = framework.quantumWire ∧
      framework.toBoundaryMajoranaModeContext.SharedClaimHoldsAt
        model claim

theorem chemical_interface_result_realizes_shared_setup
    (framework : HelicalWireFramework T)
    (result : framework.ChemicalPotentialInterfaceResult)
    (descriptionValid :
      framework.descriptionValidInRegime
        framework.chemicalInterfaceHamiltonian framework.selectedRegime)
    (descriptionGoverns :
      framework.hamiltonianGovernsSystem
        framework.chemicalInterfaceHamiltonian framework.quantumWire
          framework.selectedRegime)
    (spinGapGoverns :
      framework.hamiltonianGovernsSystem
        framework.spinGapHamiltonian framework.quantumWire
          framework.selectedRegime)
    (superconductingGapGoverns :
      framework.hamiltonianGovernsSystem
        framework.superconductingGapHamiltonian framework.quantumWire
          framework.selectedRegime) :
    framework.toBoundaryMajoranaModeContext.BoundaryMajoranaSetupAt
      framework.chemicalInterfaceHamiltonian framework.quantumWire
        framework.spinGapHamiltonian framework.superconductingGapHamiltonian
        .spinGap .superconductingGap framework.chemicalPotentialInterface
        framework.selectedRegime := by
  have setup :=
    framework.chemical_interface_result_realizes_grounding_setup
      result descriptionValid descriptionGoverns
        spinGapGoverns superconductingGapGoverns
  rcases setup with
    ⟨descriptionValid, descriptionGoverns, spinGapGoverns,
      superconductingGapGoverns, proximity, separates⟩
  exact
    ⟨descriptionValid, descriptionGoverns, spinGapGoverns,
      superconductingGapGoverns, proximity,
      by
        show BulkPhase.spinGap ≠ BulkPhase.superconductingGap
        decide,
      by
        show BulkPhase.spinGap ≠ BulkPhase.superconductingGap
        decide,
      separates⟩

theorem chemical_interface_grounding_setup_realizes_shared_selected_setup
    (framework : HelicalWireFramework T)
    (setup : framework.ChemicalInterfaceGroundingSetup) :
    framework.toBoundaryMajoranaModeContext
      |>.SelectedBoundaryMajoranaSetupAt framework.boundaryMajoranaModel := by
  rcases setup with
    ⟨descriptionValid, descriptionGoverns, spinGapGoverns,
      superconductingGapGoverns, proximity, separates⟩
  apply
    framework.toBoundaryMajoranaModeContext
      |>.selected_semantics_and_interface_setup_establish_selected_setup
        framework.boundary_majorana_model_retains_paper_semantics
  exact
    ⟨descriptionValid, descriptionGoverns, spinGapGoverns,
      superconductingGapGoverns, proximity,
      by
        show BulkPhase.spinGap ≠ BulkPhase.superconductingGap
        decide,
      by
        show BulkPhase.spinGap ≠ BulkPhase.superconductingGap
        decide,
      separates⟩

theorem chemical_interface_result_realizes_shared_selected_setup
    (framework : HelicalWireFramework T)
    (result : framework.ChemicalPotentialInterfaceResult)
    (descriptionValid :
      framework.descriptionValidInRegime
        framework.chemicalInterfaceHamiltonian framework.selectedRegime)
    (descriptionGoverns :
      framework.hamiltonianGovernsSystem
        framework.chemicalInterfaceHamiltonian framework.quantumWire
          framework.selectedRegime)
    (spinGapGoverns :
      framework.hamiltonianGovernsSystem
        framework.spinGapHamiltonian framework.quantumWire
          framework.selectedRegime)
    (superconductingGapGoverns :
      framework.hamiltonianGovernsSystem
        framework.superconductingGapHamiltonian framework.quantumWire
          framework.selectedRegime) :
    framework.toBoundaryMajoranaModeContext
      |>.SelectedBoundaryMajoranaSetupAt framework.boundaryMajoranaModel :=
  framework
    |>.chemical_interface_grounding_setup_realizes_shared_selected_setup
      (framework.chemical_interface_result_realizes_grounding_setup
        result descriptionValid descriptionGoverns
          spinGapGoverns superconductingGapGoverns)

theorem uniform_result_realizes_shared_bulk_calculation
    (framework : HelicalWireFramework T)
    (uniform : framework.UniformPhaseResult) :
    framework.toBoundaryMajoranaModeContext.BulkPhaseCalculationAt
      framework.chemicalInterfaceHamiltonian framework.quantumWire
        framework.spinGapHamiltonian framework.superconductingGapHamiltonian
        .spinGap .superconductingGap framework.chemicalPotentialInterface
        framework.selectedRegime := by
  intro _
  rcases uniform with
    ⟨_, _, _, _, _, _, _, _, spinPhase, superconductingPhase,
      spinGap, superconductingGap, _formulas⟩
  exact ⟨spinPhase, superconductingPhase, spinGap, superconductingGap⟩

theorem chemical_interface_result_realizes_shared_boundary_calculation
    (framework : HelicalWireFramework T)
    (result : framework.ChemicalPotentialInterfaceResult) :
    framework.toBoundaryMajoranaModeContext.BoundaryModeCalculationAt
      framework.chemicalInterfaceHamiltonian framework.quantumWire
        framework.spinGapHamiltonian framework.superconductingGapHamiltonian
        .spinGap .superconductingGap framework.chemicalPotentialInterface
        framework.chemicalPotentialMode framework.selectedRegime := by
  intro _ _
  exact
    ⟨result.2.2.1, result.2.2.2.1,
      result.2.2.2.2.1, result.2.2.2.2.2.1⟩

theorem chemical_interface_inputs_make_shared_route_applicable
    (framework : HelicalWireFramework T)
    (result : framework.ChemicalPotentialInterfaceResult)
    (descriptionValid :
      framework.descriptionValidInRegime
        framework.chemicalInterfaceHamiltonian framework.selectedRegime)
    (descriptionGoverns :
      framework.hamiltonianGovernsSystem
        framework.chemicalInterfaceHamiltonian framework.quantumWire
          framework.selectedRegime)
    (spinGapGoverns :
      framework.hamiltonianGovernsSystem
        framework.spinGapHamiltonian framework.quantumWire
          framework.selectedRegime)
    (superconductingGapGoverns :
      framework.hamiltonianGovernsSystem
        framework.superconductingGapHamiltonian framework.quantumWire
          framework.selectedRegime) :
    framework.toBoundaryMajoranaModeContext
      |>.BoundaryMajoranaRouteApplicableAt
        framework.boundaryMajoranaModel :=
  framework.toBoundaryMajoranaModeContext
    |>.setup_bulk_and_boundary_calculations_make_route_applicable
      framework.boundary_majorana_model_retains_paper_semantics
      (framework.chemical_interface_result_realizes_shared_setup
        result descriptionValid descriptionGoverns
          spinGapGoverns superconductingGapGoverns)
      (framework.uniform_result_realizes_shared_bulk_calculation result.1.1)
      (framework
        |>.chemical_interface_result_realizes_shared_boundary_calculation
          result)

theorem chemical_interface_establishes_shared_boundary_majorana
    (framework : HelicalWireFramework T)
    (result : framework.ChemicalPotentialInterfaceResult)
    (descriptionValid :
      framework.descriptionValidInRegime
        framework.chemicalInterfaceHamiltonian framework.selectedRegime)
    (descriptionGoverns :
      framework.hamiltonianGovernsSystem
        framework.chemicalInterfaceHamiltonian framework.quantumWire
          framework.selectedRegime)
    (spinGapGoverns :
      framework.hamiltonianGovernsSystem
        framework.spinGapHamiltonian framework.quantumWire
          framework.selectedRegime)
    (superconductingGapGoverns :
      framework.hamiltonianGovernsSystem
        framework.superconductingGapHamiltonian framework.quantumWire
          framework.selectedRegime) :
    framework.toBoundaryMajoranaModeContext
      |>.EstablishedBoundaryMajoranaModeAt
        framework.boundaryMajoranaModel :=
  framework.toBoundaryMajoranaModeContext
    |>.applicable_route_establishes_boundary_majorana_mode
      (framework.chemical_interface_inputs_make_shared_route_applicable
        result descriptionValid descriptionGoverns
          spinGapGoverns superconductingGapGoverns)

/--
Author TeX lines 82-121: the two gapped regimes and the matched chemical
interface solution exhibit one localized zero-energy self-adjoint mode in a
direct shared boundary-Majorana model.
-/
theorem chemical_interface_exhibits_nonvacuous_shared_boundary_majorana
    (framework : HelicalWireFramework T)
    (result : framework.ChemicalPotentialInterfaceResult)
    (descriptionValid :
      framework.descriptionValidInRegime
        framework.chemicalInterfaceHamiltonian framework.selectedRegime)
    (descriptionGoverns :
      framework.hamiltonianGovernsSystem
        framework.chemicalInterfaceHamiltonian framework.quantumWire
          framework.selectedRegime)
    (spinGapGoverns :
      framework.hamiltonianGovernsSystem
        framework.spinGapHamiltonian framework.quantumWire
          framework.selectedRegime)
    (superconductingGapGoverns :
      framework.hamiltonianGovernsSystem
        framework.superconductingGapHamiltonian framework.quantumWire
          framework.selectedRegime) :
    framework.boundaryMajoranaModel
      |>.NonvacuousBoundaryMajoranaModeAt :=
  framework.toBoundaryMajoranaModeContext
    |>.established_boundary_majorana_exhibits_nonvacuous_mode
      (framework
        |>.chemical_interface_establishes_shared_boundary_majorana
          result descriptionValid descriptionGoverns
            spinGapGoverns superconductingGapGoverns)

/--
The complete chemical-interface route structurally explains its localized
self-conjugate zero mode.
-/
theorem chemical_interface_realizes_structural_boundary_majorana_explanation
    (framework : HelicalWireFramework T)
    (result : framework.ChemicalPotentialInterfaceResult)
    (descriptionValid :
      framework.descriptionValidInRegime
        framework.chemicalInterfaceHamiltonian framework.selectedRegime)
    (descriptionGoverns :
      framework.hamiltonianGovernsSystem
        framework.chemicalInterfaceHamiltonian framework.quantumWire
          framework.selectedRegime)
    (spinGapGoverns :
      framework.hamiltonianGovernsSystem
        framework.spinGapHamiltonian framework.quantumWire
          framework.selectedRegime)
    (superconductingGapGoverns :
      framework.hamiltonianGovernsSystem
        framework.superconductingGapHamiltonian framework.quantumWire
          framework.selectedRegime) :
    framework.toBoundaryMajoranaModeContext
      |>.DirectStructuralBoundaryMajoranaExplanationAt
        framework.boundaryMajoranaModel :=
  framework.toBoundaryMajoranaModeContext
    |>.established_boundary_majorana_realizes_structural_explanation
      (framework
        |>.chemical_interface_establishes_shared_boundary_majorana
          result descriptionValid descriptionGoverns
            spinGapGoverns superconductingGapGoverns)

/-!
The homogeneous spectrum, chemical-profile crossing, and matched-wavefunction
inputs realize Oreg-Refael-von Oppen's source-sensitive explanation directly.
-/
theorem
    chemical_potential_matching_inputs_realize_source_structural_boundary_majorana_explanation
    (framework : HelicalWireFramework T)
    (uniformSetup : framework.UniformWireSetup)
    (uniformCalculation : framework.UniformSpectrumCalculation)
    (profileVaries :
      framework.profileVariesControl
        framework.chemicalPotentialProfile .chemicalPotential)
    (profileCrosses :
      framework.profileCrossesBulkPhaseBoundary
        framework.chemicalPotentialProfile
          framework.chemicalPotentialInterface)
    (separates :
      framework.interfaceSeparatesPhases
        framework.chemicalPotentialInterface .spinGap
          .superconductingGap framework.selectedRegime)
    (matching : framework.ChemicalPotentialInterfaceCalculation)
    (descriptionValid :
      framework.descriptionValidInRegime
        framework.chemicalInterfaceHamiltonian framework.selectedRegime)
    (descriptionGoverns :
      framework.hamiltonianGovernsSystem
        framework.chemicalInterfaceHamiltonian framework.quantumWire
          framework.selectedRegime)
    (spinGapGoverns :
      framework.hamiltonianGovernsSystem
        framework.spinGapHamiltonian framework.quantumWire
          framework.selectedRegime)
    (superconductingGapGoverns :
      framework.hamiltonianGovernsSystem
        framework.superconductingGapHamiltonian framework.quantumWire
          framework.selectedRegime) :
    framework.toBoundaryMajoranaModeContext
      |>.DirectSourceStructuralBoundaryMajoranaExplanationAt
        framework.boundaryMajoranaModel
          .bdgPhaseBoundaryChemicalProfileAndMatchedDecayingZeroMode
            framework.oregBoundaryMajoranaDerivationObtains := by
  have uniformResult :=
    framework.uniform_spectrum_calculation_distinguishes_the_two_gapped_phases
      uniformSetup uniformCalculation
  have interfaceSetup :
      framework.InterfaceSetup
        .chemicalPotential framework.chemicalPotentialProfile
          framework.chemicalPotentialInterface :=
    ⟨uniformResult, profileVaries, profileCrosses, separates⟩
  have result :=
    framework.chemical_potential_interface_matching_yields_majorana_bound_state
      interfaceSetup matching
  exact
    framework.toBoundaryMajoranaModeContext
      |>.source_derivation_and_applicable_route_realize_source_structural_boundary_majorana_explanation
        .bdgPhaseBoundaryChemicalProfileAndMatchedDecayingZeroMode
          framework.oregBoundaryMajoranaDerivationObtains
            ⟨uniformSetup, uniformCalculation, profileVaries, profileCrosses,
              separates, matching, descriptionValid, descriptionGoverns,
              spinGapGoverns, superconductingGapGoverns⟩
            (framework.chemical_interface_inputs_make_shared_route_applicable
              result descriptionValid descriptionGoverns
                spinGapGoverns superconductingGapGoverns)

theorem boundary_majorana_model_inputs_establish_theory_model_grounding
    (framework : HelicalWireFramework T)
    (setup : framework.ChemicalInterfaceGroundingSetup) :
    framework.toBoundaryMajoranaModeContext
      |>.TheoryModelGroundingAt
        framework.toBoundaryMajoranaInterpretation
        framework framework.quantumWire
        framework.boundaryMajoranaModel :=
  framework.toBoundaryMajoranaModeContext
    |>.theory_model_inputs_establish_grounding
      framework.toBoundaryMajoranaInterpretation
      (framework
        |>.chemical_interface_grounding_setup_realizes_shared_selected_setup
          setup)
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      (fun _ modelClaim => ⟨rfl, modelClaim⟩)
      (fun _ modelClaim => ⟨rfl, modelClaim⟩)

theorem chemical_interface_establishes_grounded_shared_boundary_majorana
    (framework : HelicalWireFramework T)
    (result : framework.ChemicalPotentialInterfaceResult)
    (descriptionValid :
      framework.descriptionValidInRegime
        framework.chemicalInterfaceHamiltonian framework.selectedRegime)
    (descriptionGoverns :
      framework.hamiltonianGovernsSystem
        framework.chemicalInterfaceHamiltonian framework.quantumWire
          framework.selectedRegime)
    (spinGapGoverns :
      framework.hamiltonianGovernsSystem
        framework.spinGapHamiltonian framework.quantumWire
          framework.selectedRegime)
    (superconductingGapGoverns :
      framework.hamiltonianGovernsSystem
        framework.superconductingGapHamiltonian framework.quantumWire
          framework.selectedRegime) :
    framework.toBoundaryMajoranaModeContext
      |>.TheoryModelGroundedBoundaryMajoranaModeAt
        framework.toBoundaryMajoranaInterpretation
        framework framework.quantumWire
        framework.boundaryMajoranaModel := by
  have established :=
    framework.chemical_interface_establishes_shared_boundary_majorana
      result descriptionValid descriptionGoverns
        spinGapGoverns superconductingGapGoverns
  exact
    framework.toBoundaryMajoranaModeContext
      |>.established_result_and_grounding_establish_grounded_result
        framework.toBoundaryMajoranaInterpretation established
        (framework
          |>.boundary_majorana_model_inputs_establish_theory_model_grounding
            (framework.chemical_interface_result_realizes_grounding_setup
              result descriptionValid descriptionGoverns
                spinGapGoverns superconductingGapGoverns))

theorem grounded_chemical_interface_transfers_every_shared_majorana_claim
    (framework : HelicalWireFramework T)
    (grounded :
      framework.toBoundaryMajoranaModeContext
        |>.TheoryModelGroundedBoundaryMajoranaModeAt
          framework.toBoundaryMajoranaInterpretation
          framework framework.quantumWire
          framework.boundaryMajoranaModel) :
    ∀ claim : BoundaryMajoranaClaim,
      (framework.toBoundaryMajoranaModeContext.toTheoryModelContext
        framework.toBoundaryMajoranaInterpretation
        |>.theoryEntails
          (BoundaryMajoranaModeContext.boundaryMajoranaTheoryAt
            framework
              framework.boundaryMajoranaModel)
          claim ()) ∧
        (framework.toBoundaryMajoranaModeContext.toTheoryModelContext
          framework.toBoundaryMajoranaInterpretation
          |>.trueIn
            (BoundaryMajoranaModeContext.boundaryMajoranaWorldAt
              framework.quantumWire
                framework.boundaryMajoranaModel)
            claim ()) :=
  framework.toBoundaryMajoranaModeContext
    |>.grounded_boundary_majorana_transfers_all_claims_to_theory_and_world
      framework.toBoundaryMajoranaInterpretation grounded

def CompleteScopedResult
    (framework : HelicalWireFramework T) : Prop :=
  framework.UniformPhaseResult ∧
    framework.HelicalLiquidResult ∧
      framework.ExactInterfaceResult
          .zeemanField framework.zeemanProfile
            framework.zeemanInterface framework.zeemanInterfaceHamiltonian
              framework.zeemanMode ∧
        framework.ExactInterfaceResult
            .pairingGap framework.pairingProfile
              framework.pairingInterface framework.pairingInterfaceHamiltonian
                framework.pairingMode ∧
          framework.ChemicalPotentialInterfaceResult ∧
            framework.PairingSignResult ∧
              framework.QualifiedExperimentalResult

theorem checked_route_outputs_establish_complete_scoped_result
    (framework : HelicalWireFramework T)
    (uniform : framework.UniformPhaseResult)
    (helical : framework.HelicalLiquidResult)
    (zeeman :
      framework.ExactInterfaceResult
        .zeemanField framework.zeemanProfile
          framework.zeemanInterface framework.zeemanInterfaceHamiltonian
            framework.zeemanMode)
    (pairing :
      framework.ExactInterfaceResult
        .pairingGap framework.pairingProfile
          framework.pairingInterface framework.pairingInterfaceHamiltonian
            framework.pairingMode)
    (chemical : framework.ChemicalPotentialInterfaceResult)
    (sign : framework.PairingSignResult)
    (experimental : framework.QualifiedExperimentalResult) :
    framework.CompleteScopedResult :=
  ⟨uniform, helical, zeeman, pairing, chemical, sign, experimental⟩

theorem complete_scoped_result_retains_all_original_source_formula_families
    (framework : HelicalWireFramework T)
    (result : framework.CompleteScopedResult) :
    framework.SelectedBdGHamiltonianFormulaAt ∧
      framework.SelectedCleanConductanceFormulaAt ∧
        framework.SelectedLinearInterfaceFormulaAt
            .zeemanField framework.zeemanInterfaceHamiltonian
              framework.zeemanInterface framework.zeemanMode ∧
          framework.SelectedLinearInterfaceFormulaAt
              .pairingGap framework.pairingInterfaceHamiltonian
                framework.pairingInterface framework.pairingMode ∧
            framework.SelectedChemicalInterfaceMatchingFormulaAt ∧
              framework.SelectedPairingSignDoubletFormulaAt ∧
                framework.SelectedFractionalJosephsonFormulaAt := by
  rcases result with
    ⟨uniform, helical, zeeman, pairing, chemical, sign, experimental⟩
  exact
    ⟨framework.uniform_phase_result_retains_four_term_bdg_hamiltonian uniform,
      framework.helical_liquid_result_retains_printed_conductance_plateaus
        helical,
      framework.exact_interface_result_retains_original_oscillator_and_operator
        .zeemanField framework.zeemanProfile framework.zeemanInterface
          framework.zeemanInterfaceHamiltonian framework.zeemanMode zeeman,
      framework.exact_interface_result_retains_original_oscillator_and_operator
        .pairingGap framework.pairingProfile framework.pairingInterface
          framework.pairingInterfaceHamiltonian framework.pairingMode pairing,
      framework.chemical_interface_result_retains_printed_decay_and_matching_formulas
        chemical,
      framework.pairing_sign_result_retains_two_modes_and_their_weak_splitting sign,
      framework.experimental_result_retains_doubled_josephson_flux_period
        experimental⟩

theorem independent_routes_establish_complete_scoped_result
    (framework : HelicalWireFramework T)
    (uniformSetup : framework.UniformWireSetup)
    (uniformCalculation : framework.UniformSpectrumCalculation)
    (helicalSetup : framework.HelicalLiquidSetup)
    (helicalCalculation : framework.HelicalLiquidCalculation)
    (zeemanSetup :
      framework.InterfaceSetup
        .zeemanField framework.zeemanProfile framework.zeemanInterface)
    (zeemanCalculation :
      framework.ExactInterfaceCalculation
        .zeemanField framework.zeemanProfile
          framework.zeemanInterface framework.zeemanInterfaceHamiltonian
            framework.zeemanMode)
    (pairingSetup :
      framework.InterfaceSetup
        .pairingGap framework.pairingProfile framework.pairingInterface)
    (pairingCalculation :
      framework.ExactInterfaceCalculation
        .pairingGap framework.pairingProfile
          framework.pairingInterface framework.pairingInterfaceHamiltonian
            framework.pairingMode)
    (chemicalSetup :
      framework.InterfaceSetup
        .chemicalPotential framework.chemicalPotentialProfile
          framework.chemicalPotentialInterface)
    (chemicalCalculation : framework.ChemicalPotentialInterfaceCalculation)
    (signSetup : framework.PairingSignSetup)
    (signCalculation : framework.PairingSignCalculation)
    (experimentalSetup : framework.ExperimentalSetup)
    (experimentalCalculation : framework.ExperimentalResponseCalculation)
    (vortexExpectation :
      framework.vortexCrossingExpectedToActNontrivially
        framework.wireNetwork)
    (braidingDeferred :
      ¬framework.detailedBraidingAnalysisCompleted framework.wireNetwork)
    (materialOpen :
      ¬framework.materialRealizationEstablished framework.inAsCandidate)
    (faultToleranceOpen :
      ¬framework.faultTolerantQuantumProcessingEstablished
        framework.wireNetwork) :
    framework.CompleteScopedResult :=
  ⟨framework
      |>.uniform_spectrum_calculation_distinguishes_the_two_gapped_phases
        uniformSetup uniformCalculation,
    framework
      |>.zeeman_gap_with_selected_chemical_potential_yields_effective_helical_liquid
        helicalSetup helicalCalculation,
    framework
      |>.spatially_varying_zeeman_field_yields_exact_majorana_mode
        zeemanSetup zeemanCalculation,
    framework
      |>.spatially_varying_pairing_gap_yields_exact_majorana_mode
        pairingSetup pairingCalculation,
    framework
      |>.chemical_potential_interface_matching_yields_majorana_bound_state
        chemicalSetup chemicalCalculation,
    framework
      |>.pairing_sign_change_yields_two_split_majorana_modes
        signSetup signCalculation,
    framework
      |>.calculated_modes_support_only_qualified_experimental_proposals
        experimentalSetup experimentalCalculation vortexExpectation
          braidingDeferred materialOpen faultToleranceOpen⟩

namespace Countermodels

structure ReducedOregInterfaceModel where
  zeemanGap : Real
  pairingGap : Real
  chemicalPotential : Real
  centralGap : Real
  finiteMomentumGap : Real
  boundaryEquationResidual : Real
  localizationLength : Real
  boundaryEnergy : Real
  selfConjugacyMismatch : Real
  completedBraidingCalculationCount : Nat

def gappedBulk
    (model : ReducedOregInterfaceModel) : Prop :=
  0 < model.centralGap ∧
    0 < model.finiteMomentumGap ∧
      model.centralGap =
        abs
          (model.zeemanGap -
            Real.sqrt
              (model.pairingGap ^ 2 + model.chemicalPotential ^ 2))

def solvedBoundaryMode
    (model : ReducedOregInterfaceModel) : Prop :=
  model.boundaryEquationResidual = 0 ∧
    0 < model.localizationLength

def zeroEnergyBoundState
    (model : ReducedOregInterfaceModel) : Prop :=
  model.boundaryEnergy = 0 ∧ 0 < model.localizationLength

def selfConjugateMode
    (model : ReducedOregInterfaceModel) : Prop :=
  model.selfConjugacyMismatch = 0

def calculatedMajoranaMode
    (model : ReducedOregInterfaceModel) : Prop :=
  solvedBoundaryMode model ∧
    zeroEnergyBoundState model ∧ selfConjugateMode model

def completedBraidingProtocol
    (model : ReducedOregInterfaceModel) : Prop :=
  0 < model.completedBraidingCalculationCount

def gappedBulkWithoutBoundarySolution :
    ReducedOregInterfaceModel :=
  { zeemanGap := 2
    pairingGap := 1
    chemicalPotential := 0
    centralGap := 1
    finiteMomentumGap := 1
    boundaryEquationResidual := 1
    localizationLength := 1
    boundaryEnergy := 1
    selfConjugacyMismatch := 1
    completedBraidingCalculationCount := 0 }

def zeroEnergyWithoutSelfConjugacy :
    ReducedOregInterfaceModel :=
  { zeemanGap := 2
    pairingGap := 1
    chemicalPotential := 0
    centralGap := 1
    finiteMomentumGap := 1
    boundaryEquationResidual := 0
    localizationLength := 1
    boundaryEnergy := 0
    selfConjugacyMismatch := 1
    completedBraidingCalculationCount := 0 }

def majoranaWithoutBraidingProtocol :
    ReducedOregInterfaceModel :=
  { zeemanGap := 2
    pairingGap := 1
    chemicalPotential := 0
    centralGap := 1
    finiteMomentumGap := 1
    boundaryEquationResidual := 0
    localizationLength := 1
    boundaryEnergy := 0
    selfConjugacyMismatch := 0
    completedBraidingCalculationCount := 0 }

structure ReducedOregExperimentalProposalModel where
  proposedSignatureCount : Nat
  predictedSignalStrength : Real
  validatedMaterialCount : Nat

def experimentalSignatureProposed
    (model : ReducedOregExperimentalProposalModel) : Prop :=
  0 < model.proposedSignatureCount ∧
    0 < model.predictedSignalStrength

def materialRealization
    (model : ReducedOregExperimentalProposalModel) : Prop :=
  0 < model.validatedMaterialCount

def signatureWithoutMaterialRealization :
    ReducedOregExperimentalProposalModel :=
  { proposedSignatureCount := 1
    predictedSignalStrength := 1
    validatedMaterialCount := 0 }

theorem a_gapped_bulk_phase_does_not_solve_the_interface_equation :
    gappedBulk gappedBulkWithoutBoundarySolution ∧
      ¬solvedBoundaryMode gappedBulkWithoutBoundarySolution := by
  have absOne : abs (1 : Real) = 1 :=
    abs_of_nonneg (by norm_num)
  norm_num [gappedBulk, solvedBoundaryMode,
    gappedBulkWithoutBoundarySolution]
  exact absOne.symm

theorem a_zero_energy_bound_state_is_not_automatically_majorana :
    zeroEnergyBoundState zeroEnergyWithoutSelfConjugacy ∧
      ¬selfConjugateMode zeroEnergyWithoutSelfConjugacy := by
  norm_num [zeroEnergyBoundState, selfConjugateMode,
    zeroEnergyWithoutSelfConjugacy]

theorem a_calculated_majorana_mode_does_not_complete_a_braiding_protocol :
    calculatedMajoranaMode majoranaWithoutBraidingProtocol ∧
      ¬completedBraidingProtocol
        majoranaWithoutBraidingProtocol := by
  norm_num [calculatedMajoranaMode, solvedBoundaryMode,
    zeroEnergyBoundState, selfConjugateMode,
    completedBraidingProtocol, majoranaWithoutBraidingProtocol]

theorem a_proposed_signature_does_not_establish_material_realization :
    experimentalSignatureProposed
        signatureWithoutMaterialRealization ∧
      ¬materialRealization signatureWithoutMaterialRealization := by
  norm_num [experimentalSignatureProposed, materialRealization,
    signatureWithoutMaterialRealization]

/-- Positive mass and named wire axes do not determine the BdG coefficients. -/
noncomputable def wrongSpinOrbitHamiltonianCoefficient :
    BdGHamiltonianFormulaReadout :=
  { BdGHamiltonianFormulaReadout.originalBdGHamiltonianReadout with
      pauliCoefficientValueAt := fun term position momentum =>
        match term with
        | .spinZParticleHoleZ => 0
        | _ =>
          BdGHamiltonianFormulaReadout.originalBdGHamiltonianReadout
            |>.pauliCoefficientValueAt term position momentum }

theorem selected_wire_axes_do_not_supply_printed_bdg_hamiltonian :
    (0 < wrongSpinOrbitHamiltonianCoefficient.electronMassValue ∧
      wrongSpinOrbitHamiltonianCoefficient.SourceAxesAt) ∧
      ¬wrongSpinOrbitHamiltonianCoefficient.EquationHZeroAt := by
  constructor
  · norm_num [BdGHamiltonianFormulaReadout.SourceAxesAt,
      wrongSpinOrbitHamiltonianCoefficient,
      BdGHamiltonianFormulaReadout.originalBdGHamiltonianReadout]
  · intro coefficients
    have spinOrbit := (coefficients 0 1).2.1
    norm_num [wrongSpinOrbitHamiltonianCoefficient,
      BdGHamiltonianFormulaReadout.originalBdGHamiltonianReadout] at spinOrbit

noncomputable def parallelSpinOrbitAndZeemanAxes :
    BdGHamiltonianFormulaReadout :=
  { BdGHamiltonianFormulaReadout.originalBdGHamiltonianReadout with
      zeemanAxis := .z }

theorem positive_mass_does_not_make_zeeman_field_perpendicular :
    0 < parallelSpinOrbitAndZeemanAxes.electronMassValue ∧
      ¬parallelSpinOrbitAndZeemanAxes.SourceAxesAt := by
  constructor
  · norm_num [parallelSpinOrbitAndZeemanAxes,
      BdGHamiltonianFormulaReadout.originalBdGHamiltonianReadout]
  · intro axes
    have impossible := axes.2.2
    cases impossible

noncomputable def linearCrossingWithoutGradientCommutator :
    LinearInterfaceFormulaReadout :=
  { LinearInterfaceFormulaReadout.originalZeemanInterfaceReadout with
      gradientCommutatorCoefficientValue := 0 }

theorem linear_gap_crossing_does_not_supply_gradient_commutator :
    linearCrossingWithoutGradientCommutator.LinearGapCrossingAt ∧
      ¬linearCrossingWithoutGradientCommutator.SourceGradientCommutatorAt := by
  constructor
  · intro position
    rfl
  · norm_num [LinearInterfaceFormulaReadout.SourceGradientCommutatorAt,
      linearCrossingWithoutGradientCommutator,
      LinearInterfaceFormulaReadout.originalZeemanInterfaceReadout]

noncomputable def zeroOscillatorModeWithoutExcitedGap :
    LinearInterfaceFormulaReadout :=
  { LinearInterfaceFormulaReadout.originalZeemanInterfaceReadout with
      plusOscillatorEnergySquaredAt := fun _ => 0 }

theorem oscillator_zero_mode_does_not_imply_gapped_other_branch :
    zeroOscillatorModeWithoutExcitedGap.minusOscillatorEnergySquaredAt 0 = 0 ∧
      ¬(0 < zeroOscillatorModeWithoutExcitedGap.plusOscillatorEnergySquaredAt 0) := by
  constructor
  · have source :=
      LinearInterfaceFormulaReadout.original_zeeman_interface_oscillator_is_nonvacuously_realized
    exact
      (LinearInterfaceFormulaReadout.oscillator_has_one_zero_branch_and_one_gapped_branch
        LinearInterfaceFormulaReadout.originalZeemanInterfaceReadout source).1
  · norm_num [zeroOscillatorModeWithoutExcitedGap]

noncomputable def chemicalPhaseBoundaryWithoutPrintedDecayRates :
    ChemicalInterfaceMatchingReadout :=
  { ChemicalInterfaceMatchingReadout.originalChemicalInterfaceReadout with
      negativeDecayRateValueAt := fun _ => 1 }

theorem opposite_bulk_phases_do_not_supply_interface_decay_rates :
    chemicalPhaseBoundaryWithoutPrintedDecayRates.OppositeBulkPhasesAt ∧
      ¬chemicalPhaseBoundaryWithoutPrintedDecayRates.PrintedDecayRatesAt := by
  constructor
  · exact
      ChemicalInterfaceMatchingReadout.original_chemical_matching_formula_is_nonvacuously_realized.2.1
  · intro rates
    have left := (rates .left).2
    change (1 : Real) * 1 = 4 - Real.sqrt (5 ^ 2 - (0 : Real) ^ 2) at left
    norm_num at left

noncomputable def correctDecayWithoutChemicalMatchingCoefficients :
    ChemicalInterfaceMatchingReadout :=
  { ChemicalInterfaceMatchingReadout.originalChemicalInterfaceReadout with
      rightPositiveMatchingCoefficientReal := 0 }

theorem printed_decay_rates_do_not_supply_piecewise_matching_coefficients :
    correctDecayWithoutChemicalMatchingCoefficients.PrintedDecayRatesAt ∧
      ¬(correctDecayWithoutChemicalMatchingCoefficients
        |>.EquationMuMatchingCoefficientsAt) := by
  constructor
  · exact
      ChemicalInterfaceMatchingReadout.original_chemical_matching_formula_is_nonvacuously_realized.2.2.1
  · intro matching
    have wrongCoefficient := matching.2.1
    change (0 : Real) = 0 - 4 / 5 at wrongCoefficient
    norm_num at wrongCoefficient

structure ReducedHelicalBackscatteringReadout where
  smoothReflectionProbability : Real
  localReflectionProbability : Real
  smoothReflectionTolerance : Real

def SmoothBackscatteringSuppressedAt
    (readout : ReducedHelicalBackscatteringReadout) : Prop :=
  0 ≤ readout.smoothReflectionProbability ∧
    readout.smoothReflectionProbability < readout.smoothReflectionTolerance

def LocalBackscatteringStrictlyForbiddenAt
    (readout : ReducedHelicalBackscatteringReadout) : Prop :=
  readout.localReflectionProbability = 0

noncomputable def weakSmoothButNonzeroLocalBackscattering :
    ReducedHelicalBackscatteringReadout where
  smoothReflectionProbability := 1 / 100
  localReflectionProbability := 1 / 5
  smoothReflectionTolerance := 1 / 10

theorem weak_smooth_backscattering_does_not_forbid_local_backscattering :
    SmoothBackscatteringSuppressedAt
        weakSmoothButNonzeroLocalBackscattering ∧
      ¬LocalBackscatteringStrictlyForbiddenAt
        weakSmoothButNonzeroLocalBackscattering := by
  norm_num [SmoothBackscatteringSuppressedAt,
    LocalBackscatteringStrictlyForbiddenAt,
    weakSmoothButNonzeroLocalBackscattering]

noncomputable def centralSpinGapWithOnlyOnePairingSignMode :
    TransportAndPairingSignatureReadout :=
  { TransportAndPairingSignatureReadout.originalTransportAndPairingSignatureReadout with
      pairingSignModeCount := 1 }

theorem persistent_central_gap_does_not_imply_pairing_sign_doublet :
    centralSpinGapWithOnlyOnePairingSignMode.pairingMagnitudeValue <
        centralSpinGapWithOnlyOnePairingSignMode.zeemanGapValue ∧
      ¬centralSpinGapWithOnlyOnePairingSignMode.PairingSignDoubletAt := by
  norm_num [TransportAndPairingSignatureReadout.PairingSignDoubletAt,
    centralSpinGapWithOnlyOnePairingSignMode,
    TransportAndPairingSignatureReadout.originalTransportAndPairingSignatureReadout]

def PairingModesRemainExactlyDegenerateAt
    (readout : TransportAndPairingSignatureReadout) : Prop :=
  readout.lowerSplitModeEnergyValue = readout.upperSplitModeEnergyValue

theorem weak_coupling_splits_the_two_pairing_sign_majorana_modes :
    (TransportAndPairingSignatureReadout.originalTransportAndPairingSignatureReadout
        |>.PairingSignDoubletAt) ∧
      ¬PairingModesRemainExactlyDegenerateAt
        TransportAndPairingSignatureReadout.originalTransportAndPairingSignatureReadout := by
  have source :=
    TransportAndPairingSignatureReadout.original_transport_and_pairing_signatures_are_nonvacuously_realized
  refine ⟨source.2.2.1, ?_⟩
  norm_num [PairingModesRemainExactlyDegenerateAt,
    TransportAndPairingSignatureReadout.originalTransportAndPairingSignatureReadout]

def FractionalAndConventionalFluxPeriodsAgreeAt
    (readout : TransportAndPairingSignatureReadout) : Prop :=
  readout.fractionalJosephsonFluxPeriodValue =
    readout.conventionalJosephsonFluxPeriodValue

theorem fractional_josephson_period_is_not_conventional_period :
    (TransportAndPairingSignatureReadout.originalTransportAndPairingSignatureReadout
        |>.FractionalJosephsonFluxPeriodsAt) ∧
      ¬FractionalAndConventionalFluxPeriodsAgreeAt
        TransportAndPairingSignatureReadout.originalTransportAndPairingSignatureReadout := by
  have source :=
    TransportAndPairingSignatureReadout.original_transport_and_pairing_signatures_are_nonvacuously_realized
  refine ⟨source.2.2.2, ?_⟩
  norm_num [FractionalAndConventionalFluxPeriodsAgreeAt,
    TransportAndPairingSignatureReadout.originalTransportAndPairingSignatureReadout]

def InsideAndOutsideConductancePlateausAgreeAt
    (readout : TransportAndPairingSignatureReadout) : Prop :=
  readout.conductanceInsideZeemanGapValue =
    readout.conductanceOutsideZeemanGapValue

theorem helical_and_ordinary_conductance_plateaus_are_distinct :
    (TransportAndPairingSignatureReadout.originalTransportAndPairingSignatureReadout
        |>.CleanConductancePlateausAt) ∧
      ¬InsideAndOutsideConductancePlateausAgreeAt
        TransportAndPairingSignatureReadout.originalTransportAndPairingSignatureReadout := by
  have source :=
    TransportAndPairingSignatureReadout.original_transport_and_pairing_signatures_are_nonvacuously_realized
  refine ⟨source.2.1, ?_⟩
  norm_num [InsideAndOutsideConductancePlateausAgreeAt,
    TransportAndPairingSignatureReadout.originalTransportAndPairingSignatureReadout]

end Countermodels

end HelicalWireFramework

end PhysicsLogic.Papers.OregRefaelVonOppen2010
