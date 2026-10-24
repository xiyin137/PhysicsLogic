import PhysicsLogic.Framework.TopologicalTransverseResponse
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Formal Logic of Niu-Thouless-Wu 1985

This module parses the paper's generalization of topological Hall
quantization to interacting and disordered many-body systems.  The Kubo
manipulation, boundary-condition insensitivity estimate, thermodynamic limit,
first-Chern-class calculation, degenerate-ground-space calculation, and
parent-state construction remain explicit proposition-valued inputs.  Lean
checks the integer route and keeps the paper's fractional parent-state
scenario explicitly conditional and nonrigorous.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.NiuThoulessWu1985

open PhysicsLogic.Framework

universe u

structure NTWTypes where
  Description : Type u
  ManyBodySystem : Type u
  Hamiltonian : Type u
  MagneticField : Type u
  SubstratePotential : Type u
  Interaction : Type u
  Disorder : Type u
  BulkGeometry : Type u
  BoundaryTwistTorus : Type u
  GroundSector : Type u
  GroundState : Type u
  ExcitedSector : Type u
  Gap : Type u
  HallResponse : Type u
  TwistAverageResponse : Type u
  CurvatureIntegral : Type u
  IntegerInvariant : Type u
  ConductanceUnit : Type u
  ThermodynamicRegime : Type u
  Deformation : Type u
  DegeneracyDegree : Type u
  FractionalResponse : Type u
  ParentStateFamily : Type u
  FillingFraction : Type u
  TransportCycle : Type u
  StateSpace : Type u
  SpectralIndex : Type u
  [stateSpaceNormed : NormedAddCommGroup StateSpace]
  [stateSpaceInner : InnerProductSpace Complex StateSpace]
  [stateSpaceComplete : CompleteSpace StateSpace]

attribute [instance] NTWTypes.stateSpaceNormed NTWTypes.stateSpaceInner NTWTypes.stateSpaceComplete

inductive NTWTheory where
  | interactingDisorderedManyBodyHallTheory
deriving DecidableEq, Repr

inductive NTWWorld where
  | selectedBulkHallSystem
deriving DecidableEq, Repr

/-- NTW's many-body twist-torus derivation of the integer bulk response. -/
inductive NTWTopologicalTransverseResponseDerivation where
  | manyBodyKuboTwistAverageFirstChernAndNormalization
deriving DecidableEq, Repr

/--
Paper-local value readout for the nondegenerate and degenerate Hall-response
formula chains in the original PRB pp. 3373-3375. The spectral sums and
derivative brackets are identified with the selected operator and state data
below. The torus integrals are actual iterated interval integrals; their
evaluation and topological integrality remain distinct mathematical inputs.
-/
structure HallTopologicalFormulaReadout where
  electricChargeValue : Real
  planckConstantValue : Real
  reducedPlanckConstantValue : Real
  systemAreaValue : Real
  thetaLowerValue : Real
  thetaUpperValue : Real
  phiLowerValue : Real
  phiUpperValue : Real
  extendedThetaLowerValue : Real
  extendedThetaUpperValue : Real
  extendedPhiLowerValue : Real
  extendedPhiUpperValue : Real
  fixedTwistResponseValueAt : Real -> Real -> Real
  originalKuboSpectralSumValueAt : Real -> Real -> Complex
  transformedKuboSpectralSumValueAt : Real -> Real -> Complex
  twistCurvatureBracketValueAt : Real -> Real -> Complex
  twistAveragedResponseValue : Real
  normalizedCurvatureIntegralValue : Real
  integerInvariantValue : Int
  conductanceUnitValue : Real
  degeneracyDegreeValue : Nat
  fillingDenominatorValue : Nat
  degenerateGroundStateIndexSet : Finset Nat
  degenerateTwistCurvatureBracketValueAt : Nat -> Real -> Real -> Complex
  degenerateNormalizedCurvatureTermValueAt : Nat -> Real
  degenerateNormalizedCurvatureSumValue : Real
  extendedZoneTwistCurvatureBracketValueAt : Real -> Real -> Complex
  extendedZoneNormalizedCurvatureIntegralValue : Real
  fractionalResponseValue : Real

namespace HallTopologicalFormulaReadout

/-- Physical constants, finite area, and a nonempty degenerate sector. -/
def FormulaDomainAt
    (readout : HallTopologicalFormulaReadout) : Prop :=
  0 < readout.electricChargeValue /\
    0 < readout.planckConstantValue /\
      0 < readout.reducedPlanckConstantValue /\
        readout.reducedPlanckConstantValue =
          readout.planckConstantValue / (2 * Real.pi) /\
          0 < readout.systemAreaValue /\
            0 < readout.degeneracyDegreeValue

/--
Journal p. 3373, equation (2.1): the original many-body Kubo spectral sum.
The selected response is real, while the antisymmetric matrix-element sum is
kept as the complex imported value appearing in the printed formula.
-/
def EquationTwoOneAt
    (readout : HallTopologicalFormulaReadout) : Prop :=
  forall theta phi,
    (readout.fixedTwistResponseValueAt theta phi : Complex) =
      Complex.I *
        ((readout.electricChargeValue ^ 2 *
          readout.reducedPlanckConstantValue /
            readout.systemAreaValue : Real) : Complex) *
          readout.originalKuboSpectralSumValueAt theta phi

/--
Journal p. 3373, equation (2.6): after the boundary-phase unitary
transformation, the Kubo sum carries the reciprocal hbar normalization.
-/
def EquationTwoSixAt
    (readout : HallTopologicalFormulaReadout) : Prop :=
  forall theta phi,
    (readout.fixedTwistResponseValueAt theta phi : Complex) =
      Complex.I *
        ((readout.electricChargeValue ^ 2 /
          (readout.systemAreaValue *
            readout.reducedPlanckConstantValue) : Real) : Complex) *
          readout.transformedKuboSpectralSumValueAt theta phi

/--
Journal p. 3374, equation (2.8): fixed-boundary Hall response as the
antisymmetric twist-derivative curvature bracket.
-/
def EquationTwoEightAt
    (readout : HallTopologicalFormulaReadout) : Prop :=
  forall theta phi,
    (readout.fixedTwistResponseValueAt theta phi : Complex) =
      Complex.I *
        ((readout.electricChargeValue ^ 2 /
          readout.reducedPlanckConstantValue : Real) : Complex) *
          readout.twistCurvatureBracketValueAt theta phi

/-- Journal p. 3374: both boundary phases run over one 2 pi period. -/
def TwistTorusRangesAt
    (readout : HallTopologicalFormulaReadout) : Prop :=
  readout.thetaLowerValue = 0 /\
    readout.thetaUpperValue = 2 * Real.pi /\
      readout.phiLowerValue = 0 /\
        readout.phiUpperValue = 2 * Real.pi

/--
Equation (2.9) reverses the derivative order of the bracket in Eq. (2.8).
Its 1/(2 pi i) multiplies the integral of the negative response bracket.
-/
def NormalizedTwistCurvatureIntegralAt
    (readout : HallTopologicalFormulaReadout) : Prop :=
  (readout.normalizedCurvatureIntegralValue : Complex) =
    (1 / (((2 * Real.pi : Real) : Complex) * Complex.I)) *
      TwistCurvatureResponse.rectangularIntegral
        (fun theta phi => -readout.twistCurvatureBracketValueAt theta phi)
          readout.thetaLowerValue readout.thetaUpperValue
            readout.phiLowerValue readout.phiUpperValue

/--
Journal p. 3374, equation (2.9): only after boundary insensitivity in the
thermodynamic limit does the fixed-twist response equal its torus average,
which is the conductance unit times the normalized curvature integral.
-/
def EquationTwoNineAt
    (readout : HallTopologicalFormulaReadout) : Prop :=
  (forall theta phi,
    readout.fixedTwistResponseValueAt theta phi =
      readout.twistAveragedResponseValue) /\
    readout.twistAveragedResponseValue =
      readout.conductanceUnitValue *
        readout.normalizedCurvatureIntegralValue /\
      readout.NormalizedTwistCurvatureIntegralAt /\
      TwistCurvatureResponse.TorusIntegrableAt readout.twistCurvatureBracketValueAt

/-- The paper's conductance unit is e^2/h. -/
def ConductanceUnitAt
    (readout : HallTopologicalFormulaReadout) : Prop :=
  readout.conductanceUnitValue =
    readout.electricChargeValue ^ 2 / readout.planckConstantValue

/-- Actual averaging and orientation data, without assuming the averaged Hall normalization. -/
def TwistAveragingInputAt (readout : HallTopologicalFormulaReadout) : Prop :=
  readout.TwistTorusRangesAt ∧
    TwistCurvatureResponse.TorusIntegrableAt readout.twistCurvatureBracketValueAt ∧
    (readout.twistAveragedResponseValue : Complex) =
      TwistCurvatureResponse.torusAverage
        (fun theta phi => (readout.fixedTwistResponseValueAt theta phi : Complex)) ∧
    readout.NormalizedTwistCurvatureIntegralAt ∧
    ∀ theta phi, readout.fixedTwistResponseValueAt theta phi = readout.twistAveragedResponseValue

theorem fixed_twist_curvature_and_actual_average_derive_equation_two_nine
    (readout : HallTopologicalFormulaReadout)
    (domain : readout.FormulaDomainAt) (fixedTwist : readout.EquationTwoEightAt)
    (unit : readout.ConductanceUnitAt) (averaging : readout.TwistAveragingInputAt) :
    readout.EquationTwoNineAt := by
  rcases averaging with ⟨ranges, integrable, average, curvature, insensitive⟩
  refine ⟨insensitive, ?_, curvature, integrable⟩
  have curvatureValue : (readout.normalizedCurvatureIntegralValue : Complex) =
      TwistCurvatureResponse.normalizedCurvature readout.twistCurvatureBracketValueAt := by
    rcases ranges with ⟨thetaLower, thetaUpper, phiLower, phiUpper⟩
    simpa only [NormalizedTwistCurvatureIntegralAt, thetaLower, thetaUpper, phiLower, phiUpper,
      TwistCurvatureResponse.normalizedCurvature] using curvature
  have responseFunction :
      (fun theta phi => (readout.fixedTwistResponseValueAt theta phi : Complex)) =
      (fun theta phi => Complex.I *
        ((readout.electricChargeValue ^ 2 / readout.reducedPlanckConstantValue : Real) : Complex) *
          readout.twistCurvatureBracketValueAt theta phi) := by
    funext theta phi
    exact fixedTwist theta phi
  have normalized := TwistCurvatureResponse.averaging_response_gives_oriented_curvature
    readout.twistCurvatureBracketValueAt readout.electricChargeValue readout.planckConstantValue
    readout.reducedPlanckConstantValue domain.2.1 domain.2.2.2.1
  rw [responseFunction, normalized, ← curvatureValue] at average
  rw [unit]
  exact_mod_cast average

/--
Journal p. 3374: the normalized torus integral is the first Chern class and
therefore the selected integer invariant.
-/
def IntegerChernNormalizationAt
    (readout : HallTopologicalFormulaReadout) : Prop :=
  readout.normalizedCurvatureIntegralValue =
    (readout.integerInvariantValue : Real)

/--
Journal p. 3374, equation (3.1): the degenerate ground-space response is the
conductance unit divided by the degeneracy degree times the summed normalized
curvature integrals.
-/
def DegenerateNormalizedCurvatureTermsAt
    (readout : HallTopologicalFormulaReadout) : Prop :=
  readout.degenerateGroundStateIndexSet.card =
      readout.degeneracyDegreeValue /\
    (forall state,
      state ∈ readout.degenerateGroundStateIndexSet ->
        (readout.degenerateNormalizedCurvatureTermValueAt state : Complex) =
          (1 / (((2 * Real.pi : Real) : Complex) * Complex.I)) *
            TwistCurvatureResponse.rectangularIntegral
              (readout.degenerateTwistCurvatureBracketValueAt state)
                readout.thetaLowerValue readout.thetaUpperValue
                  readout.phiLowerValue readout.phiUpperValue) /\
      readout.degenerateNormalizedCurvatureSumValue =
        Finset.sum readout.degenerateGroundStateIndexSet
          readout.degenerateNormalizedCurvatureTermValueAt

def EquationThreeOneAt
    (readout : HallTopologicalFormulaReadout) : Prop :=
  readout.DegenerateNormalizedCurvatureTermsAt /\
    readout.fractionalResponseValue =
      readout.conductanceUnitValue *
        readout.degenerateNormalizedCurvatureSumValue /
          (readout.degeneracyDegreeValue : Real)

/--
Journal p. 3375, equation (3.12): when the summed extended-zone integral is
the integer c, the parent-state response is (e^2/h) c/p. The denominator p
is not the generic degeneracy d of Eq. (3.1) until the parent-state
construction identifies them.
-/
def EquationThreeTwelveAt
    (readout : HallTopologicalFormulaReadout) : Prop :=
  readout.extendedZoneNormalizedCurvatureIntegralValue =
      (readout.integerInvariantValue : Real) /\
    readout.fractionalResponseValue =
      readout.conductanceUnitValue *
        (readout.integerInvariantValue : Real) /
          (readout.fillingDenominatorValue : Real)

/--
The 1/p parent-state construction supplies p distinct ground sectors, so its
filling denominator is identified with the d entering Eq. (3.1).
-/
def ParentStateFillingDenominatorAt
    (readout : HallTopologicalFormulaReadout) : Prop :=
  0 < readout.fillingDenominatorValue /\
    readout.degeneracyDegreeValue = readout.fillingDenominatorValue

/--
Journal p. 3375, equation (3.11): after the p parent sectors are joined, the
theta range is extended from one period to p periods while phi keeps one
period.
-/
def ExtendedZoneRangesAt
    (readout : HallTopologicalFormulaReadout) : Prop :=
  readout.extendedThetaLowerValue = 0 /\
    readout.extendedThetaUpperValue =
      (readout.fillingDenominatorValue : Real) * (2 * Real.pi) /\
      readout.extendedPhiLowerValue = 0 /\
        readout.extendedPhiUpperValue = 2 * Real.pi

/--
The extended-zone Chern value in equations (3.11)-(3.12) is the selected
imported double integral of the extended-zone bracket with the same printed
1/(2 pi i) normalization.
-/
def ExtendedZoneNormalizedCurvatureIntegralAt
    (readout : HallTopologicalFormulaReadout) : Prop :=
  (readout.extendedZoneNormalizedCurvatureIntegralValue : Complex) =
    (1 / (((2 * Real.pi : Real) : Complex) * Complex.I)) *
      TwistCurvatureResponse.rectangularIntegral
        readout.extendedZoneTwistCurvatureBracketValueAt
          readout.extendedThetaLowerValue readout.extendedThetaUpperValue
            readout.extendedPhiLowerValue readout.extendedPhiUpperValue

def KuboSourceFormulaAt
    (readout : HallTopologicalFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.EquationTwoOneAt /\
      readout.EquationTwoSixAt /\
        readout.EquationTwoEightAt

def AveragingSourceFormulaAt
    (readout : HallTopologicalFormulaReadout) : Prop :=
  readout.TwistTorusRangesAt /\
    readout.EquationTwoNineAt

def IntegerSourceFormulaAt
    (readout : HallTopologicalFormulaReadout) : Prop :=
  readout.ConductanceUnitAt /\
    readout.IntegerChernNormalizationAt

def FractionalSourceFormulaAt
    (readout : HallTopologicalFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.TwistTorusRangesAt /\
      readout.EquationThreeOneAt

def ParentStateSourceFormulaAt
    (readout : HallTopologicalFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.ParentStateFillingDenominatorAt /\
      readout.ExtendedZoneRangesAt /\
        readout.ExtendedZoneNormalizedCurvatureIntegralAt /\
          readout.EquationThreeTwelveAt

def SourceFormulaAt
    (readout : HallTopologicalFormulaReadout) : Prop :=
  readout.KuboSourceFormulaAt /\
    readout.AveragingSourceFormulaAt /\
      readout.IntegerSourceFormulaAt /\
        readout.FractionalSourceFormulaAt /\
          readout.ParentStateSourceFormulaAt

theorem equation_two_nine_and_Chern_integrality_force_integer_response
    (readout : HallTopologicalFormulaReadout)
    (average : readout.EquationTwoNineAt)
    (unit : readout.ConductanceUnitAt)
    (integer : readout.IntegerChernNormalizationAt) :
    readout.twistAveragedResponseValue =
      (readout.electricChargeValue ^ 2 /
        readout.planckConstantValue) *
          (readout.integerInvariantValue : Real) := by
  calc
    readout.twistAveragedResponseValue =
        readout.conductanceUnitValue *
          readout.normalizedCurvatureIntegralValue := average.2.1
    _ = (readout.electricChargeValue ^ 2 /
          readout.planckConstantValue) *
            (readout.integerInvariantValue : Real) := by
      rw [unit, integer]

theorem equation_three_twelve_reduces_to_integer_at_degree_one
    (readout : HallTopologicalFormulaReadout)
    (equation : readout.EquationThreeTwelveAt)
    (denominatorOne : readout.fillingDenominatorValue = 1) :
    readout.fractionalResponseValue =
      readout.conductanceUnitValue *
        (readout.integerInvariantValue : Real) := by
  rw [equation.2, denominatorOne]
  ring

namespace Countermodels

noncomputable def wrongNamedHallTopologicalFormulaReadout :
    HallTopologicalFormulaReadout where
  electricChargeValue := 1
  planckConstantValue := 2 * Real.pi
  reducedPlanckConstantValue := 1
  systemAreaValue := 1
  thetaLowerValue := 0
  thetaUpperValue := 2 * Real.pi
  phiLowerValue := 0
  phiUpperValue := 2 * Real.pi
  extendedThetaLowerValue := 0
  extendedThetaUpperValue := 2 * Real.pi
  extendedPhiLowerValue := 0
  extendedPhiUpperValue := 2 * Real.pi
  fixedTwistResponseValueAt := fun _ _ => 1
  originalKuboSpectralSumValueAt := fun _ _ => 0
  transformedKuboSpectralSumValueAt := fun _ _ => 0
  twistCurvatureBracketValueAt := fun _ _ => 0
  twistAveragedResponseValue := 0
  normalizedCurvatureIntegralValue := 0
  integerInvariantValue := 0
  conductanceUnitValue := 1 / (2 * Real.pi)
  degeneracyDegreeValue := 1
  fillingDenominatorValue := 1
  degenerateGroundStateIndexSet := ∅
  degenerateTwistCurvatureBracketValueAt := fun _ _ _ => 0
  degenerateNormalizedCurvatureTermValueAt := fun _ => 0
  degenerateNormalizedCurvatureSumValue := 0
  extendedZoneTwistCurvatureBracketValueAt := fun _ _ => 0
  extendedZoneNormalizedCurvatureIntegralValue := 0
  fractionalResponseValue := 0

def NamedTopologicalHallOutputAt
    (readout : HallTopologicalFormulaReadout) : Prop :=
  readout.FormulaDomainAt

theorem named_topological_Hall_output_does_not_supply_printed_formulas :
    NamedTopologicalHallOutputAt wrongNamedHallTopologicalFormulaReadout /\
      Not wrongNamedHallTopologicalFormulaReadout.SourceFormulaAt := by
  refine ⟨?_, ?_⟩
  · norm_num [NamedTopologicalHallOutputAt, FormulaDomainAt,
      wrongNamedHallTopologicalFormulaReadout, Real.pi_ne_zero, Real.pi_pos]
  intro formulas
  have fixedCurvature := formulas.1.2.2.2 0 0
  norm_num [EquationTwoEightAt, wrongNamedHallTopologicalFormulaReadout]
    at fixedCurvature

/-- A nonzero integrable curvature probe; this is not a construction of a ground-state bundle. -/
noncomputable def orientedConstantReadout : HallTopologicalFormulaReadout :=
  { wrongNamedHallTopologicalFormulaReadout with
    planckConstantValue := 1
    reducedPlanckConstantValue := 1 / (2 * Real.pi)
    fixedTwistResponseValueAt := fun _ _ => -1
    originalKuboSpectralSumValueAt := fun _ _ => (2 * Real.pi) * Complex.I
    transformedKuboSpectralSumValueAt := fun _ _ => Complex.I / (2 * Real.pi)
    twistCurvatureBracketValueAt := fun _ _ => Complex.I / (2 * Real.pi)
    twistAveragedResponseValue := -1
    normalizedCurvatureIntegralValue := -1
    integerInvariantValue := -1
    conductanceUnitValue := 1 }

def SameOrderCurvatureNormalizationAt (readout : HallTopologicalFormulaReadout) : Prop :=
  (readout.normalizedCurvatureIntegralValue : Complex) =
    (1 / (((2 * Real.pi : Real) : Complex) * Complex.I)) *
      TwistCurvatureResponse.rectangularIntegral readout.twistCurvatureBracketValueAt
        readout.thetaLowerValue readout.thetaUpperValue readout.phiLowerValue readout.phiUpperValue

theorem nonzero_curvature_retains_response_but_rejects_same_order_normalization :
    (orientedConstantReadout.FormulaDomainAt ∧ orientedConstantReadout.EquationTwoEightAt ∧
      orientedConstantReadout.EquationTwoNineAt) ∧
    ¬SameOrderCurvatureNormalizationAt orientedConstantReadout := by
  have piNonzero : (Real.pi : Complex) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have domain : orientedConstantReadout.FormulaDomainAt := by
    norm_num [FormulaDomainAt, orientedConstantReadout, wrongNamedHallTopologicalFormulaReadout,
      Real.pi_pos]
  have fixedTwist : orientedConstantReadout.EquationTwoEightAt := by
    intro theta phi
    dsimp [orientedConstantReadout, wrongNamedHallTopologicalFormulaReadout]
    push_cast
    field_simp
    ring_nf
    simp [Complex.I_sq]
  have curvatureValue : TwistCurvatureResponse.normalizedCurvature
      orientedConstantReadout.twistCurvatureBracketValueAt = (-1 : Complex) := by
    change TwistCurvatureResponse.normalizedCurvature
      (fun _ _ => Complex.I / (2 * Real.pi)) = _
    rw [TwistCurvatureResponse.normalizedCurvature_const]
    push_cast
    field_simp
    ring_nf
    simp [Complex.I_sq]
  have normalized : orientedConstantReadout.NormalizedTwistCurvatureIntegralAt := by
    simpa only [NormalizedTwistCurvatureIntegralAt, TwistCurvatureResponse.normalizedCurvature,
      orientedConstantReadout, wrongNamedHallTopologicalFormulaReadout,
      Complex.ofReal_neg, Complex.ofReal_one] using curvatureValue.symm
  have averaging : orientedConstantReadout.TwistAveragingInputAt := by
    refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, normalized, fun _ _ => rfl⟩
    · simp [TwistCurvatureResponse.TorusIntegrableAt, orientedConstantReadout,
        intervalIntegral.integral_const]
    · simpa only [orientedConstantReadout, Complex.ofReal_neg, Complex.ofReal_one] using
        (TwistCurvatureResponse.torusAverage_const (-1)).symm
  have unit : orientedConstantReadout.ConductanceUnitAt := by
    norm_num [ConductanceUnitAt, orientedConstantReadout, wrongNamedHallTopologicalFormulaReadout]
  refine ⟨⟨domain, fixedTwist,
    orientedConstantReadout.fixed_twist_curvature_and_actual_average_derive_equation_two_nine
      domain fixedTwist unit averaging⟩, ?_⟩
  have wrongSign := TwistCurvatureResponse.same_order_integral_has_opposite_sign
    orientedConstantReadout.twistCurvatureBracketValueAt
  rw [curvatureValue] at wrongSign
  intro sameOrder
  change ((-1 : Real) : Complex) =
    (1 / (((2 * Real.pi : Real) : Complex) * Complex.I)) *
      TwistCurvatureResponse.rectangularIntegral orientedConstantReadout.twistCurvatureBracketValueAt
        0 (2 * Real.pi) 0 (2 * Real.pi) at sameOrder
  rw [wrongSign] at sameOrder
  have realValues := congrArg Complex.re sameOrder
  change (-1 : Real) = -(-1) at realValues
  linarith

end Countermodels

end HallTopologicalFormulaReadout

structure PaperFramework (T : NTWTypes) where
  selectedDescription : T.Description
  selectedSystem : T.ManyBodySystem
  selectedHamiltonian : T.Hamiltonian
  selectedMagneticField : T.MagneticField
  selectedPotential : T.SubstratePotential
  selectedInteraction : T.Interaction
  selectedDisorder : T.Disorder
  selectedBulkGeometry : T.BulkGeometry
  twistParameterTorus : T.BoundaryTwistTorus
  selectedGroundSector : T.GroundSector
  selectedGroundState : T.GroundState
  selectedExcitedSector : T.ExcitedSector
  selectedGap : T.Gap
  fixedTwistHallResponse : T.HallResponse
  twistAveragedHallResponse : T.TwistAverageResponse
  selectedCurvatureIntegral : T.CurvatureIntegral
  selectedIntegerInvariant : T.IntegerInvariant
  selectedConductanceUnit : T.ConductanceUnit
  selectedThermodynamicRegime : T.ThermodynamicRegime
  selectedPotentialDeformation : T.Deformation
  selectedDegeneracyDegree : T.DegeneracyDegree
  selectedFractionalResponse : T.FractionalResponse
  selectedParentStates : T.ParentStateFamily
  selectedFillingFraction : T.FillingFraction
  selectedTransportCycle : T.TransportCycle

  electricChargeValue : Real
  planckConstantValue : Real
  reducedPlanckConstantValue : Real
  systemAreaValue : Real
  thetaLowerValue : Real
  thetaUpperValue : Real
  phiLowerValue : Real
  phiUpperValue : Real
  extendedThetaLowerValue : Real
  extendedThetaUpperValue : Real
  extendedPhiLowerValue : Real
  extendedPhiUpperValue : Real
  responseValueAt : T.HallResponse -> Real -> Real -> Real
  lengthOneValue : Real
  lengthTwoValue : Real
  originalVelocitySpectralDataAt : T.Hamiltonian -> T.GroundState -> Real -> Real ->
    SpectralHallResponse.SpectralData T.StateSpace T.SpectralIndex
  transformedVelocitySpectralDataAt : T.Hamiltonian -> T.GroundState -> Real -> Real ->
    SpectralHallResponse.SpectralData T.StateSpace T.SpectralIndex
  boundaryPhaseUnitaryAt : T.Hamiltonian -> T.GroundState -> Real -> Real ->
    T.StateSpace ≃ₗᵢ[Complex] T.StateSpace
  groundStateIndexAt : T.GroundState -> Real -> Real -> T.SpectralIndex
  groundStateSectionAt : T.GroundState -> Real -> Real -> T.StateSpace
  groundFermiEnergyAt : T.GroundSector -> Real -> Real -> Real
  gapRadiusValueAt : T.Gap -> Real -> Real -> Real
  alphaBetaHamiltonianShiftAt :
    (hamiltonian : T.Hamiltonian) -> (state : T.GroundState) -> (theta phi : Real) ->
    Real -> Real ->
    (transformedVelocitySpectralDataAt hamiltonian state theta phi).hamiltonian.domain →ₗ[Complex]
      T.StateSpace
  twistAverageResponseValueAt : T.TwistAverageResponse -> Real
  curvatureIntegralValueAt : T.CurvatureIntegral -> Real
  integerInvariantValueAt : T.IntegerInvariant -> Int
  conductanceUnitValueAt : T.ConductanceUnit -> Real
  degeneracyDegreeValueAt : T.DegeneracyDegree -> Nat
  fillingDenominatorValueAt : T.FillingFraction -> Nat
  degenerateGroundStateIndexSetAt : T.GroundSector -> Finset Nat
  degenerateTwistCurvatureBracketValueAt :
    T.GroundSector -> Nat -> Real -> Real -> Complex
  degenerateNormalizedCurvatureTermValueAt :
    T.GroundSector -> Nat -> Real
  degenerateNormalizedCurvatureSumValueAt : T.GroundSector -> Real
  extendedZoneTwistCurvatureBracketValueAt :
    T.GroundSector -> Real -> Real -> Complex
  extendedZoneNormalizedCurvatureIntegralValueAt : T.GroundSector -> Real
  fractionalResponseValueAt : T.FractionalResponse -> Real
  hallTopologicalFormulaReadout : HallTopologicalFormulaReadout

  descriptionValidAt :
    T.Description -> T.ThermodynamicRegime -> Prop
  descriptionModelsSystem :
    T.Description -> T.ManyBodySystem -> T.ThermodynamicRegime -> Prop
  twoDimensionalManyBodyElectronSystem :
    T.ManyBodySystem -> Prop
  HamiltonianGovernsSystem :
    T.Hamiltonian -> T.ManyBodySystem -> Prop
  perpendicularMagneticFieldApplied :
    T.MagneticField -> T.ManyBodySystem -> Prop
  substratePotentialMayBeNonperiodic :
    T.SubstratePotential -> T.ManyBodySystem -> Prop
  manyBodyInteractionIncluded :
    T.Interaction -> T.Hamiltonian -> Prop
  substrateDisorderIncluded :
    T.Disorder -> T.SubstratePotential -> Prop
  bulkGeometrySelected :
    T.BulkGeometry -> T.ManyBodySystem -> Prop
  edgeCurrentExcludedFromBulkCalculation :
    T.BulkGeometry -> Prop

  gaugeCovariantTwistedBoundaryConditions :
    T.ManyBodySystem -> T.BoundaryTwistTorus -> Prop
  twistParameterSpaceIsClosedTwoCycle :
    T.BoundaryTwistTorus -> Prop
  transformedHamiltonianDependsOnTwists :
    T.Hamiltonian -> T.BoundaryTwistTorus -> Prop
  selectedGroundStateSpansGroundSector :
    T.GroundState -> T.GroundSector -> Prop
  fixedTwistBulkHallResponseSelected :
    T.HallResponse -> T.ManyBodySystem -> T.ThermodynamicRegime -> Prop
  weakFieldZeroTemperatureRegime :
    T.ManyBodySystem -> T.ThermodynamicRegime -> Prop

  noLongRangeGroundStateCorrelations :
    T.GroundState -> T.ManyBodySystem -> Prop
  boundarySensitivityExponentiallySmallInBulk :
    T.HallResponse -> T.BoundaryTwistTorus -> T.ThermodynamicRegime -> Prop
  thermodynamicLimitTaken :
    T.ManyBodySystem -> T.ThermodynamicRegime -> Prop
  fixedTwistResponseEqualsTwistAverageInLimit :
    T.HallResponse -> T.TwistAverageResponse -> T.ThermodynamicRegime -> Prop
  twistAverageEqualsCurvatureIntegral :
    T.TwistAverageResponse -> T.GroundSector -> T.BoundaryTwistTorus ->
      T.CurvatureIntegral -> Prop

  groundStateReturnsUpToPhaseAroundTwistCycles :
    T.GroundState -> T.BoundaryTwistTorus -> Prop
  curvatureIntegralIsFirstChernClass :
    T.CurvatureIntegral -> T.GroundSector -> T.BoundaryTwistTorus -> Prop
  firstChernClassIsIntegerInvariant :
    T.CurvatureIntegral -> T.IntegerInvariant -> Prop
  integerResponseNormalizationCalculated :
    T.TwistAverageResponse -> T.IntegerInvariant -> T.ConductanceUnit -> Prop

  deformationVariesPotentialsContinuously :
    T.Deformation -> T.SubstratePotential -> T.Interaction -> T.Disorder -> Prop
  finiteGapRemainsOpenAlongDeformation :
    T.Deformation -> T.Gap -> T.GroundSector -> Prop
  ChernInvariantStableAlongGapPreservingDeformation :
    T.Deformation -> T.IntegerInvariant -> Prop
  integerHallResponseStableAlongDeformation :
    T.Deformation -> T.TwistAverageResponse -> Prop
  gapMayBeMagneticPeriodicOrInteractionGenerated :
    T.Gap -> T.MagneticField -> T.SubstratePotential -> T.Interaction -> Prop

  groundSectorHasFiniteDegeneracy :
    T.GroundSector -> T.DegeneracyDegree -> Prop
  degenerateGroundStatesMacroscopicallySeparated :
    T.GroundSector -> Prop
  sumOfDegenerateCurvatureIntegralsIsTopological :
    T.GroundSector -> T.BoundaryTwistTorus -> T.IntegerInvariant -> Prop
  degenerateAverageNormalizationCalculated :
    T.IntegerInvariant -> T.DegeneracyDegree -> T.ConductanceUnit ->
      T.FractionalResponse -> Prop
  fractionalResponseRequiresDegeneracyInThisRoute :
    T.FractionalResponse -> T.GroundSector -> Prop
  discreteSymmetryBreakingRequiredInThisRoute :
    T.GroundSector -> Prop
  interactionGeneratedGapRequiredInThisRoute :
    T.Gap -> T.Interaction -> Prop

  parentStatesConstructedAtFractionalFilling :
    T.ParentStateFamily -> T.FillingFraction -> T.BoundaryTwistTorus -> Prop
  parentStatesBelongToDistinctMagneticTranslationSectors :
    T.ParentStateFamily -> Prop
  adiabaticInteractionSwitchingProposed :
    T.ParentStateFamily -> T.Interaction -> T.GroundSector -> Prop
  parentStateCountingPredictsDegeneracy :
    T.ParentStateFamily -> T.DegeneracyDegree -> Prop
  parentStateScenarioPredictsSymmetryBreaking :
    T.ParentStateFamily -> T.GroundSector -> Prop
  authorsDoNotClaimRigorousProofOfParentStateScenario :
    T.ParentStateFamily -> Prop
  evenDenominatorAndGeometryQuestionsRemainOpen :
    T.FillingFraction -> Prop

  twistCycleRepresentsAdiabaticFluxInsertion :
    T.TransportCycle -> T.BoundaryTwistTorus -> Prop
  twistAveragedResponseEqualsTransportedChargePerCycle :
    T.TwistAverageResponse -> T.TransportCycle -> Prop
  LaughlinArgumentUsesAdditionalApproximation :
    T.TransportCycle -> Prop
  bulkResultDoesNotCalculateEdgeCurrents :
    T.BulkGeometry -> Prop
  mobilityGapExtensionAsserted :
    T.Gap -> T.Disorder -> Prop

  theoryUsesTopologicalResponseModelAt :
    NTWTheory →
      T.Description → T.ManyBodySystem → T.BoundaryTwistTorus →
        T.GroundSector → T.TwistAverageResponse → T.CurvatureIntegral →
          T.IntegerInvariant → T.ConductanceUnit → T.ThermodynamicRegime →
            Prop
  topologicalResponseModelRepresentsWorldAt :
    T.Description → T.ManyBodySystem → T.BoundaryTwistTorus →
      T.GroundSector → T.TwistAverageResponse → T.CurvatureIntegral →
        T.IntegerInvariant → T.ConductanceUnit → T.ThermodynamicRegime →
          NTWWorld → Prop
  theoryAcceptsTopologicalResponseClaimAt :
    NTWTheory →
      T.Description → T.ManyBodySystem → T.BoundaryTwistTorus →
        T.GroundSector → T.TwistAverageResponse → T.CurvatureIntegral →
          T.IntegerInvariant → T.ConductanceUnit → T.ThermodynamicRegime →
            TopologicalTransverseResponseClaim → Prop
  worldRealizesTopologicalResponseClaimAt :
    NTWWorld →
      T.Description → T.ManyBodySystem → T.BoundaryTwistTorus →
        T.GroundSector → T.TwistAverageResponse → T.CurvatureIntegral →
          T.IntegerInvariant → T.ConductanceUnit → T.ThermodynamicRegime →
            TopologicalTransverseResponseClaim → Prop

namespace PaperFramework

variable {T : NTWTypes}

noncomputable def originalKuboSpectralSumValueAt (framework : PaperFramework T)
    (hamiltonian : T.Hamiltonian) (state : T.GroundState) (theta phi : Real) : Complex :=
  (framework.originalVelocitySpectralDataAt hamiltonian state theta phi).spectralSum

noncomputable def transformedKuboSpectralSumValueAt (framework : PaperFramework T)
    (hamiltonian : T.Hamiltonian) (state : T.GroundState) (theta phi : Real) : Complex :=
  ((framework.transformedVelocitySpectralDataAt hamiltonian state theta phi).scaleOperators
    framework.reducedPlanckConstantValue).spectralSum

noncomputable def twistCurvatureBracketValueAt (framework : PaperFramework T)
    (state : T.GroundState) (theta phi : Real) : Complex :=
  let thetaDerivative := deriv (fun coordinate => framework.groundStateSectionAt state coordinate phi) theta
  let phiDerivative := deriv (framework.groundStateSectionAt state theta) phi
  inner Complex thetaDerivative phiDerivative - inner Complex phiDerivative thetaDerivative

/-- The alpha/beta shifts act on the same transformed Hamiltonian family, with theta = alpha L1. -/
def ShiftedHamiltonianCoherenceAt (framework : PaperFramework T)
    (hamiltonian : T.Hamiltonian) (state : T.GroundState) (theta phi : Real) : Prop :=
  ∀ alphaShift betaShift
    (vector : (framework.transformedVelocitySpectralDataAt hamiltonian state theta phi).hamiltonian.domain),
    let shifted := (framework.transformedVelocitySpectralDataAt hamiltonian state
      (theta + framework.lengthOneValue * alphaShift)
      (phi + framework.lengthTwoValue * betaShift)).hamiltonian
    ∃ shiftedVector : shifted.domain,
      (shiftedVector : T.StateSpace) = (vector : T.StateSpace) ∧
      shifted shiftedVector =
        framework.alphaBetaHamiltonianShiftAt hamiltonian state theta phi alphaShift betaShift vector

def velocityOperatorsAreTwistDerivatives (framework : PaperFramework T)
    (hamiltonian : T.Hamiltonian) (torus : T.BoundaryTwistTorus) : Prop :=
  torus = framework.twistParameterTorus ∧ 0 < framework.lengthOneValue ∧
    0 < framework.lengthTwoValue ∧
    framework.systemAreaValue = framework.lengthOneValue * framework.lengthTwoValue ∧
    ∀ theta phi,
    framework.ShiftedHamiltonianCoherenceAt hamiltonian framework.selectedGroundState theta phi ∧
    ((framework.transformedVelocitySpectralDataAt hamiltonian framework.selectedGroundState theta phi).scaleOperators
      framework.reducedPlanckConstantValue).HamiltonianDerivativeOperatorsAt
        (framework.alphaBetaHamiltonianShiftAt hamiltonian framework.selectedGroundState theta phi)

def groundStateNondegenerateForEveryTwist (framework : PaperFramework T)
    (sector : T.GroundSector) (torus : T.BoundaryTwistTorus) : Prop :=
  sector = framework.selectedGroundSector ∧ torus = framework.twistParameterTorus ∧
    ∀ theta phi index,
      (framework.originalVelocitySpectralDataAt framework.selectedHamiltonian
        framework.selectedGroundState theta phi).occupied index ↔
          index = framework.groundStateIndexAt framework.selectedGroundState theta phi

def groundSectorSeparatedByFiniteGapForEveryTwist (framework : PaperFramework T)
    (gap : T.Gap) (sector : T.GroundSector) (excited : T.ExcitedSector)
    (torus : T.BoundaryTwistTorus) : Prop :=
  sector = framework.selectedGroundSector ∧ excited = framework.selectedExcitedSector ∧
    torus = framework.twistParameterTorus ∧ ∀ theta phi,
      let data := framework.originalVelocitySpectralDataAt framework.selectedHamiltonian
        framework.selectedGroundState theta phi
      let ground := framework.groundStateIndexAt framework.selectedGroundState theta phi
      data.OccupiedGapAt (framework.groundFermiEnergyAt sector theta phi)
        (framework.gapRadiusValueAt gap theta phi) ∧
      data.occupied ground ∧ ∀ index, data.occupied index -> data.energy index = data.energy ground

def manyBodyKuboFormulaCalculated (framework : PaperFramework T)
    (hamiltonian : T.Hamiltonian) (state : T.GroundState) (response : T.HallResponse) : Prop :=
  framework.reducedPlanckConstantValue = framework.planckConstantValue / (2 * Real.pi) ∧
    0 < framework.reducedPlanckConstantValue ∧ 0 < framework.systemAreaValue ∧
    ∀ theta phi,
      let data := framework.originalVelocitySpectralDataAt hamiltonian state theta phi
      data.NonvacuousSpectralResponseAt
        (framework.groundFermiEnergyAt framework.selectedGroundSector theta phi)
        (framework.gapRadiusValueAt framework.selectedGap theta phi) ∧
      (framework.responseValueAt response theta phi : Complex) =
        data.response (framework.electricChargeValue ^ 2 * framework.reducedPlanckConstantValue /
          framework.systemAreaValue)

def GroundStateDifferentiableAt (framework : PaperFramework T)
    (hamiltonian : T.Hamiltonian) (state : T.GroundState) (theta phi : Real) : Prop :=
  framework.groundStateSectionAt state theta phi =
    (framework.transformedVelocitySpectralDataAt hamiltonian state theta phi).state
      (framework.groundStateIndexAt state theta phi) ∧
  DifferentiableAt Real (fun coordinate => framework.groundStateSectionAt state coordinate phi) theta ∧
  DifferentiableAt Real (framework.groundStateSectionAt state theta) phi

/-- The perturbative state-derivative calculation is an exact mathematical input, not the response. -/
def SpectralTwistReductionAt (framework : PaperFramework T)
    (hamiltonian : T.Hamiltonian) (state : T.GroundState) : Prop :=
  ∀ theta phi,
    let original := framework.originalVelocitySpectralDataAt hamiltonian state theta phi
    let transformed := framework.transformedVelocitySpectralDataAt hamiltonian state theta phi
    original.UnitarySpectralIdentificationAt transformed
      (framework.boundaryPhaseUnitaryAt hamiltonian state theta phi) ∧
    transformed.EigenSystemAt ∧ framework.GroundStateDifferentiableAt hamiltonian state theta phi ∧
    (transformed.scaleOperators framework.reducedPlanckConstantValue).spectralSum =
      (framework.systemAreaValue : Complex) * framework.twistCurvatureBracketValueAt state theta phi

def KuboFormulaConvertedToTwistDerivatives (framework : PaperFramework T)
    (hamiltonian : T.Hamiltonian) (state : T.GroundState) (torus : T.BoundaryTwistTorus)
    (response : T.HallResponse) : Prop :=
  torus = framework.twistParameterTorus ∧ ∀ theta phi,
    (framework.responseValueAt response theta phi : Complex) =
      ((framework.transformedVelocitySpectralDataAt hamiltonian state theta phi).scaleOperators
        framework.reducedPlanckConstantValue).response
          (framework.electricChargeValue ^ 2 /
            (framework.systemAreaValue * framework.reducedPlanckConstantValue))

def fixedTwistResponseEqualsGroundStateCurvature (framework : PaperFramework T)
    (response : T.HallResponse) (state : T.GroundState) (torus : T.BoundaryTwistTorus) : Prop :=
  torus = framework.twistParameterTorus ∧ ∀ theta phi,
    framework.GroundStateDifferentiableAt framework.selectedHamiltonian state theta phi ∧
    (framework.responseValueAt response theta phi : Complex) =
      Complex.I * ((framework.electricChargeValue ^ 2 /
        framework.reducedPlanckConstantValue : Real) : Complex) *
          framework.twistCurvatureBracketValueAt state theta phi

theorem spectral_reduction_derives_fixed_twist_formulas (framework : PaperFramework T)
    (Kubo : framework.manyBodyKuboFormulaCalculated framework.selectedHamiltonian
      framework.selectedGroundState framework.fixedTwistHallResponse)
    (reduction : framework.SpectralTwistReductionAt framework.selectedHamiltonian
      framework.selectedGroundState) :
    framework.KuboFormulaConvertedToTwistDerivatives framework.selectedHamiltonian
      framework.selectedGroundState framework.twistParameterTorus framework.fixedTwistHallResponse ∧
    framework.fixedTwistResponseEqualsGroundStateCurvature framework.fixedTwistHallResponse
      framework.selectedGroundState framework.twistParameterTorus := by
  have converted : framework.KuboFormulaConvertedToTwistDerivatives framework.selectedHamiltonian
      framework.selectedGroundState framework.twistParameterTorus framework.fixedTwistHallResponse := by
    refine ⟨rfl, fun theta phi => ?_⟩
    have identification := (reduction theta phi).1
    calc
      _ = _ := (Kubo.2.2.2 theta phi).2
      _ = _ := (SpectralHallResponse.SpectralData.unitary_identification_preserves_response
        _ _ _ identification _).symm
      _ = _ := (SpectralHallResponse.SpectralData.velocity_and_hamiltonian_derivative_normalizations_agree
        _ _ _ _ Kubo.2.2.1 Kubo.2.1).symm
  refine ⟨converted, rfl, fun theta phi => ⟨(reduction theta phi).2.2.1, ?_⟩⟩
  rw [converted.2 theta phi, SpectralHallResponse.SpectralData.response,
    (reduction theta phi).2.2.2]
  have areaNonzero : (framework.systemAreaValue : Complex) ≠ 0 := by
    exact_mod_cast ne_of_gt Kubo.2.2.1
  push_cast
  field_simp

/--
The value readout is tied to the selected response, ground state, integral,
integer witness, conductance unit, degeneracy degree, and fractional output
owned by this paper-local context.
-/
def HallTopologicalFormulaReadoutRepresentsSelectedPhysicsAt
    (framework : PaperFramework T) : Prop :=
  let readout := framework.hallTopologicalFormulaReadout
  readout.electricChargeValue = framework.electricChargeValue /\
    readout.planckConstantValue = framework.planckConstantValue /\
      readout.reducedPlanckConstantValue =
          framework.reducedPlanckConstantValue /\
        readout.systemAreaValue = framework.systemAreaValue /\
          readout.thetaLowerValue = framework.thetaLowerValue /\
            readout.thetaUpperValue = framework.thetaUpperValue /\
              readout.phiLowerValue = framework.phiLowerValue /\
                readout.phiUpperValue = framework.phiUpperValue /\
                  readout.extendedThetaLowerValue =
                      framework.extendedThetaLowerValue /\
                    readout.extendedThetaUpperValue =
                        framework.extendedThetaUpperValue /\
                      readout.extendedPhiLowerValue =
                          framework.extendedPhiLowerValue /\
                        readout.extendedPhiUpperValue =
                            framework.extendedPhiUpperValue /\
                          readout.fixedTwistResponseValueAt =
                              framework.responseValueAt
                                framework.fixedTwistHallResponse /\
                            readout.originalKuboSpectralSumValueAt =
                                framework.originalKuboSpectralSumValueAt
                                  framework.selectedHamiltonian
                                    framework.selectedGroundState /\
                              readout.transformedKuboSpectralSumValueAt =
                                  framework.transformedKuboSpectralSumValueAt
                                    framework.selectedHamiltonian
                                      framework.selectedGroundState /\
                                readout.twistCurvatureBracketValueAt =
                                    framework.twistCurvatureBracketValueAt
                                      framework.selectedGroundState /\
                                    readout.twistAveragedResponseValue =
                                        framework.twistAverageResponseValueAt
                                          framework.twistAveragedHallResponse /\
                                      readout.normalizedCurvatureIntegralValue =
                                          framework.curvatureIntegralValueAt
                                            framework.selectedCurvatureIntegral /\
                                        readout.integerInvariantValue =
                                            framework.integerInvariantValueAt
                                              framework.selectedIntegerInvariant /\
                                          readout.conductanceUnitValue =
                                              framework.conductanceUnitValueAt
                                                framework.selectedConductanceUnit /\
                                            readout.degeneracyDegreeValue =
                                                framework.degeneracyDegreeValueAt
                                                  framework.selectedDegeneracyDegree /\
                                              readout.fillingDenominatorValue =
                                                  framework.fillingDenominatorValueAt
                                                    framework.selectedFillingFraction /\
                                                readout.degenerateGroundStateIndexSet =
                                                    framework.degenerateGroundStateIndexSetAt
                                                      framework.selectedGroundSector /\
                                                  readout.degenerateTwistCurvatureBracketValueAt =
                                                      framework.degenerateTwistCurvatureBracketValueAt
                                                        framework.selectedGroundSector /\
                                                    readout.degenerateNormalizedCurvatureTermValueAt =
                                                        framework.degenerateNormalizedCurvatureTermValueAt
                                                          framework.selectedGroundSector /\
                                                      readout.degenerateNormalizedCurvatureSumValue =
                                                          framework.degenerateNormalizedCurvatureSumValueAt
                                                            framework.selectedGroundSector /\
                                                        readout.extendedZoneTwistCurvatureBracketValueAt =
                                                            framework.extendedZoneTwistCurvatureBracketValueAt
                                                              framework.selectedGroundSector /\
                                                          readout.extendedZoneNormalizedCurvatureIntegralValue =
                                                              framework.extendedZoneNormalizedCurvatureIntegralValueAt
                                                                framework.selectedGroundSector /\
                                                            readout.fractionalResponseValue =
                                                              framework.fractionalResponseValueAt
                                                                framework.selectedFractionalResponse

def SelectedKuboFormulaPackageAt
    (framework : PaperFramework T) : Prop :=
  framework.HallTopologicalFormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.hallTopologicalFormulaReadout.KuboSourceFormulaAt

def SelectedAveragingFormulaPackageAt
    (framework : PaperFramework T) : Prop :=
  framework.HallTopologicalFormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.hallTopologicalFormulaReadout.AveragingSourceFormulaAt

def SelectedIntegerFormulaPackageAt
    (framework : PaperFramework T) : Prop :=
  framework.HallTopologicalFormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.hallTopologicalFormulaReadout.IntegerSourceFormulaAt

def SelectedFractionalFormulaPackageAt
    (framework : PaperFramework T) : Prop :=
  framework.HallTopologicalFormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.hallTopologicalFormulaReadout.FractionalSourceFormulaAt

def SelectedParentStateFormulaPackageAt
    (framework : PaperFramework T) : Prop :=
  framework.HallTopologicalFormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.hallTopologicalFormulaReadout.ParentStateSourceFormulaAt

def TwistedBoundarySetup (framework : PaperFramework T) : Prop :=
  framework.descriptionValidAt
      framework.selectedDescription framework.selectedThermodynamicRegime /\
    framework.descriptionModelsSystem
      framework.selectedDescription framework.selectedSystem
        framework.selectedThermodynamicRegime /\
    framework.twoDimensionalManyBodyElectronSystem framework.selectedSystem /\
    framework.HamiltonianGovernsSystem
      framework.selectedHamiltonian framework.selectedSystem /\
    framework.perpendicularMagneticFieldApplied
      framework.selectedMagneticField framework.selectedSystem /\
    framework.substratePotentialMayBeNonperiodic
      framework.selectedPotential framework.selectedSystem /\
    framework.manyBodyInteractionIncluded
      framework.selectedInteraction framework.selectedHamiltonian /\
    framework.substrateDisorderIncluded
      framework.selectedDisorder framework.selectedPotential /\
    framework.bulkGeometrySelected
      framework.selectedBulkGeometry framework.selectedSystem /\
    framework.edgeCurrentExcludedFromBulkCalculation
      framework.selectedBulkGeometry /\
    framework.gaugeCovariantTwistedBoundaryConditions
      framework.selectedSystem framework.twistParameterTorus /\
    framework.twistParameterSpaceIsClosedTwoCycle
      framework.twistParameterTorus /\
    framework.transformedHamiltonianDependsOnTwists
      framework.selectedHamiltonian framework.twistParameterTorus /\
    framework.velocityOperatorsAreTwistDerivatives
      framework.selectedHamiltonian framework.twistParameterTorus /\
    framework.selectedGroundStateSpansGroundSector
      framework.selectedGroundState framework.selectedGroundSector /\
    framework.groundStateNondegenerateForEveryTwist
      framework.selectedGroundSector framework.twistParameterTorus /\
    framework.groundSectorSeparatedByFiniteGapForEveryTwist
      framework.selectedGap framework.selectedGroundSector
        framework.selectedExcitedSector framework.twistParameterTorus /\
    framework.fixedTwistBulkHallResponseSelected
      framework.fixedTwistHallResponse framework.selectedSystem
        framework.selectedThermodynamicRegime /\
    framework.weakFieldZeroTemperatureRegime
      framework.selectedSystem framework.selectedThermodynamicRegime

def KuboTwistCalculation (framework : PaperFramework T) : Prop :=
  framework.TwistedBoundarySetup ->
    framework.manyBodyKuboFormulaCalculated
        framework.selectedHamiltonian framework.selectedGroundState
          framework.fixedTwistHallResponse /\
      framework.SpectralTwistReductionAt
        framework.selectedHamiltonian framework.selectedGroundState /\
      framework.HallTopologicalFormulaReadoutRepresentsSelectedPhysicsAt /\
      framework.hallTopologicalFormulaReadout.FormulaDomainAt

def KuboTwistResult (framework : PaperFramework T) : Prop :=
  framework.TwistedBoundarySetup /\
    framework.manyBodyKuboFormulaCalculated
      framework.selectedHamiltonian framework.selectedGroundState
        framework.fixedTwistHallResponse /\
    framework.KuboFormulaConvertedToTwistDerivatives
      framework.selectedHamiltonian framework.selectedGroundState
        framework.twistParameterTorus framework.fixedTwistHallResponse /\
    framework.fixedTwistResponseEqualsGroundStateCurvature
      framework.fixedTwistHallResponse framework.selectedGroundState
        framework.twistParameterTorus /\
    framework.SelectedKuboFormulaPackageAt

theorem Kubo_calculation_retains_printed_formula_package
    (framework : PaperFramework T)
    (setup : framework.TwistedBoundarySetup)
    (calculation : framework.KuboTwistCalculation) :
    framework.SelectedKuboFormulaPackageAt := by
  rcases calculation setup with ⟨Kubo, reduction, represents, domain⟩
  have formulas := framework.spectral_reduction_derives_fixed_twist_formulas Kubo reduction
  refine ⟨represents, domain, ?_, ?_, ?_⟩
  all_goals
    rcases represents with ⟨charge, _planck, hbar, area, _, _, _, _, _, _, _, _,
      response, original, transformed, bracket, _⟩
    intro theta phi
  · simpa only [charge, hbar, area, response, original, originalKuboSpectralSumValueAt,
      SpectralHallResponse.SpectralData.response] using (Kubo.2.2.2 theta phi).2
  · simpa only [charge, hbar, area, response, transformed, transformedKuboSpectralSumValueAt,
      SpectralHallResponse.SpectralData.response] using formulas.1.2 theta phi
  · simpa only [charge, hbar, response, bracket] using (formulas.2.2 theta phi).2

theorem many_body_Kubo_formula_yields_twist_curvature_response
    (framework : PaperFramework T)
    (setup : framework.TwistedBoundarySetup)
    (calculation : framework.KuboTwistCalculation)
    (formulaPackage : framework.SelectedKuboFormulaPackageAt) :
    framework.KuboTwistResult := by
  rcases calculation setup with
    ⟨Kubo, reduction, _⟩
  have formulas := framework.spectral_reduction_derives_fixed_twist_formulas Kubo reduction
  exact ⟨setup, Kubo, formulas.1, formulas.2, formulaPackage⟩

theorem kubo_result_has_nonvacuous_many_body_spectral_response
    (framework : PaperFramework T) (result : framework.KuboTwistResult) (theta phi : Real) :
    (framework.originalVelocitySpectralDataAt framework.selectedHamiltonian
      framework.selectedGroundState theta phi).NonvacuousSpectralResponseAt
        (framework.groundFermiEnergyAt framework.selectedGroundSector theta phi)
        (framework.gapRadiusValueAt framework.selectedGap theta phi) :=
  (result.2.1.2.2.2 theta phi).1

theorem kubo_result_has_a_single_ground_state_at_each_twist
    (framework : PaperFramework T) (result : framework.KuboTwistResult) (theta phi : Real) :
    ∀ index,
      (framework.originalVelocitySpectralDataAt framework.selectedHamiltonian
        framework.selectedGroundState theta phi).occupied index ↔
          index = framework.groundStateIndexAt framework.selectedGroundState theta phi := by
  rcases result.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, nondegenerate, _, _, _⟩
  exact nondegenerate.2.2 theta phi

theorem kubo_result_retains_coherent_twist_hamiltonian
    (framework : PaperFramework T) (result : framework.KuboTwistResult) (theta phi : Real) :
    framework.ShiftedHamiltonianCoherenceAt framework.selectedHamiltonian
      framework.selectedGroundState theta phi := by
  rcases result.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, derivatives, _, _, _, _, _⟩
  exact (derivatives.2.2.2.2 theta phi).1

def ThermodynamicAveragingSetup (framework : PaperFramework T) : Prop :=
  framework.noLongRangeGroundStateCorrelations
      framework.selectedGroundState framework.selectedSystem /\
    framework.thermodynamicLimitTaken
      framework.selectedSystem framework.selectedThermodynamicRegime

def BoundaryInsensitivityCalculation (framework : PaperFramework T) : Prop :=
  framework.KuboTwistResult ->
    framework.ThermodynamicAveragingSetup ->
      framework.boundarySensitivityExponentiallySmallInBulk
          framework.fixedTwistHallResponse framework.twistParameterTorus
            framework.selectedThermodynamicRegime /\
        framework.fixedTwistResponseEqualsTwistAverageInLimit
          framework.fixedTwistHallResponse framework.twistAveragedHallResponse
            framework.selectedThermodynamicRegime /\
        framework.twistAverageEqualsCurvatureIntegral
          framework.twistAveragedHallResponse framework.selectedGroundSector
            framework.twistParameterTorus framework.selectedCurvatureIntegral /\
        framework.HallTopologicalFormulaReadoutRepresentsSelectedPhysicsAt /\
        framework.hallTopologicalFormulaReadout.ConductanceUnitAt /\
        framework.hallTopologicalFormulaReadout.TwistAveragingInputAt

def ThermodynamicAveragingResult (framework : PaperFramework T) : Prop :=
  framework.KuboTwistResult /\
    framework.ThermodynamicAveragingSetup /\
    framework.boundarySensitivityExponentiallySmallInBulk
      framework.fixedTwistHallResponse framework.twistParameterTorus
        framework.selectedThermodynamicRegime /\
    framework.fixedTwistResponseEqualsTwistAverageInLimit
      framework.fixedTwistHallResponse framework.twistAveragedHallResponse
        framework.selectedThermodynamicRegime /\
    framework.twistAverageEqualsCurvatureIntegral
      framework.twistAveragedHallResponse framework.selectedGroundSector
        framework.twistParameterTorus framework.selectedCurvatureIntegral /\
    framework.SelectedAveragingFormulaPackageAt

theorem averaging_result_retains_integrable_oriented_curvature
    (framework : PaperFramework T) (result : framework.ThermodynamicAveragingResult) :
    TwistCurvatureResponse.TorusIntegrableAt
      framework.hallTopologicalFormulaReadout.twistCurvatureBracketValueAt ∧
    framework.hallTopologicalFormulaReadout.NormalizedTwistCurvatureIntegralAt := by
  have package := result.2.2.2.2.2
  have equation := package.2.2
  exact ⟨equation.2.2.2, equation.2.2.1⟩

theorem boundary_insensitivity_calculation_retains_printed_formula_package
    (framework : PaperFramework T)
    (Kubo : framework.KuboTwistResult)
    (setup : framework.ThermodynamicAveragingSetup)
    (calculation : framework.BoundaryInsensitivityCalculation) :
    framework.SelectedAveragingFormulaPackageAt := by
  rcases calculation Kubo setup with ⟨_boundary, _insensitive, _curvature, represents, unit, averaging⟩
  have source := Kubo.2.2.2.2
  exact ⟨represents, averaging.1,
    framework.hallTopologicalFormulaReadout.fixed_twist_curvature_and_actual_average_derive_equation_two_nine
      source.2.1 source.2.2.2.2 unit averaging⟩

theorem short_range_correlations_and_thermodynamic_limit_justify_twist_average
    (framework : PaperFramework T)
    (Kubo : framework.KuboTwistResult)
    (setup : framework.ThermodynamicAveragingSetup)
    (calculation : framework.BoundaryInsensitivityCalculation)
    (formulaPackage : framework.SelectedAveragingFormulaPackageAt) :
    framework.ThermodynamicAveragingResult := by
  rcases calculation Kubo setup with
    ⟨boundary, average, integral, _⟩
  exact ⟨Kubo, setup, boundary, average, integral, formulaPackage⟩

def IntegerQuantizationSetup (framework : PaperFramework T) : Prop :=
  framework.groundStateReturnsUpToPhaseAroundTwistCycles
    framework.selectedGroundState framework.twistParameterTorus

def IntegerTopologicalCalculation (framework : PaperFramework T) : Prop :=
  framework.ThermodynamicAveragingResult ->
    framework.IntegerQuantizationSetup ->
      framework.curvatureIntegralIsFirstChernClass
          framework.selectedCurvatureIntegral framework.selectedGroundSector
            framework.twistParameterTorus /\
        framework.firstChernClassIsIntegerInvariant
          framework.selectedCurvatureIntegral framework.selectedIntegerInvariant /\
        framework.integerResponseNormalizationCalculated
          framework.twistAveragedHallResponse framework.selectedIntegerInvariant
            framework.selectedConductanceUnit /\
        framework.SelectedIntegerFormulaPackageAt

def IntegerQuantizedBulkHallResult (framework : PaperFramework T) : Prop :=
  framework.ThermodynamicAveragingResult /\
    framework.IntegerQuantizationSetup /\
    framework.curvatureIntegralIsFirstChernClass
      framework.selectedCurvatureIntegral framework.selectedGroundSector
        framework.twistParameterTorus /\
    framework.firstChernClassIsIntegerInvariant
      framework.selectedCurvatureIntegral framework.selectedIntegerInvariant /\
    framework.integerResponseNormalizationCalculated
      framework.twistAveragedHallResponse framework.selectedIntegerInvariant
        framework.selectedConductanceUnit /\
    framework.SelectedIntegerFormulaPackageAt

theorem integer_calculation_retains_printed_formula_package
    (framework : PaperFramework T)
    (averaging : framework.ThermodynamicAveragingResult)
    (setup : framework.IntegerQuantizationSetup)
    (calculation : framework.IntegerTopologicalCalculation) :
    framework.SelectedIntegerFormulaPackageAt := by
  exact (calculation averaging setup).2.2.2

theorem nondegenerate_gapped_ground_state_yields_integer_bulk_Hall_response
    (framework : PaperFramework T)
    (averaging : framework.ThermodynamicAveragingResult)
    (setup : framework.IntegerQuantizationSetup)
    (calculation : framework.IntegerTopologicalCalculation)
    (formulaPackage : framework.SelectedIntegerFormulaPackageAt) :
    framework.IntegerQuantizedBulkHallResult := by
  rcases calculation averaging setup with
    ⟨Chern, integer, normalization, _⟩
  exact ⟨averaging, setup, Chern, integer, normalization, formulaPackage⟩

def DeformationStabilitySetup (framework : PaperFramework T) : Prop :=
  framework.deformationVariesPotentialsContinuously
      framework.selectedPotentialDeformation framework.selectedPotential
        framework.selectedInteraction framework.selectedDisorder /\
    framework.finiteGapRemainsOpenAlongDeformation
      framework.selectedPotentialDeformation framework.selectedGap
        framework.selectedGroundSector

def DeformationStabilityCalculation (framework : PaperFramework T) : Prop :=
  framework.IntegerQuantizedBulkHallResult ->
    framework.DeformationStabilitySetup ->
      framework.ChernInvariantStableAlongGapPreservingDeformation
          framework.selectedPotentialDeformation
            framework.selectedIntegerInvariant /\
        framework.integerHallResponseStableAlongDeformation
          framework.selectedPotentialDeformation
            framework.twistAveragedHallResponse /\
        framework.gapMayBeMagneticPeriodicOrInteractionGenerated
          framework.selectedGap framework.selectedMagneticField
            framework.selectedPotential framework.selectedInteraction

def DeformationStabilityResult (framework : PaperFramework T) : Prop :=
  framework.IntegerQuantizedBulkHallResult /\
    framework.DeformationStabilitySetup /\
    framework.ChernInvariantStableAlongGapPreservingDeformation
      framework.selectedPotentialDeformation framework.selectedIntegerInvariant /\
    framework.integerHallResponseStableAlongDeformation
      framework.selectedPotentialDeformation framework.twistAveragedHallResponse /\
    framework.gapMayBeMagneticPeriodicOrInteractionGenerated
      framework.selectedGap framework.selectedMagneticField
        framework.selectedPotential framework.selectedInteraction

theorem open_gap_preserves_the_integer_topological_response
    (framework : PaperFramework T)
    (integerResult : framework.IntegerQuantizedBulkHallResult)
    (setup : framework.DeformationStabilitySetup)
    (calculation : framework.DeformationStabilityCalculation) :
    framework.DeformationStabilityResult :=
  ⟨integerResult, setup, calculation integerResult setup⟩

def FractionalDegenerateSetup (framework : PaperFramework T) : Prop :=
  framework.descriptionValidAt
      framework.selectedDescription framework.selectedThermodynamicRegime /\
    framework.descriptionModelsSystem
      framework.selectedDescription framework.selectedSystem
        framework.selectedThermodynamicRegime /\
    framework.twoDimensionalManyBodyElectronSystem framework.selectedSystem /\
    framework.HamiltonianGovernsSystem
      framework.selectedHamiltonian framework.selectedSystem /\
    framework.perpendicularMagneticFieldApplied
      framework.selectedMagneticField framework.selectedSystem /\
    framework.substratePotentialMayBeNonperiodic
      framework.selectedPotential framework.selectedSystem /\
    framework.manyBodyInteractionIncluded
      framework.selectedInteraction framework.selectedHamiltonian /\
    framework.substrateDisorderIncluded
      framework.selectedDisorder framework.selectedPotential /\
    framework.bulkGeometrySelected
      framework.selectedBulkGeometry framework.selectedSystem /\
    framework.edgeCurrentExcludedFromBulkCalculation
      framework.selectedBulkGeometry /\
    framework.gaugeCovariantTwistedBoundaryConditions
      framework.selectedSystem framework.twistParameterTorus /\
    framework.twistParameterSpaceIsClosedTwoCycle
      framework.twistParameterTorus /\
    framework.transformedHamiltonianDependsOnTwists
      framework.selectedHamiltonian framework.twistParameterTorus /\
    framework.velocityOperatorsAreTwistDerivatives
      framework.selectedHamiltonian framework.twistParameterTorus /\
    framework.groundSectorSeparatedByFiniteGapForEveryTwist
      framework.selectedGap framework.selectedGroundSector
        framework.selectedExcitedSector framework.twistParameterTorus /\
    framework.fixedTwistBulkHallResponseSelected
      framework.fixedTwistHallResponse framework.selectedSystem
        framework.selectedThermodynamicRegime /\
    framework.weakFieldZeroTemperatureRegime
      framework.selectedSystem framework.selectedThermodynamicRegime /\
    framework.noLongRangeGroundStateCorrelations
      framework.selectedGroundState framework.selectedSystem /\
    framework.thermodynamicLimitTaken
      framework.selectedSystem framework.selectedThermodynamicRegime /\
    framework.groundSectorHasFiniteDegeneracy
      framework.selectedGroundSector framework.selectedDegeneracyDegree /\
    framework.degenerateGroundStatesMacroscopicallySeparated
      framework.selectedGroundSector

def FractionalDegenerateCalculation (framework : PaperFramework T) : Prop :=
  framework.FractionalDegenerateSetup ->
    framework.boundarySensitivityExponentiallySmallInBulk
        framework.fixedTwistHallResponse framework.twistParameterTorus
          framework.selectedThermodynamicRegime /\
      framework.fixedTwistResponseEqualsTwistAverageInLimit
        framework.fixedTwistHallResponse framework.twistAveragedHallResponse
          framework.selectedThermodynamicRegime /\
      framework.twistAverageEqualsCurvatureIntegral
        framework.twistAveragedHallResponse framework.selectedGroundSector
          framework.twistParameterTorus framework.selectedCurvatureIntegral /\
      framework.sumOfDegenerateCurvatureIntegralsIsTopological
        framework.selectedGroundSector framework.twistParameterTorus
          framework.selectedIntegerInvariant /\
      framework.degenerateAverageNormalizationCalculated
        framework.selectedIntegerInvariant framework.selectedDegeneracyDegree
          framework.selectedConductanceUnit framework.selectedFractionalResponse /\
      framework.fractionalResponseRequiresDegeneracyInThisRoute
        framework.selectedFractionalResponse framework.selectedGroundSector /\
      framework.discreteSymmetryBreakingRequiredInThisRoute
        framework.selectedGroundSector /\
      framework.interactionGeneratedGapRequiredInThisRoute
        framework.selectedGap framework.selectedInteraction /\
      framework.SelectedFractionalFormulaPackageAt

def ConditionalFractionalTopologicalResult
    (framework : PaperFramework T) : Prop :=
  framework.FractionalDegenerateSetup /\
    framework.boundarySensitivityExponentiallySmallInBulk
      framework.fixedTwistHallResponse framework.twistParameterTorus
        framework.selectedThermodynamicRegime /\
    framework.fixedTwistResponseEqualsTwistAverageInLimit
      framework.fixedTwistHallResponse framework.twistAveragedHallResponse
        framework.selectedThermodynamicRegime /\
    framework.twistAverageEqualsCurvatureIntegral
      framework.twistAveragedHallResponse framework.selectedGroundSector
        framework.twistParameterTorus framework.selectedCurvatureIntegral /\
    framework.sumOfDegenerateCurvatureIntegralsIsTopological
      framework.selectedGroundSector framework.twistParameterTorus
        framework.selectedIntegerInvariant /\
    framework.degenerateAverageNormalizationCalculated
      framework.selectedIntegerInvariant framework.selectedDegeneracyDegree
        framework.selectedConductanceUnit framework.selectedFractionalResponse /\
    framework.fractionalResponseRequiresDegeneracyInThisRoute
      framework.selectedFractionalResponse framework.selectedGroundSector /\
    framework.discreteSymmetryBreakingRequiredInThisRoute
      framework.selectedGroundSector /\
    framework.interactionGeneratedGapRequiredInThisRoute
      framework.selectedGap framework.selectedInteraction /\
    framework.SelectedFractionalFormulaPackageAt

theorem fractional_calculation_retains_printed_formula_package
    (framework : PaperFramework T)
    (setup : framework.FractionalDegenerateSetup)
    (calculation : framework.FractionalDegenerateCalculation) :
    framework.SelectedFractionalFormulaPackageAt := by
  exact (calculation setup).2.2.2.2.2.2.2.2

theorem degenerate_ground_space_gives_a_conditional_fractional_invariant_route
    (framework : PaperFramework T)
    (setup : framework.FractionalDegenerateSetup)
    (calculation : framework.FractionalDegenerateCalculation)
    (formulaPackage : framework.SelectedFractionalFormulaPackageAt) :
    framework.ConditionalFractionalTopologicalResult := by
  rcases calculation setup with
    ⟨boundary, average, integral, topologicalSum, normalization,
      requiresDegeneracy, symmetryBreaking, interactionGap, _⟩
  exact
    ⟨setup, boundary, average, integral, topologicalSum, normalization,
      requiresDegeneracy, symmetryBreaking, interactionGap, formulaPackage⟩

def ParentStateSetup (framework : PaperFramework T) : Prop :=
  framework.parentStatesConstructedAtFractionalFilling
    framework.selectedParentStates framework.selectedFillingFraction
      framework.twistParameterTorus

def ParentStateCalculation (framework : PaperFramework T) : Prop :=
  framework.ConditionalFractionalTopologicalResult ->
    framework.ParentStateSetup ->
      framework.parentStatesBelongToDistinctMagneticTranslationSectors
          framework.selectedParentStates /\
        framework.adiabaticInteractionSwitchingProposed
          framework.selectedParentStates framework.selectedInteraction
            framework.selectedGroundSector /\
        framework.parentStateCountingPredictsDegeneracy
          framework.selectedParentStates framework.selectedDegeneracyDegree /\
        framework.parentStateScenarioPredictsSymmetryBreaking
          framework.selectedParentStates framework.selectedGroundSector /\
        framework.SelectedParentStateFormulaPackageAt

def ParentStateScenarioAssessment (framework : PaperFramework T) : Prop :=
  framework.ConditionalFractionalTopologicalResult /\
    framework.ParentStateSetup /\
    framework.parentStatesBelongToDistinctMagneticTranslationSectors
      framework.selectedParentStates /\
    framework.adiabaticInteractionSwitchingProposed
      framework.selectedParentStates framework.selectedInteraction
        framework.selectedGroundSector /\
    framework.parentStateCountingPredictsDegeneracy
      framework.selectedParentStates framework.selectedDegeneracyDegree /\
    framework.parentStateScenarioPredictsSymmetryBreaking
      framework.selectedParentStates framework.selectedGroundSector /\
    framework.SelectedParentStateFormulaPackageAt /\
    framework.authorsDoNotClaimRigorousProofOfParentStateScenario
      framework.selectedParentStates /\
    framework.evenDenominatorAndGeometryQuestionsRemainOpen
      framework.selectedFillingFraction

theorem parent_state_calculation_retains_printed_formula_package
    (framework : PaperFramework T)
    (fractional : framework.ConditionalFractionalTopologicalResult)
    (setup : framework.ParentStateSetup)
    (calculation : framework.ParentStateCalculation) :
    framework.SelectedParentStateFormulaPackageAt := by
  exact (calculation fractional setup).2.2.2.2

theorem parent_state_counting_remains_a_nonrigorous_fractional_scenario
    (framework : PaperFramework T)
    (fractional : framework.ConditionalFractionalTopologicalResult)
    (setup : framework.ParentStateSetup)
    (calculation : framework.ParentStateCalculation)
    (formulaPackage : framework.SelectedParentStateFormulaPackageAt)
    (notRigorous :
      framework.authorsDoNotClaimRigorousProofOfParentStateScenario
        framework.selectedParentStates)
    (openQuestions :
      framework.evenDenominatorAndGeometryQuestionsRemainOpen
        framework.selectedFillingFraction) :
    framework.ParentStateScenarioAssessment := by
  rcases calculation fractional setup with
    ⟨translationSectors, switching, counting, symmetryBreaking, _⟩
  exact
    ⟨fractional, setup, translationSectors, switching, counting,
      symmetryBreaking, formulaPackage, notRigorous, openQuestions⟩

def BulkTransportScopeCalculation (framework : PaperFramework T) : Prop :=
  framework.IntegerQuantizedBulkHallResult ->
    framework.twistCycleRepresentsAdiabaticFluxInsertion
        framework.selectedTransportCycle framework.twistParameterTorus /\
      framework.twistAveragedResponseEqualsTransportedChargePerCycle
        framework.twistAveragedHallResponse framework.selectedTransportCycle /\
      framework.LaughlinArgumentUsesAdditionalApproximation
        framework.selectedTransportCycle /\
      framework.bulkResultDoesNotCalculateEdgeCurrents
        framework.selectedBulkGeometry /\
      framework.mobilityGapExtensionAsserted
        framework.selectedGap framework.selectedDisorder

def BulkTransportScopeResult (framework : PaperFramework T) : Prop :=
  framework.IntegerQuantizedBulkHallResult /\
    framework.twistCycleRepresentsAdiabaticFluxInsertion
      framework.selectedTransportCycle framework.twistParameterTorus /\
    framework.twistAveragedResponseEqualsTransportedChargePerCycle
      framework.twistAveragedHallResponse framework.selectedTransportCycle /\
    framework.LaughlinArgumentUsesAdditionalApproximation
      framework.selectedTransportCycle /\
    framework.bulkResultDoesNotCalculateEdgeCurrents
      framework.selectedBulkGeometry /\
    framework.mobilityGapExtensionAsserted
      framework.selectedGap framework.selectedDisorder

theorem transport_interpretation_retains_bulk_edge_and_approximation_scope
    (framework : PaperFramework T)
    (integerResult : framework.IntegerQuantizedBulkHallResult)
    (calculation : framework.BulkTransportScopeCalculation) :
    framework.BulkTransportScopeResult :=
  ⟨integerResult, calculation integerResult⟩

def CompleteScopedResult (framework : PaperFramework T) : Prop :=
  framework.KuboTwistResult /\
    framework.ThermodynamicAveragingResult /\
    framework.IntegerQuantizedBulkHallResult /\
    framework.DeformationStabilityResult /\
    framework.ConditionalFractionalTopologicalResult /\
    framework.ParentStateScenarioAssessment /\
    framework.BulkTransportScopeResult

theorem independent_routes_establish_complete_scoped_result
    (framework : PaperFramework T)
    (kubo : framework.KuboTwistResult)
    (averaging : framework.ThermodynamicAveragingResult)
    (integerResult : framework.IntegerQuantizedBulkHallResult)
    (stability : framework.DeformationStabilityResult)
    (fractional : framework.ConditionalFractionalTopologicalResult)
    (parentState : framework.ParentStateScenarioAssessment)
    (scope : framework.BulkTransportScopeResult) :
    framework.CompleteScopedResult :=
  ⟨kubo, averaging, integerResult, stability, fractional, parentState, scope⟩

/--
Raw paper-local contracts realizing NTW's many-body source token. The
fixed-twist Kubo calculation precedes thermodynamic boundary insensitivity
and twist averaging; only then does the first-Chern calculation supply
integrality and response normalization.
-/
def NTWTopologicalTransverseResponseDerivationObtains
    (framework : PaperFramework T) :
    NTWTopologicalTransverseResponseDerivation -> Prop
  | .manyBodyKuboTwistAverageFirstChernAndNormalization =>
      framework.TwistedBoundarySetup /\
        framework.KuboTwistCalculation /\
          framework.ThermodynamicAveragingSetup /\
            framework.BoundaryInsensitivityCalculation /\
              framework.IntegerQuantizationSetup /\
                framework.IntegerTopologicalCalculation

def toTopologicalTransverseResponseContext
    (framework : PaperFramework T) :
    TopologicalTransverseResponseContext
      T.Description T.ManyBodySystem T.BoundaryTwistTorus T.GroundSector
        T.TwistAverageResponse T.CurvatureIntegral T.IntegerInvariant
          T.ConductanceUnit T.ThermodynamicRegime T.Deformation where
  selectedDescription := framework.selectedDescription
  selectedSystem := framework.selectedSystem
  selectedParameterSpace := framework.twistParameterTorus
  selectedSector := framework.selectedGroundSector
  selectedResponse := framework.twistAveragedHallResponse
  selectedCurvatureIntegral := framework.selectedCurvatureIntegral
  selectedIntegerInvariant := framework.selectedIntegerInvariant
  selectedResponseUnit := framework.selectedConductanceUnit
  selectedRegime := framework.selectedThermodynamicRegime
  validity := { validAt := framework.descriptionValidAt }
  descriptionModelsSystem := framework.descriptionModelsSystem
  twoParameterFamilyDefinedFor := fun _ system twists regime =>
    framework.gaugeCovariantTwistedBoundaryConditions system twists /\
      framework.descriptionValidAt framework.selectedDescription regime
  parameterSpaceIsClosedTwoCycle :=
    framework.twistParameterSpaceIsClosedTwoCycle
  sectorSelectedOver := fun sector _ _ _ =>
    framework.selectedGroundStateSpansGroundSector
      framework.selectedGroundState sector
  sectorSeparatedByGapThroughout := fun sector _ twists _ =>
    framework.groundSectorSeparatedByFiniteGapForEveryTwist
      framework.selectedGap sector framework.selectedExcitedSector twists
  transverseResponseSelectedAt := fun response system regime =>
    response = framework.twistAveragedHallResponse /\
      framework.fixedTwistBulkHallResponseSelected
        framework.fixedTwistHallResponse system regime
  linearResponseRegimeAt := framework.weakFieldZeroTemperatureRegime
  responseCurvatureIdentityCalculated := fun _ twists sector response integral
      regime =>
    response = framework.twistAveragedHallResponse /\
      framework.fixedTwistResponseEqualsTwistAverageInLimit
        framework.fixedTwistHallResponse response regime /\
      framework.twistAverageEqualsCurvatureIntegral
        response sector twists integral
  curvatureIntegralIsIntegerInvariantCalculated :=
    fun _ _ integral invariant =>
      framework.firstChernClassIsIntegerInvariant integral invariant
  integerInvariantNormalizesResponseCalculated :=
    fun response invariant unit _ =>
      framework.integerResponseNormalizationCalculated response invariant unit
  deformationConnectsSelectedDescriptions := fun deformation _ _ =>
    framework.deformationVariesPotentialsContinuously deformation
      framework.selectedPotential framework.selectedInteraction
        framework.selectedDisorder
  gapRemainsOpenAlong := fun deformation sector _ _ =>
    framework.finiteGapRemainsOpenAlongDeformation
      deformation framework.selectedGap sector
  integerResponseStableAlongGapPreservingDeformation :=
    fun deformation response _ _ _ =>
      framework.integerHallResponseStableAlongDeformation
        deformation response

/-- The exact shared model selected by the thermodynamic twist calculation. -/
def sharedTopologicalResponseModel
    (framework : PaperFramework T) :
    TopologicalTransverseResponseModel
      T.Description T.ManyBodySystem T.BoundaryTwistTorus T.GroundSector
        T.TwistAverageResponse T.CurvatureIntegral T.IntegerInvariant
          T.ConductanceUnit T.ThermodynamicRegime :=
  framework.toTopologicalTransverseResponseContext.selectedModel

theorem topological_response_model_retains_paper_semantics
    (framework : PaperFramework T) :
    framework.toTopologicalTransverseResponseContext
      |>.SelectedTopologicalTransverseResponseSemanticsAt
        framework.sharedTopologicalResponseModel :=
  rfl

/--
The selected twisted-boundary gapped family and linear-response regime before
boundary insensitivity, curvature integration, integrality, or normalization
is used.
-/
def SharedTopologicalResponseSetup
    (framework : PaperFramework T) : Prop :=
  framework.toTopologicalTransverseResponseContext
    |>.SelectedGappedTwoParameterFamilyAt
      framework.selectedDescription framework.selectedSystem
        framework.twistParameterTorus framework.selectedGroundSector
          framework.twistAveragedHallResponse
            framework.selectedThermodynamicRegime

theorem twisted_boundary_inputs_select_shared_topological_response_setup
    (framework : PaperFramework T)
    (setup : framework.TwistedBoundarySetup) :
    framework.SharedTopologicalResponseSetup := by
  rcases setup with
    ⟨valid, models, _twoDimensional, _Hamiltonian, _field, _potential,
      _interaction, _disorder, _geometry, _noEdge, twists, closedTwists,
      _transformed, _velocity, spans, _nondegenerate, gap, responseSelected,
      weakRegime⟩
  exact
    ⟨valid, models, ⟨twists, valid⟩, closedTwists, spans, gap,
      ⟨rfl, responseSelected⟩, weakRegime⟩

def toTopologicalTransverseResponseInterpretation
    (framework : PaperFramework T) :
    TopologicalTransverseResponseInterpretation
      NTWTheory NTWWorld T.Description T.ManyBodySystem T.BoundaryTwistTorus
        T.GroundSector T.TwistAverageResponse T.CurvatureIntegral
          T.IntegerInvariant T.ConductanceUnit T.ThermodynamicRegime where
  theoryUsesTopologicalResponseModel := fun theory model =>
    framework.theoryUsesTopologicalResponseModelAt theory
      model.description model.system model.parameterSpace model.sector
        model.response model.curvatureIntegral model.integerInvariant
          model.responseUnit model.regime
  topologicalResponseModelRepresentsWorld := fun model world =>
    framework.topologicalResponseModelRepresentsWorldAt
      model.description model.system model.parameterSpace model.sector
        model.response model.curvatureIntegral model.integerInvariant
          model.responseUnit model.regime world
  theoryClaim := fun theory model claim =>
    framework.theoryAcceptsTopologicalResponseClaimAt theory
      model.description model.system model.parameterSpace model.sector
        model.response model.curvatureIntegral model.integerInvariant
          model.responseUnit model.regime claim
  physicalClaim := fun world model claim =>
    framework.worldRealizesTopologicalResponseClaimAt world
      model.description model.system model.parameterSpace model.sector
        model.response model.curvatureIntegral model.integerInvariant
          model.responseUnit model.regime claim

theorem integer_result_establishes_shared_topological_response
    (framework : PaperFramework T)
    (result : framework.IntegerQuantizedBulkHallResult) :
    framework.toTopologicalTransverseResponseContext
      |>.EstablishedTopologicalTransverseResponseAt
        framework.selectedDescription framework.selectedSystem
          framework.twistParameterTorus framework.selectedGroundSector
            framework.twistAveragedHallResponse
              framework.selectedCurvatureIntegral
                framework.selectedIntegerInvariant
                  framework.selectedConductanceUnit
                    framework.selectedThermodynamicRegime := by
  rcases result with
    ⟨averaging, phaseReturn, firstChern, integrality, normalization, _⟩
  rcases averaging with
    ⟨kubo, averagingSetup, boundarySmall, fixedEqualsAverage,
      averageIntegral, _⟩
  rcases averagingSetup with ⟨shortRange, thermodynamicLimit⟩
  rcases kubo with
    ⟨setup, KuboFormula, derivativeFormula, fixedCurvature, _⟩
  rcases setup with
    ⟨valid, models, twoDimensional, Hamiltonian, field, potential,
      interaction, disorder, geometry, noEdge, twists, closedTwists,
      transformed, velocity, spans, nondegenerate, gap, responseSelected,
      weakRegime⟩
  have sharedSetup :
      framework.toTopologicalTransverseResponseContext
        |>.SelectedGappedTwoParameterFamilyAt
          framework.selectedDescription framework.selectedSystem
            framework.twistParameterTorus framework.selectedGroundSector
              framework.twistAveragedHallResponse
                framework.selectedThermodynamicRegime :=
    ⟨valid, models, ⟨twists, valid⟩, closedTwists, spans, gap,
      ⟨rfl, responseSelected⟩, weakRegime⟩
  have responseIdentity :
      framework.toTopologicalTransverseResponseContext
        |>.responseCurvatureIdentityCalculated
          framework.selectedSystem framework.twistParameterTorus
            framework.selectedGroundSector framework.twistAveragedHallResponse
              framework.selectedCurvatureIntegral
                framework.selectedThermodynamicRegime :=
    ⟨rfl, fixedEqualsAverage, averageIntegral⟩
  exact
    ⟨rfl, sharedSetup.1, sharedSetup.2.1, sharedSetup.2.2.1,
      sharedSetup.2.2.2.1, sharedSetup.2.2.2.2.1,
      sharedSetup.2.2.2.2.2.1, sharedSetup.2.2.2.2.2.2.1,
      sharedSetup.2.2.2.2.2.2.2, responseIdentity, integrality,
      normalization⟩

/--
NTW's raw many-body Kubo, boundary-insensitivity, twist-average, and
first-Chern contracts make the shared topological-response route applicable.
No shared established or nonvacuous result is used.
-/
theorem
    many_body_twist_average_and_Chern_inputs_make_shared_topological_response_route_applicable
    (framework : PaperFramework T)
    (twistedSetup : framework.TwistedBoundarySetup)
    (kuboCalculation : framework.KuboTwistCalculation)
    (averagingSetup : framework.ThermodynamicAveragingSetup)
    (boundaryCalculation : framework.BoundaryInsensitivityCalculation)
    (integerSetup : framework.IntegerQuantizationSetup)
    (integerCalculation : framework.IntegerTopologicalCalculation) :
    framework.toTopologicalTransverseResponseContext
      |>.TopologicalTransverseResponseRouteApplicableAt
        framework.selectedDescription framework.selectedSystem
          framework.twistParameterTorus framework.selectedGroundSector
            framework.twistAveragedHallResponse
              framework.selectedCurvatureIntegral
                framework.selectedIntegerInvariant
                  framework.selectedConductanceUnit
                    framework.selectedThermodynamicRegime := by
  have kuboFormula :=
    framework.Kubo_calculation_retains_printed_formula_package
      twistedSetup kuboCalculation
  have kuboResult :=
    framework.many_body_Kubo_formula_yields_twist_curvature_response
      twistedSetup kuboCalculation kuboFormula
  have averagingFormula :=
    framework.boundary_insensitivity_calculation_retains_printed_formula_package
      kuboResult averagingSetup boundaryCalculation
  have averagingResult :=
    framework.short_range_correlations_and_thermodynamic_limit_justify_twist_average
      kuboResult averagingSetup boundaryCalculation averagingFormula
  have integerFormula :=
    framework.integer_calculation_retains_printed_formula_package
      averagingResult integerSetup integerCalculation
  have integerResult :=
    framework.nondegenerate_gapped_ground_state_yields_integer_bulk_Hall_response
      averagingResult integerSetup integerCalculation integerFormula
  have sharedSetup :=
    framework.twisted_boundary_inputs_select_shared_topological_response_setup
      twistedSetup
  rcases averagingResult with
    ⟨_kubo, _averagingSetup, _boundarySmall, fixedEqualsAverage,
      averageIntegral, _⟩
  rcases integerResult with
    ⟨_averaging, _phaseReturn, _firstChern, integrality, normalization, _⟩
  exact
    ⟨rfl, sharedSetup, (fun _ => ⟨rfl, fixedEqualsAverage, averageIntegral⟩),
      (fun _ => integrality), (fun _ _ _ => normalization)⟩

/--
The raw NTW calculation structurally explains the selected shared response.
The fractional-degeneracy and bulk-transport discussions remain downstream.
-/
theorem
    many_body_twist_average_and_Chern_inputs_realize_structural_topological_response_explanation
    (framework : PaperFramework T)
    (twistedSetup : framework.TwistedBoundarySetup)
    (kuboCalculation : framework.KuboTwistCalculation)
    (averagingSetup : framework.ThermodynamicAveragingSetup)
    (boundaryCalculation : framework.BoundaryInsensitivityCalculation)
    (integerSetup : framework.IntegerQuantizationSetup)
    (integerCalculation : framework.IntegerTopologicalCalculation) :
    framework.toTopologicalTransverseResponseContext
      |>.RouteStructuralTopologicalTransverseResponseExplanationAt
        framework.sharedTopologicalResponseModel :=
  framework.toTopologicalTransverseResponseContext
    |>.applicable_route_realizes_structural_topological_response_explanation
      framework.sharedTopologicalResponseModel
        framework.topological_response_model_retains_paper_semantics
          (framework
            |>.many_body_twist_average_and_Chern_inputs_make_shared_topological_response_route_applicable
              twistedSetup kuboCalculation averagingSetup boundaryCalculation
                integerSetup integerCalculation)

/--
NTW's raw source order realizes a source-sensitive shared explanation without
identifying the many-body twist torus with TKNN's magnetic Brillouin zone.

Primary-source anchors: journal pp. 3373-3374, Eqs. (2.1)-(2.9), including
the thermodynamic boundary-insensitivity step and first-Chern identification.
-/
theorem
    many_body_twist_average_and_Chern_inputs_realize_source_structural_topological_response_explanation
    (framework : PaperFramework T)
    (twistedSetup : framework.TwistedBoundarySetup)
    (kuboCalculation : framework.KuboTwistCalculation)
    (averagingSetup : framework.ThermodynamicAveragingSetup)
    (boundaryCalculation : framework.BoundaryInsensitivityCalculation)
    (integerSetup : framework.IntegerQuantizationSetup)
    (integerCalculation : framework.IntegerTopologicalCalculation) :
    framework.toTopologicalTransverseResponseContext
      |>.SourceStructuralTopologicalTransverseResponseExplanationAt
        framework.sharedTopologicalResponseModel
          .manyBodyKuboTwistAverageFirstChernAndNormalization
            framework.NTWTopologicalTransverseResponseDerivationObtains := by
  have route :=
    framework
      |>.many_body_twist_average_and_Chern_inputs_make_shared_topological_response_route_applicable
        twistedSetup kuboCalculation averagingSetup boundaryCalculation
          integerSetup integerCalculation
  exact
    framework.toTopologicalTransverseResponseContext
      |>.source_derivation_and_applicable_route_realize_structural_topological_response_explanation
        framework.sharedTopologicalResponseModel
          .manyBodyKuboTwistAverageFirstChernAndNormalization
            framework.NTWTopologicalTransverseResponseDerivationObtains
              ⟨twistedSetup, kuboCalculation, averagingSetup,
                boundaryCalculation, integerSetup, integerCalculation⟩
              framework.topological_response_model_retains_paper_semantics
                route

/--
Primary-source anchors: journal p. 3374, Eqs. (2.8)-(2.9), first obtains the
fixed-boundary-phase curvature response and then uses boundary-condition
insensitivity in the thermodynamic limit to select its twist average. The
following paragraph uses finite-gap phase return on the twist torus, identifies
the integral as a first Chern class, and normalizes the integer bulk response.
This direct projection keeps that averaged many-body route distinct from
TKNN's magnetic-band construction and from the paper's later fractional case.
-/
theorem integer_result_exhibits_nonvacuous_shared_topological_transverse_response
    (framework : PaperFramework T)
    (result : framework.IntegerQuantizedBulkHallResult) :
    framework.sharedTopologicalResponseModel
      |>.NonvacuousTopologicalTransverseResponseAt := by
  simpa [sharedTopologicalResponseModel,
    TopologicalTransverseResponseContext.selectedModel] using
    (framework.integer_result_establishes_shared_topological_response result).2

/-- The paper's selected continuous deformation includes actual gap openness. -/
def SharedGapPreservingStabilitySetup
    (framework : PaperFramework T) : Prop :=
  framework.toTopologicalTransverseResponseContext
    |>.GapPreservingStabilitySetupAt
      framework.selectedDescription framework.selectedSystem
        framework.twistParameterTorus framework.selectedGroundSector
          framework.twistAveragedHallResponse
            framework.selectedThermodynamicRegime
              framework.selectedPotentialDeformation

theorem deformation_inputs_select_shared_gap_preserving_stability_setup
    (framework : PaperFramework T)
    (twistedSetup : framework.TwistedBoundarySetup)
    (setup : framework.DeformationStabilitySetup) :
    framework.SharedGapPreservingStabilitySetup :=
  ⟨framework.twisted_boundary_inputs_select_shared_topological_response_setup
      twistedSetup,
    setup.1, setup.2⟩

/-- NTW's open-gap deformation calculation realizes the shared implication. -/
theorem deformation_calculation_realizes_shared_stability_calculation
    (framework : PaperFramework T)
    (integerResult : framework.IntegerQuantizedBulkHallResult)
    (calculation : framework.DeformationStabilityCalculation) :
    framework.toTopologicalTransverseResponseContext
      |>.GapPreservingResponseStabilityCalculationAt
        framework.selectedDescription framework.selectedSystem
          framework.twistParameterTorus framework.selectedGroundSector
            framework.twistAveragedHallResponse
              framework.selectedCurvatureIntegral
                framework.selectedIntegerInvariant
                  framework.selectedConductanceUnit
                    framework.selectedThermodynamicRegime
                      framework.selectedPotentialDeformation := by
  intro _established setup
  exact (calculation integerResult ⟨setup.2.1, setup.2.2⟩).2.1

theorem open_gap_inputs_establish_shared_gap_preserving_stability
    (framework : PaperFramework T)
    (integerResult : framework.IntegerQuantizedBulkHallResult)
    (setup : framework.DeformationStabilitySetup)
    (calculation : framework.DeformationStabilityCalculation) :
    framework.toTopologicalTransverseResponseContext
      |>.EstablishedGapPreservingResponseStabilityAt
        framework.selectedDescription framework.selectedSystem
          framework.twistParameterTorus framework.selectedGroundSector
            framework.twistAveragedHallResponse
              framework.selectedCurvatureIntegral
                framework.selectedIntegerInvariant
                  framework.selectedConductanceUnit
                    framework.selectedThermodynamicRegime
                      framework.selectedPotentialDeformation :=
  framework.toTopologicalTransverseResponseContext
    |>.established_response_and_gap_preserving_calculation_yield_stability
      framework.selectedDescription framework.selectedSystem
        framework.twistParameterTorus framework.selectedGroundSector
          framework.twistAveragedHallResponse
            framework.selectedCurvatureIntegral
              framework.selectedIntegerInvariant framework.selectedConductanceUnit
                framework.selectedThermodynamicRegime
                  framework.selectedPotentialDeformation
                    (framework
                      |>.integer_result_establishes_shared_topological_response
                        integerResult)
                    (framework
                      |>.deformation_inputs_select_shared_gap_preserving_stability_setup
                        integerResult.1.1.1 setup)
                    (framework
                      |>.deformation_calculation_realizes_shared_stability_calculation
                        integerResult calculation)

theorem deformation_result_establishes_shared_gap_preserving_stability
    (framework : PaperFramework T)
    (result : framework.DeformationStabilityResult) :
    framework.toTopologicalTransverseResponseContext
      |>.EstablishedGapPreservingResponseStabilityAt
        framework.selectedDescription framework.selectedSystem
          framework.twistParameterTorus framework.selectedGroundSector
            framework.twistAveragedHallResponse
              framework.selectedCurvatureIntegral
                framework.selectedIntegerInvariant
                  framework.selectedConductanceUnit
                    framework.selectedThermodynamicRegime
                      framework.selectedPotentialDeformation :=
  ⟨framework.integer_result_establishes_shared_topological_response result.1,
    framework.deformation_inputs_select_shared_gap_preserving_stability_setup
      result.1.1.1.1 result.2.1,
    result.2.2.2.1⟩

theorem deformation_result_exhibits_nonvacuous_shared_stability
    (framework : PaperFramework T)
    (result : framework.DeformationStabilityResult) :
    framework.toTopologicalTransverseResponseContext
      |>.NonvacuousGapPreservingResponseStabilityAt
        framework.selectedDescription framework.selectedSystem
          framework.twistParameterTorus framework.selectedGroundSector
            framework.twistAveragedHallResponse framework.selectedIntegerInvariant
              framework.selectedConductanceUnit
                framework.selectedThermodynamicRegime
                  framework.selectedPotentialDeformation :=
  (framework
    |>.deformation_result_establishes_shared_gap_preserving_stability result).2

/--
The completed NTW open-gap deformation result realizes protected transfer of
the same averaged integer Hall response. The later degenerate fractional
route and edge-current discussion are not premises of this projection.
-/
theorem deformation_result_realizes_protected_prediction_transfer
    (framework : PaperFramework T)
    (result : framework.DeformationStabilityResult) :
    framework.toTopologicalTransverseResponseContext
      |>.DirectProtectedQuantizedResponseTransferAt
        framework.selectedDescription framework.selectedSystem
          framework.twistParameterTorus framework.selectedGroundSector
            framework.twistAveragedHallResponse
              framework.selectedCurvatureIntegral
                framework.selectedIntegerInvariant
                  framework.selectedConductanceUnit
                    framework.selectedThermodynamicRegime
                      framework.selectedPotentialDeformation :=
  framework.toTopologicalTransverseResponseContext
    |>.established_gap_preserving_stability_realizes_protected_prediction_transfer
      framework.selectedDescription framework.selectedSystem
        framework.twistParameterTorus framework.selectedGroundSector
          framework.twistAveragedHallResponse
            framework.selectedCurvatureIntegral
              framework.selectedIntegerInvariant framework.selectedConductanceUnit
                framework.selectedThermodynamicRegime
                  framework.selectedPotentialDeformation
                    (framework
                      |>.deformation_result_establishes_shared_gap_preserving_stability
                        result)

/--
The full source-sensitive protected route starts from NTW's raw fixed-twist
Kubo calculation, thermodynamic averaging, and first-Chern calculation, then
uses the independently explicit open-gap deformation setup and stability
calculation. The later fractional route is not a premise.
-/
theorem
    many_body_Chern_and_open_gap_inputs_realize_source_protected_topological_response_transfer
    (framework : PaperFramework T)
    (twistedSetup : framework.TwistedBoundarySetup)
    (kuboCalculation : framework.KuboTwistCalculation)
    (averagingSetup : framework.ThermodynamicAveragingSetup)
    (boundaryCalculation : framework.BoundaryInsensitivityCalculation)
    (integerSetup : framework.IntegerQuantizationSetup)
    (integerCalculation : framework.IntegerTopologicalCalculation)
    (deformationSetup : framework.DeformationStabilitySetup)
    (deformationCalculation : framework.DeformationStabilityCalculation) :
    framework.toTopologicalTransverseResponseContext
      |>.SourceProtectedQuantizedResponseTransferAt
        framework.sharedTopologicalResponseModel
          .manyBodyKuboTwistAverageFirstChernAndNormalization
            framework.NTWTopologicalTransverseResponseDerivationObtains
              framework.selectedPotentialDeformation := by
  have kuboFormula :=
    framework.Kubo_calculation_retains_printed_formula_package
      twistedSetup kuboCalculation
  have kuboResult :=
    framework.many_body_Kubo_formula_yields_twist_curvature_response
      twistedSetup kuboCalculation kuboFormula
  have averagingFormula :=
    framework.boundary_insensitivity_calculation_retains_printed_formula_package
      kuboResult averagingSetup boundaryCalculation
  have averagingResult :=
    framework.short_range_correlations_and_thermodynamic_limit_justify_twist_average
      kuboResult averagingSetup boundaryCalculation averagingFormula
  have integerFormula :=
    framework.integer_calculation_retains_printed_formula_package
      averagingResult integerSetup integerCalculation
  have integerResult :=
    framework.nondegenerate_gapped_ground_state_yields_integer_bulk_Hall_response
      averagingResult integerSetup integerCalculation integerFormula
  have responseRoute :=
    framework
      |>.many_body_twist_average_and_Chern_inputs_make_shared_topological_response_route_applicable
        twistedSetup kuboCalculation averagingSetup boundaryCalculation
          integerSetup integerCalculation
  have stabilitySetup :=
    framework.deformation_inputs_select_shared_gap_preserving_stability_setup
      twistedSetup deformationSetup
  have stabilityCalculation :=
    framework.deformation_calculation_realizes_shared_stability_calculation
      integerResult deformationCalculation
  exact
    framework.toTopologicalTransverseResponseContext
      |>.source_derivation_and_raw_routes_realize_source_protected_quantized_response_transfer
        framework.sharedTopologicalResponseModel
          .manyBodyKuboTwistAverageFirstChernAndNormalization
            framework.NTWTopologicalTransverseResponseDerivationObtains
              ⟨twistedSetup, kuboCalculation, averagingSetup,
                boundaryCalculation, integerSetup, integerCalculation⟩
              framework.topological_response_model_retains_paper_semantics
                responseRoute framework.selectedPotentialDeformation
                  stabilitySetup stabilityCalculation

/--
Pages 3372-3374 select the twisted-boundary many-body family, ground sector,
finite gap, fixed-twist response, and weak-field zero-temperature regime.
Those setup facts ground the model without consuming boundary insensitivity,
thermodynamic averaging, the response-curvature identity, integrality,
normalization, or the completed integer route.
-/
theorem topological_response_model_inputs_establish_theory_model_grounding
    (framework : PaperFramework T)
    (setup : framework.SharedTopologicalResponseSetup)
    (theoryUse :
      framework.theoryUsesTopologicalResponseModelAt
        .interactingDisorderedManyBodyHallTheory framework.selectedDescription
          framework.selectedSystem framework.twistParameterTorus
            framework.selectedGroundSector framework.twistAveragedHallResponse
              framework.selectedCurvatureIntegral
                framework.selectedIntegerInvariant
                  framework.selectedConductanceUnit
                    framework.selectedThermodynamicRegime)
    (worldRepresentation :
      framework.topologicalResponseModelRepresentsWorldAt
        framework.selectedDescription framework.selectedSystem
          framework.twistParameterTorus framework.selectedGroundSector
            framework.twistAveragedHallResponse
              framework.selectedCurvatureIntegral
                framework.selectedIntegerInvariant
                  framework.selectedConductanceUnit
                    framework.selectedThermodynamicRegime
                      .selectedBulkHallSystem)
    (theoryTransfer :
      ∀ claim,
        framework.toTopologicalTransverseResponseContext.ClaimHoldsAt
            framework.sharedTopologicalResponseModel claim →
          framework.theoryAcceptsTopologicalResponseClaimAt
            .interactingDisorderedManyBodyHallTheory
              framework.selectedDescription framework.selectedSystem
                framework.twistParameterTorus framework.selectedGroundSector
                  framework.twistAveragedHallResponse
                    framework.selectedCurvatureIntegral
                      framework.selectedIntegerInvariant
                        framework.selectedConductanceUnit
                          framework.selectedThermodynamicRegime claim)
    (physicalTransfer :
      ∀ claim,
        framework.toTopologicalTransverseResponseContext.ClaimHoldsAt
            framework.sharedTopologicalResponseModel claim →
          framework.worldRealizesTopologicalResponseClaimAt
            .selectedBulkHallSystem framework.selectedDescription
              framework.selectedSystem framework.twistParameterTorus
                framework.selectedGroundSector
                  framework.twistAveragedHallResponse
                    framework.selectedCurvatureIntegral
                      framework.selectedIntegerInvariant
                        framework.selectedConductanceUnit
                          framework.selectedThermodynamicRegime claim) :
    framework.toTopologicalTransverseResponseContext.TheoryModelGroundingAt
      framework.toTopologicalTransverseResponseInterpretation
        .interactingDisorderedManyBodyHallTheory .selectedBulkHallSystem
          framework.selectedDescription framework.selectedSystem
            framework.twistParameterTorus framework.selectedGroundSector
              framework.twistAveragedHallResponse
                framework.selectedCurvatureIntegral
                  framework.selectedIntegerInvariant
                    framework.selectedConductanceUnit
                      framework.selectedThermodynamicRegime := by
  apply
    framework.toTopologicalTransverseResponseContext
      |>.theory_model_inputs_establish_grounding
        framework.toTopologicalTransverseResponseInterpretation
  · exact
      ⟨framework.topological_response_model_retains_paper_semantics, setup⟩
  · exact theoryUse
  · exact worldRepresentation
  · exact theoryTransfer
  · exact physicalTransfer

theorem integer_result_and_model_inputs_establish_grounded_shared_topological_response
    (framework : PaperFramework T)
    (result : framework.IntegerQuantizedBulkHallResult)
    (theoryUse :
      framework.theoryUsesTopologicalResponseModelAt
        .interactingDisorderedManyBodyHallTheory framework.selectedDescription
          framework.selectedSystem framework.twistParameterTorus
            framework.selectedGroundSector framework.twistAveragedHallResponse
              framework.selectedCurvatureIntegral
                framework.selectedIntegerInvariant
                  framework.selectedConductanceUnit
                    framework.selectedThermodynamicRegime)
    (worldRepresentation :
      framework.topologicalResponseModelRepresentsWorldAt
        framework.selectedDescription framework.selectedSystem
          framework.twistParameterTorus framework.selectedGroundSector
            framework.twistAveragedHallResponse
              framework.selectedCurvatureIntegral
                framework.selectedIntegerInvariant
                  framework.selectedConductanceUnit
                    framework.selectedThermodynamicRegime
                      .selectedBulkHallSystem)
    (theoryTransfer :
      ∀ claim,
        framework.toTopologicalTransverseResponseContext.ClaimHoldsAt
            framework.sharedTopologicalResponseModel claim →
          framework.theoryAcceptsTopologicalResponseClaimAt
            .interactingDisorderedManyBodyHallTheory
              framework.selectedDescription framework.selectedSystem
                framework.twistParameterTorus framework.selectedGroundSector
                  framework.twistAveragedHallResponse
                    framework.selectedCurvatureIntegral
                      framework.selectedIntegerInvariant
                        framework.selectedConductanceUnit
                          framework.selectedThermodynamicRegime claim)
    (physicalTransfer :
      ∀ claim,
        framework.toTopologicalTransverseResponseContext.ClaimHoldsAt
            framework.sharedTopologicalResponseModel claim →
          framework.worldRealizesTopologicalResponseClaimAt
            .selectedBulkHallSystem framework.selectedDescription
              framework.selectedSystem framework.twistParameterTorus
                framework.selectedGroundSector
                  framework.twistAveragedHallResponse
                    framework.selectedCurvatureIntegral
                      framework.selectedIntegerInvariant
                        framework.selectedConductanceUnit
                          framework.selectedThermodynamicRegime claim) :
    framework.toTopologicalTransverseResponseContext
      |>.TheoryModelGroundedTopologicalTransverseResponseAt
        framework.toTopologicalTransverseResponseInterpretation
          .interactingDisorderedManyBodyHallTheory .selectedBulkHallSystem
            framework.selectedDescription framework.selectedSystem
              framework.twistParameterTorus framework.selectedGroundSector
                framework.twistAveragedHallResponse
                  framework.selectedCurvatureIntegral
                    framework.selectedIntegerInvariant
                      framework.selectedConductanceUnit
                        framework.selectedThermodynamicRegime :=
  by
    apply
      framework.toTopologicalTransverseResponseContext
        |>.established_response_and_grounding_establish_grounded_response
          framework.toTopologicalTransverseResponseInterpretation
            .interactingDisorderedManyBodyHallTheory .selectedBulkHallSystem
    · exact
        framework.integer_result_establishes_shared_topological_response
          result
    · exact
        framework.topological_response_model_inputs_establish_theory_model_grounding
          (framework
            |>.twisted_boundary_inputs_select_shared_topological_response_setup
              result.1.1.1)
          theoryUse worldRepresentation theoryTransfer physicalTransfer

theorem grounded_shared_topological_response_transfers_every_claim
    (framework : PaperFramework T)
    (grounded :
      framework.toTopologicalTransverseResponseContext
        |>.TheoryModelGroundedTopologicalTransverseResponseAt
          framework.toTopologicalTransverseResponseInterpretation
            .interactingDisorderedManyBodyHallTheory .selectedBulkHallSystem
              framework.selectedDescription framework.selectedSystem
                framework.twistParameterTorus framework.selectedGroundSector
                  framework.twistAveragedHallResponse
                    framework.selectedCurvatureIntegral
                      framework.selectedIntegerInvariant
                        framework.selectedConductanceUnit
                          framework.selectedThermodynamicRegime) :
    ∀ claim,
      (framework.toTopologicalTransverseResponseContext.toTheoryModelContext
          framework.toTopologicalTransverseResponseInterpretation).theoryEntails
          (framework.toTopologicalTransverseResponseContext.theoryAt
            .interactingDisorderedManyBodyHallTheory
              framework.selectedDescription framework.selectedSystem
                framework.twistParameterTorus framework.selectedGroundSector
                  framework.twistAveragedHallResponse
                    framework.selectedCurvatureIntegral
                      framework.selectedIntegerInvariant
                        framework.selectedConductanceUnit
                          framework.selectedThermodynamicRegime)
          claim () ∧
        (framework.toTopologicalTransverseResponseContext.toTheoryModelContext
          framework.toTopologicalTransverseResponseInterpretation).trueIn
          (framework.toTopologicalTransverseResponseContext.worldAt
            .selectedBulkHallSystem framework.selectedDescription
              framework.selectedSystem framework.twistParameterTorus
                framework.selectedGroundSector
                  framework.twistAveragedHallResponse
                    framework.selectedCurvatureIntegral
                      framework.selectedIntegerInvariant
                        framework.selectedConductanceUnit
                          framework.selectedThermodynamicRegime)
          claim () :=
  framework.toTopologicalTransverseResponseContext
    |>.grounded_response_transfers_all_claims_to_theory_and_world
      framework.toTopologicalTransverseResponseInterpretation grounded

namespace Countermodels

structure ReducedNTWHallReadout where
  minimumTwistGapValue : Real
  systemLinearSizeValue : Real
  correlationLengthValue : Real
  firstFixedTwistResponseValue : Real
  secondFixedTwistResponseValue : Real
  twistAveragedResponseValue : Real
  conductanceUnitValue : Real
  integerInvariantValue : Int
  degeneracyDegreeValue : Nat
  ChernSumValue : Real
  ChernSumResidualValue : Real
  fractionalDenominatorValue : Nat
  fractionalResponseValue : Real
  parentStateCountValue : Nat
  parentStateDerivationResidualValue : Real
  bulkResponseValue : Real
  edgeCurrentResidualValue : Real
  interactionStrengthValue : Real
  disorderStrengthValue : Real

def ReducedNTWHallReadout.HasFiniteTwistGapAt
    (readout : ReducedNTWHallReadout) : Prop :=
  0 < readout.minimumTwistGapValue ∧
    0 < readout.systemLinearSizeValue ∧
      0 < readout.correlationLengthValue

def ReducedNTWHallReadout.HasBoundaryTwistIndependenceAt
    (readout : ReducedNTWHallReadout) : Prop :=
  readout.firstFixedTwistResponseValue =
      readout.twistAveragedResponseValue ∧
    readout.secondFixedTwistResponseValue =
      readout.twistAveragedResponseValue

def ReducedNTWHallReadout.HasIntegerTwistAverageAt
    (readout : ReducedNTWHallReadout) : Prop :=
  0 < readout.conductanceUnitValue ∧
    readout.twistAveragedResponseValue =
      readout.conductanceUnitValue *
        (readout.integerInvariantValue : Real)

def ReducedNTWHallReadout.HasNondegenerateIntegerRouteAt
    (readout : ReducedNTWHallReadout) : Prop :=
  readout.HasFiniteTwistGapAt ∧
    readout.HasBoundaryTwistIndependenceAt ∧
      readout.HasIntegerTwistAverageAt ∧
        readout.degeneracyDegreeValue = 1

def ReducedNTWHallReadout.HasFractionalResponseAt
    (readout : ReducedNTWHallReadout) : Prop :=
  1 < readout.fractionalDenominatorValue ∧
    readout.fractionalResponseValue =
      readout.conductanceUnitValue * readout.ChernSumValue /
        (readout.fractionalDenominatorValue : Real)

def ReducedNTWHallReadout.HasDegenerateGroundSectorAt
    (readout : ReducedNTWHallReadout) : Prop :=
  1 < readout.degeneracyDegreeValue

def ReducedNTWHallReadout.HasTopologicalChernSumAt
    (readout : ReducedNTWHallReadout) : Prop :=
  readout.ChernSumValue =
      (readout.integerInvariantValue : Real) +
        readout.ChernSumResidualValue ∧
    readout.ChernSumResidualValue = 0

def ReducedNTWHallReadout.HasParentStateCountingScenarioAt
    (readout : ReducedNTWHallReadout) : Prop :=
  1 < readout.parentStateCountValue ∧
    readout.parentStateCountValue =
      readout.degeneracyDegreeValue ∧
      readout.fractionalDenominatorValue =
        readout.parentStateCountValue

def ReducedNTWHallReadout.HasRigorousParentStateDerivationAt
    (readout : ReducedNTWHallReadout) : Prop :=
  readout.parentStateDerivationResidualValue = 0

def ReducedNTWHallReadout.HasBulkTopologicalResponseAt
    (readout : ReducedNTWHallReadout) : Prop :=
  readout.HasIntegerTwistAverageAt ∧
    readout.bulkResponseValue = readout.twistAveragedResponseValue

def ReducedNTWHallReadout.HasEdgeCurrentCalculationAt
    (readout : ReducedNTWHallReadout) : Prop :=
  readout.edgeCurrentResidualValue = 0

def ReducedNTWHallReadout.AllowsInteractionsAndDisorderAt
    (readout : ReducedNTWHallReadout) : Prop :=
  0 < readout.interactionStrengthValue ∧
    0 < readout.disorderStrengthValue

noncomputable def completeReducedNTWReadout : ReducedNTWHallReadout where
  minimumTwistGapValue := 1
  systemLinearSizeValue := 10
  correlationLengthValue := 1
  firstFixedTwistResponseValue := 1
  secondFixedTwistResponseValue := 1
  twistAveragedResponseValue := 1
  conductanceUnitValue := 1
  integerInvariantValue := 1
  degeneracyDegreeValue := 1
  ChernSumValue := 1
  ChernSumResidualValue := 0
  fractionalDenominatorValue := 1
  fractionalResponseValue := 1
  parentStateCountValue := 1
  parentStateDerivationResidualValue := 0
  bulkResponseValue := 1
  edgeCurrentResidualValue := 1
  interactionStrengthValue := 1
  disorderStrengthValue := 1

noncomputable def finiteGapWithoutTwistIndependence :
    ReducedNTWHallReadout :=
  { completeReducedNTWReadout with
    firstFixedTwistResponseValue := 0
    secondFixedTwistResponseValue := 2 }

noncomputable def degeneracyWithoutChernSum : ReducedNTWHallReadout :=
  { completeReducedNTWReadout with
    degeneracyDegreeValue := 3
    ChernSumValue := 0
    ChernSumResidualValue := -1
    fractionalDenominatorValue := 3
    fractionalResponseValue := 0
    parentStateCountValue := 3
    parentStateDerivationResidualValue := 1 }

noncomputable def interactionsAndDisorderWithoutGap :
    ReducedNTWHallReadout :=
  { completeReducedNTWReadout with
    minimumTwistGapValue := 0 }

theorem a_finite_gap_does_not_by_itself_supply_boundary_twist_independence :
    finiteGapWithoutTwistIndependence.HasFiniteTwistGapAt ∧
      ¬finiteGapWithoutTwistIndependence.HasBoundaryTwistIndependenceAt := by
  norm_num [ReducedNTWHallReadout.HasFiniteTwistGapAt,
    ReducedNTWHallReadout.HasBoundaryTwistIndependenceAt,
    finiteGapWithoutTwistIndependence, completeReducedNTWReadout]

theorem an_integer_twist_average_does_not_imply_pointwise_finite_volume_quantization :
    finiteGapWithoutTwistIndependence.HasIntegerTwistAverageAt ∧
      ¬finiteGapWithoutTwistIndependence.HasBoundaryTwistIndependenceAt := by
  norm_num [ReducedNTWHallReadout.HasIntegerTwistAverageAt,
    ReducedNTWHallReadout.HasBoundaryTwistIndependenceAt,
    finiteGapWithoutTwistIndependence, completeReducedNTWReadout]

theorem the_nondegenerate_integer_route_does_not_produce_fractional_response :
    completeReducedNTWReadout.HasNondegenerateIntegerRouteAt ∧
      ¬completeReducedNTWReadout.HasFractionalResponseAt := by
  norm_num [ReducedNTWHallReadout.HasNondegenerateIntegerRouteAt,
    ReducedNTWHallReadout.HasFiniteTwistGapAt,
    ReducedNTWHallReadout.HasBoundaryTwistIndependenceAt,
    ReducedNTWHallReadout.HasIntegerTwistAverageAt,
    ReducedNTWHallReadout.HasFractionalResponseAt,
    completeReducedNTWReadout]

theorem degeneracy_alone_does_not_supply_a_topological_Chern_sum :
    degeneracyWithoutChernSum.HasDegenerateGroundSectorAt ∧
      ¬degeneracyWithoutChernSum.HasTopologicalChernSumAt := by
  norm_num [ReducedNTWHallReadout.HasDegenerateGroundSectorAt,
    ReducedNTWHallReadout.HasTopologicalChernSumAt,
    degeneracyWithoutChernSum, completeReducedNTWReadout]

theorem a_parent_state_counting_scenario_is_not_a_rigorous_ground_state_derivation :
    degeneracyWithoutChernSum.HasParentStateCountingScenarioAt ∧
      ¬degeneracyWithoutChernSum.HasRigorousParentStateDerivationAt := by
  norm_num [ReducedNTWHallReadout.HasParentStateCountingScenarioAt,
    ReducedNTWHallReadout.HasRigorousParentStateDerivationAt,
    degeneracyWithoutChernSum, completeReducedNTWReadout]

theorem a_bulk_topological_result_does_not_calculate_edge_currents :
    completeReducedNTWReadout.HasBulkTopologicalResponseAt ∧
      ¬completeReducedNTWReadout.HasEdgeCurrentCalculationAt := by
  norm_num [ReducedNTWHallReadout.HasBulkTopologicalResponseAt,
    ReducedNTWHallReadout.HasIntegerTwistAverageAt,
    ReducedNTWHallReadout.HasEdgeCurrentCalculationAt,
    completeReducedNTWReadout]

theorem allowing_interactions_and_disorder_does_not_prove_that_a_gap_exists :
    interactionsAndDisorderWithoutGap.AllowsInteractionsAndDisorderAt ∧
      ¬interactionsAndDisorderWithoutGap.HasFiniteTwistGapAt := by
  norm_num [ReducedNTWHallReadout.AllowsInteractionsAndDisorderAt,
    ReducedNTWHallReadout.HasFiniteTwistGapAt,
    interactionsAndDisorderWithoutGap, completeReducedNTWReadout]

end Countermodels

end PaperFramework

end PhysicsLogic.Papers.NiuThoulessWu1985
