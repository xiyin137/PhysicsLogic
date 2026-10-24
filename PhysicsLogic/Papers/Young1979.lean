import PhysicsLogic.Paradigm.ScaleAndRegime
import PhysicsLogic.Framework.DefectUnbindingTransition
import PhysicsLogic.Framework.DipoleScreeningResponse
import PhysicsLogic.Framework.NeutralDefectConfiguration
import PhysicsLogic.Framework.LogarithmicDefectThermodynamics
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Young's 1979 Vector-Coulomb-Gas Melting Paper

This module parses A. P. Young's calculation of the dislocation-unbinding
transition of a triangular two-dimensional solid. Recursion relations,
critical-flow analysis, elastic-response calculations, and physical
interpretation remain explicit proposition-valued inputs. Lean checks how
those inputs establish the paper's solid, transition, critical, and scope
conclusions.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Young1979

open PhysicsLogic.Paradigm

universe u

structure MeltingTypes where
  Description : Type u
  Lattice : Type u
  Phase : Type u
  Regime : Type u
  Defect : Type u
  Interaction : Type u
  Coupling : Type u
  ElasticModulus : Type u
  Correlation : Type u
  Value : Type u

inductive YoungMeltingTheory where
  | vectorCoulombGasMeltingTheory

inductive YoungMeltingWorld where
  | selectedTriangularTwoDimensionalSolid

/-- Young's paper-local source of dislocation unbinding. -/
inductive YoungDefectUnbindingDerivation where
  | selfConsistentVectorGasRecursionAndPeriodicSubstrateConsistencyCheck
deriving DecidableEq, Repr

/--
Selected real-valued content of Young's triangular-lattice recursion and
near-critical flow equations. Modified Bessel functions are explicit imported
mathematical data; this paper layer records how their selected values enter
the physics argument.
-/
structure YoungRecursionFormulaReadout where
  stiffness : Real
  fugacity : Real
  inverseStiffnessScaleDerivative : Real
  fugacityScaleDerivative : Real
  modifiedBesselI0 : Real -> Real
  modifiedBesselI1 : Real -> Real
  reducedX : Real
  reducedY : Real
  reducedXScaleDerivative : Real
  reducedYScaleDerivative : Real
  criticalAlpha : Real
  separatrixSlope : Real

namespace YoungRecursionFormulaReadout

def RecursionFormulaDomainAt
    (readout : YoungRecursionFormulaReadout) : Prop :=
  0 < readout.stiffness ∧
    0 ≤ readout.fugacity

def CriticalFormulaDomainAt
    (readout : YoungRecursionFormulaReadout) : Prop :=
  readout.RecursionFormulaDomainAt ∧
    0 < readout.criticalAlpha ∧
      readout.modifiedBesselI0 2 ≠ 0 ∧
        1 - (1 / 2 : Real) *
          (readout.modifiedBesselI1 2 / readout.modifiedBesselI0 2) ≠ 0

/--
Journal p. 1859, equation (25a):
`d K^{-1}/dl = 12 pi^3 y^2 [I_0(pi K) - (1/2) I_1(pi K)]`.
-/
def EquationTwentyFiveAAt
    (readout : YoungRecursionFormulaReadout) : Prop :=
  readout.RecursionFormulaDomainAt ∧
    readout.inverseStiffnessScaleDerivative =
      12 * Real.pi ^ 3 * readout.fugacity ^ 2 *
        (readout.modifiedBesselI0 (Real.pi * readout.stiffness) -
          (1 / 2 : Real) *
            readout.modifiedBesselI1 (Real.pi * readout.stiffness))

/--
Journal p. 1859, equation (25b):
`dy/dl = (2 - pi K)y + 2 pi I_0(pi K)y^2`.
-/
def EquationTwentyFiveBAt
    (readout : YoungRecursionFormulaReadout) : Prop :=
  readout.RecursionFormulaDomainAt ∧
    readout.fugacityScaleDerivative =
      (2 - Real.pi * readout.stiffness) * readout.fugacity +
        2 * Real.pi *
          readout.modifiedBesselI0 (Real.pi * readout.stiffness) *
            readout.fugacity ^ 2

def EquationsTwentyFiveAt
    (readout : YoungRecursionFormulaReadout) : Prop :=
  readout.EquationTwentyFiveAAt ∧
    readout.EquationTwentyFiveBAt

/--
Journal p. 1859, equations (26a)-(29): the reduced variables, coefficient,
near-critical flow, and separatrix equation.
-/
def EquationsTwentySixThroughTwentyNineAt
    (readout : YoungRecursionFormulaReadout) : Prop :=
  readout.CriticalFormulaDomainAt ∧
    readout.reducedX = 2 - Real.pi * readout.stiffness ∧
      readout.reducedY =
        Real.pi * readout.fugacity * readout.modifiedBesselI0 2 /
          readout.criticalAlpha ∧
        readout.criticalAlpha ^ 2 =
          readout.modifiedBesselI0 2 / 48 *
            (1 - (1 / 2 : Real) *
              (readout.modifiedBesselI1 2 /
                readout.modifiedBesselI0 2))⁻¹ ∧
          readout.reducedXScaleDerivative = readout.reducedY ^ 2 ∧
            readout.reducedYScaleDerivative =
              readout.reducedX * readout.reducedY +
                2 * readout.criticalAlpha * readout.reducedY ^ 2 ∧
              readout.separatrixSlope ^ 2 -
                  2 * readout.criticalAlpha * readout.separatrixSlope -
                1 = 0

/-- Genuine angular-integral order-zero modified Bessel function used by
Young's printed equations (25a)-(25b). -/
noncomputable def importedModifiedBesselI0 (argument : Real) : Real :=
  (∫ angle in (0 : Real)..Real.pi,
    Real.exp (argument * Real.cos angle)) / Real.pi

/-- The matching genuine order-one modified Bessel angular integral. -/
noncomputable def importedModifiedBesselI1 (argument : Real) : Real :=
  (∫ angle in (0 : Real)..Real.pi,
    Real.exp (argument * Real.cos angle) * Real.cos angle) / Real.pi

theorem imported_modified_bessel_i0_is_positive (argument : Real) :
    0 < importedModifiedBesselI0 argument := by
  apply div_pos _ Real.pi_pos
  apply intervalIntegral.integral_pos Real.pi_pos
    ((Real.continuous_exp.comp
      (continuous_const.mul Real.continuous_cos)).continuousOn)
  · intro angle _
    exact (Real.exp_pos _).le
  · refine ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, ?_⟩
    simpa using Real.exp_pos argument

noncomputable def physicalNonzeroFugacityTriangularRecursion :
    YoungRecursionFormulaReadout where
  stiffness := 1
  fugacity := 1 / 10
  inverseStiffnessScaleDerivative :=
    12 * Real.pi ^ 3 * (1 / 10 : Real) ^ 2 *
      (importedModifiedBesselI0 Real.pi -
        (1 / 2 : Real) * importedModifiedBesselI1 Real.pi)
  fugacityScaleDerivative :=
    (2 - Real.pi) * (1 / 10 : Real) +
      2 * Real.pi * importedModifiedBesselI0 Real.pi *
        (1 / 10 : Real) ^ 2
  modifiedBesselI0 := importedModifiedBesselI0
  modifiedBesselI1 := importedModifiedBesselI1
  reducedX := 2 - Real.pi
  reducedY := Real.pi / 10
  reducedXScaleDerivative := (Real.pi / 10) ^ 2
  reducedYScaleDerivative := 0
  criticalAlpha := 1
  separatrixSlope := 0

theorem original_nonzero_fugacity_realizes_both_genuine_bessel_recursions :
    physicalNonzeroFugacityTriangularRecursion.EquationsTwentyFiveAt ∧
      0 < physicalNonzeroFugacityTriangularRecursion.fugacity ∧
        0 <
          2 * Real.pi *
            physicalNonzeroFugacityTriangularRecursion.modifiedBesselI0
              (Real.pi *
                physicalNonzeroFugacityTriangularRecursion.stiffness) *
            physicalNonzeroFugacityTriangularRecursion.fugacity ^ 2 := by
  constructor
  · constructor <;>
      norm_num [EquationTwentyFiveAAt, EquationTwentyFiveBAt,
        RecursionFormulaDomainAt, physicalNonzeroFugacityTriangularRecursion]
  constructor
  · norm_num [physicalNonzeroFugacityTriangularRecursion]
  · dsimp [physicalNonzeroFugacityTriangularRecursion]
    have besselPositive := imported_modified_bessel_i0_is_positive Real.pi
    exact
      mul_pos
        (mul_pos (mul_pos (by norm_num) Real.pi_pos)
          (by simpa using besselPositive))
        (sq_pos_of_pos (by norm_num))

namespace Countermodels

/-- The admissible critical domain, fugacity flow, reduced variables, and
near-critical flow do not supply the independent stiffness and separatrix
relations. -/
def NamedFlowOutputsAt (readout : YoungRecursionFormulaReadout) : Prop :=
  readout.CriticalFormulaDomainAt ∧
    readout.EquationTwentyFiveBAt ∧
      readout.reducedX = 2 - Real.pi * readout.stiffness ∧
        readout.reducedY =
          Real.pi * readout.fugacity * readout.modifiedBesselI0 2 /
            readout.criticalAlpha ∧
          readout.reducedXScaleDerivative = readout.reducedY ^ 2 ∧
            readout.reducedYScaleDerivative =
              readout.reducedX * readout.reducedY +
                2 * readout.criticalAlpha * readout.reducedY ^ 2

noncomputable def wrongNamedFlowOutputs : YoungRecursionFormulaReadout where
  stiffness := 1
  fugacity := 0
  inverseStiffnessScaleDerivative := 1
  fugacityScaleDerivative := 0
  modifiedBesselI0 := fun _ => 1
  modifiedBesselI1 := fun _ => 0
  reducedX := 2 - Real.pi
  reducedY := 0
  reducedXScaleDerivative := 0
  reducedYScaleDerivative := 0
  criticalAlpha := 1
  separatrixSlope := 0

theorem
    named_flow_outputs_do_not_supply_equations_twenty_five_through_twenty_nine :
    NamedFlowOutputsAt wrongNamedFlowOutputs ∧
      ¬wrongNamedFlowOutputs.EquationsTwentyFiveAt ∧
        ¬wrongNamedFlowOutputs.EquationsTwentySixThroughTwentyNineAt := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [NamedFlowOutputsAt, CriticalFormulaDomainAt,
      RecursionFormulaDomainAt, EquationTwentyFiveBAt,
      wrongNamedFlowOutputs]
  · intro formulas
    norm_num [wrongNamedFlowOutputs, EquationsTwentyFiveAt,
      EquationTwentyFiveAAt, RecursionFormulaDomainAt] at formulas
  · intro formulas
    norm_num [wrongNamedFlowOutputs,
      EquationsTwentySixThroughTwentyNineAt, CriticalFormulaDomainAt,
      RecursionFormulaDomainAt] at formulas

end Countermodels

end YoungRecursionFormulaReadout

/-- Primitive-coordinate Burgers vectors distinguish the triangular fusion
channel from the square lattice without treating lattice geometry as a label. -/
structure OriginalTriangularDefectReadout where
  firstTriangularBurgersVector : Int × Int
  secondTriangularBurgersVector : Int × Int
  fusedTriangularBurgersVector : Int × Int
  firstSquareBurgersVector : Int × Int
  secondSquareBurgersVector : Int × Int
  squareCompositeBurgersVector : Int × Int
  triangularBurgersOrientationCount : Nat
  squareBurgersOrientationCount : Nat
  triangularDirectNearestNeighborCount : Nat
  hexagonalDualCellEdgeCount : Nat
  squareDirectNearestNeighborCount : Nat
  squareDualCellEdgeCount : Nat
  radialInteractionStrengthValue : Real
  angularInteractionStrengthValue : Real
  dislocationFugacityValue : Real
  triangularQuadraticFugacityCoefficientValue : Real
  squareQuadraticFugacityCoefficientValue : Real

namespace OriginalTriangularDefectReadout

def triangularSquaredLength (vector : Int × Int) : Int :=
  vector.1 ^ 2 + vector.1 * vector.2 + vector.2 ^ 2

def squareSquaredLength (vector : Int × Int) : Int :=
  vector.1 ^ 2 + vector.2 ^ 2

def HasTriangularUnitBurgersFusion
    (readout : OriginalTriangularDefectReadout) : Prop :=
  triangularSquaredLength readout.firstTriangularBurgersVector = 1 ∧
    triangularSquaredLength readout.secondTriangularBurgersVector = 1 ∧
      triangularSquaredLength readout.fusedTriangularBurgersVector = 1 ∧
        readout.fusedTriangularBurgersVector =
          (readout.firstTriangularBurgersVector.1 +
              readout.secondTriangularBurgersVector.1,
            readout.firstTriangularBurgersVector.2 +
              readout.secondTriangularBurgersVector.2)

def HasNoSquareUnitBurgersFusion
    (readout : OriginalTriangularDefectReadout) : Prop :=
  squareSquaredLength readout.firstSquareBurgersVector = 1 ∧
    squareSquaredLength readout.secondSquareBurgersVector = 1 ∧
      readout.squareCompositeBurgersVector =
          (readout.firstSquareBurgersVector.1 +
              readout.secondSquareBurgersVector.1,
            readout.firstSquareBurgersVector.2 +
              readout.secondSquareBurgersVector.2) ∧
        squareSquaredLength readout.squareCompositeBurgersVector = 2

def HasDistinctTriangularAndSquareDualGeometry
    (readout : OriginalTriangularDefectReadout) : Prop :=
  readout.triangularBurgersOrientationCount = 3 ∧
    readout.squareBurgersOrientationCount = 2 ∧
      readout.triangularDirectNearestNeighborCount = 6 ∧
        readout.hexagonalDualCellEdgeCount = 6 ∧
          readout.squareDirectNearestNeighborCount = 4 ∧
            readout.squareDualCellEdgeCount = 4

def HasPhysicalEqualRadialAndAngularForces
    (readout : OriginalTriangularDefectReadout) : Prop :=
  0 < readout.radialInteractionStrengthValue ∧
    readout.angularInteractionStrengthValue =
      readout.radialInteractionStrengthValue

def HasTriangularOnlyQuadraticFugacityChannel
    (readout : OriginalTriangularDefectReadout) : Prop :=
  0 < readout.dislocationFugacityValue ∧
    0 < readout.triangularQuadraticFugacityCoefficientValue ∧
      readout.squareQuadraticFugacityCoefficientValue = 0

def HasOriginalTriangularDefectMechanism
    (readout : OriginalTriangularDefectReadout) : Prop :=
  readout.HasTriangularUnitBurgersFusion ∧
    readout.HasNoSquareUnitBurgersFusion ∧
      readout.HasDistinctTriangularAndSquareDualGeometry ∧
        readout.HasPhysicalEqualRadialAndAngularForces ∧
          readout.HasTriangularOnlyQuadraticFugacityChannel

noncomputable def originalTriangularAndSquareBurgersGeometries :
    OriginalTriangularDefectReadout where
  firstTriangularBurgersVector := (1, 0)
  secondTriangularBurgersVector := (0, -1)
  fusedTriangularBurgersVector := (1, -1)
  firstSquareBurgersVector := (1, 0)
  secondSquareBurgersVector := (0, 1)
  squareCompositeBurgersVector := (1, 1)
  triangularBurgersOrientationCount := 3
  squareBurgersOrientationCount := 2
  triangularDirectNearestNeighborCount := 6
  hexagonalDualCellEdgeCount := 6
  squareDirectNearestNeighborCount := 4
  squareDualCellEdgeCount := 4
  radialInteractionStrengthValue := 1
  angularInteractionStrengthValue := 1
  dislocationFugacityValue := 1 / 10
  triangularQuadraticFugacityCoefficientValue :=
    2 * Real.pi *
      YoungRecursionFormulaReadout.importedModifiedBesselI0 Real.pi
  squareQuadraticFugacityCoefficientValue := 0

theorem triangular_unit_burgers_fusion_has_a_genuine_quadratic_channel_absent_on_the_square_lattice :
    originalTriangularAndSquareBurgersGeometries.HasOriginalTriangularDefectMechanism := by
  norm_num [HasOriginalTriangularDefectMechanism,
    HasTriangularUnitBurgersFusion, HasNoSquareUnitBurgersFusion,
    HasDistinctTriangularAndSquareDualGeometry,
    HasPhysicalEqualRadialAndAngularForces,
    HasTriangularOnlyQuadraticFugacityChannel,
    triangularSquaredLength, squareSquaredLength,
    originalTriangularAndSquareBurgersGeometries]
  exact
    mul_pos (mul_pos (by norm_num) Real.pi_pos)
      (YoungRecursionFormulaReadout.imported_modified_bessel_i0_is_positive _)

end OriginalTriangularDefectReadout

/-- Original physical exponent, distinct vacancy/interstitial bulk response,
rigidity loss, and the deliberately unanalyzed second transition. -/
structure OriginalMeltingCriticalScopeReadout where
  physicalCriticalExponentValue : Real
  radialInteractionStrengthValue : Real
  angularInteractionStrengthValue : Real
  solidShearModulusValue : Real
  freeDislocationShearModulusValue : Real
  dislocationOnlyBulkModulusValue : Real
  vacancyInterstitialBulkContributionValue : Real
  trueBulkModulusValue : Real
  orientationalCorrelationExponentValue : Real
  analyzedTemperatureValue : Real
  criticalTemperatureValue : Real
  analyzedDisclinationTransitionCount : Nat
  excludedCompetingFirstOrderTransitionCount : Nat

namespace OriginalMeltingCriticalScopeReadout

def HasPrintedEqualForceCriticalExponent
    (readout : OriginalMeltingCriticalScopeReadout) : Prop :=
  0 < readout.radialInteractionStrengthValue ∧
    readout.angularInteractionStrengthValue =
        readout.radialInteractionStrengthValue ∧
      (3695 / 10000 : Real) < readout.physicalCriticalExponentValue ∧
        readout.physicalCriticalExponentValue < (3697 / 10000 : Real)

def HasDislocationDrivenShearLoss
    (readout : OriginalMeltingCriticalScopeReadout) : Prop :=
  0 < readout.solidShearModulusValue ∧
    readout.freeDislocationShearModulusValue = 0 ∧
      0 < readout.orientationalCorrelationExponentValue

def HasVacancyCorrectedTrueBulkModulus
    (readout : OriginalMeltingCriticalScopeReadout) : Prop :=
  readout.vacancyInterstitialBulkContributionValue ≠ 0 ∧
    readout.trueBulkModulusValue =
        readout.dislocationOnlyBulkModulusValue +
          readout.vacancyInterstitialBulkContributionValue ∧
      readout.trueBulkModulusValue ≠
        readout.dislocationOnlyBulkModulusValue

def HasRestrictedSolidSideScope
    (readout : OriginalMeltingCriticalScopeReadout) : Prop :=
  readout.analyzedTemperatureValue ≤ readout.criticalTemperatureValue ∧
    readout.analyzedDisclinationTransitionCount = 0 ∧
      readout.excludedCompetingFirstOrderTransitionCount = 0

noncomputable def originalEqualForceCriticalResponseAndOpenScope :
    OriginalMeltingCriticalScopeReadout where
  physicalCriticalExponentValue := 924 / 2500
  radialInteractionStrengthValue := 1
  angularInteractionStrengthValue := 1
  solidShearModulusValue := 4
  freeDislocationShearModulusValue := 0
  dislocationOnlyBulkModulusValue := 5
  vacancyInterstitialBulkContributionValue := 1
  trueBulkModulusValue := 6
  orientationalCorrelationExponentValue := 1 / 4
  analyzedTemperatureValue := 9
  criticalTemperatureValue := 10
  analyzedDisclinationTransitionCount := 0
  excludedCompetingFirstOrderTransitionCount := 0

theorem original_exponent_shear_loss_bulk_correction_and_unanalyzed_transition_are_inhabited :
    originalEqualForceCriticalResponseAndOpenScope.HasPrintedEqualForceCriticalExponent ∧
      originalEqualForceCriticalResponseAndOpenScope.HasDislocationDrivenShearLoss ∧
        originalEqualForceCriticalResponseAndOpenScope.HasVacancyCorrectedTrueBulkModulus ∧
          originalEqualForceCriticalResponseAndOpenScope.HasRestrictedSolidSideScope := by
  norm_num [HasPrintedEqualForceCriticalExponent,
    HasDislocationDrivenShearLoss, HasVacancyCorrectedTrueBulkModulus,
    HasRestrictedSolidSideScope,
    originalEqualForceCriticalResponseAndOpenScope]

end OriginalMeltingCriticalScopeReadout

structure VectorCoulombGasFramework (T : MeltingTypes) where
  longDistanceDescription : T.Description
  perturbativeDescription : T.Description
  periodicSubstrateDescription : T.Description
  triangularLattice : T.Lattice
  squareLattice : T.Lattice
  triangularSolid : T.Phase
  orientationalLiquidCrystal : T.Phase
  lowTemperature : T.Regime
  criticalRegion : T.Regime
  aboveTransition : T.Regime
  diluteDislocationRegime : T.Regime
  dislocation : T.Defect
  disclination : T.Defect
  selectedBurgersCharges : List (Int × Int)
  radialInteraction : T.Interaction
  angularInteraction : T.Interaction
  renormalizedCoupling : T.Coupling
  dislocationFugacity : T.Coupling
  shearModulus : T.ElasticModulus
  bulkModulus : T.ElasticModulus
  substrateRotationalModulus : T.ElasticModulus
  positionalCorrelation : T.Correlation
  angularCorrelation : T.Correlation
  twoOverPi : T.Value
  physicalExponent : T.Value
  originalTriangularDefectReadout : OriginalTriangularDefectReadout
  originalMeltingCriticalScopeReadout : OriginalMeltingCriticalScopeReadout
  couplingValue : T.Coupling -> Real
  inverseStiffnessScaleDerivativeValue : Real
  fugacityScaleDerivativeValue : Real
  modifiedBesselI0Value : Real -> Real
  modifiedBesselI1Value : Real -> Real
  reducedXValue : Real
  reducedYValue : Real
  reducedXScaleDerivativeValue : Real
  reducedYScaleDerivativeValue : Real
  criticalAlphaValue : Real
  separatrixSlopeValue : Real
  boltzmannConstantValue : Real
  selectedLowTemperatureValue : Real
  dislocationCoreScaleValue : Real
  systemLengthScaleValue : Real
  dislocationCoreEnergyValue : Real
  bareDislocationBindingCoefficientValue : Real
  screenedDislocationBindingCoefficientValue : Real
  positionalEntropyExponentValue : Real
  screeningInnerScaleValue : Real
  screeningOuterScaleValue : Real
  dipoleShellMeasureValue : Real
  dipoleShellPairDensityValue : Real
  dipoleShellPolarizabilityValue : Real
  susceptibilityPrefactorValue : Real
  innerSusceptibilityValue : Real
  outerSusceptibilityValue : Real
  innerDielectricValue : Real
  outerDielectricValue : Real
  innerBindingCoefficientValue : Real
  outerBindingCoefficientValue : Real

  validity : ScaleAndRegime.ValidityContext T.Description T.Regime

  latticeSelected : T.Lattice -> Prop
  continuumElasticityDescription : T.Description -> T.Lattice -> Prop
  vectorCoulombGasDescription : T.Description -> T.Defect -> Prop
  interactionIncluded : T.Interaction -> T.Description -> Prop
  interactionsEqual :
    T.Interaction -> T.Interaction -> T.Description -> Prop
  unitBurgersVectorsRetained : T.Defect -> Prop
  vectorChargeNeutrality : T.Defect -> Prop
  phaseOccursIn : T.Phase -> T.Regime -> Prop
  defectPairsBound : T.Defect -> T.Phase -> T.Regime -> Prop
  boundPairsScreenAndRenormalizeCoupling :
    T.Defect -> T.Coupling -> T.Regime -> Prop
  harmonicDescriptionExactAtLongDistanceWithRenormalizedConstants :
    T.Phase -> T.Regime -> Prop
  powerLawDecay : T.Correlation -> T.Phase -> T.Regime -> Prop
  exponentialDecay : T.Correlation -> T.Phase -> T.Regime -> Prop
  elasticModulusNonzero :
    T.ElasticModulus -> T.Phase -> T.Regime -> Prop
  elasticModulusZero :
    T.ElasticModulus -> T.Phase -> T.Regime -> Prop

  lowVectorChargeDensityAssumed : T.Description -> T.Regime -> Prop
  continuumApproximationAtLargeDistance :
    T.Description -> T.Regime -> Prop
  couplingEquationMadeSelfConsistent : T.Coupling -> Prop
  fugacityEquationMadeSelfConsistent : T.Coupling -> Prop
  twoUnitBurgersVectorsFormThirdUnitVector : T.Defect -> Prop
  physicalTriangularRecursionRelationsDerived :
    T.Coupling -> T.Coupling -> Prop
  generalVectorGasRecursionRelationsDerived :
    T.Interaction -> T.Interaction -> T.Coupling -> T.Coupling -> Prop
  physicalRecursionRecoveredFromGeneralCase :
    T.Interaction -> T.Interaction -> Prop

  couplingFlowsToZero : T.Coupling -> T.Regime -> Prop
  couplingFlowsLarge : T.Coupling -> T.Regime -> Prop
  defectPairsUnbind : T.Defect -> T.Regime -> Prop
  freeDefectsPermitShearRelaxation : T.Defect -> T.Regime -> Prop

  criticalCouplingHasFiniteUniversalValue :
    T.Coupling -> T.Value -> Prop
  criticalApproachHasExponent : T.Coupling -> T.Value -> Prop
  exponentVariesWithInteractionRatio :
    T.Interaction -> T.Interaction -> Prop
  shearAndBulkApproachWithSameExponent :
    T.ElasticModulus -> T.ElasticModulus -> T.Value -> Prop
  criticalElasticModuliFiniteAndNonuniversal :
    T.ElasticModulus -> T.ElasticModulus -> Prop
  universalInverseElasticRelationAtTransition :
    T.ElasticModulus -> T.ElasticModulus -> Prop
  correlationLengthHasEssentialSingularity : T.Regime -> Prop
  freeEnergyHasOnlyEssentialSingularity : T.Regime -> Prop

  periodicSubstrateSelected : T.Description -> Prop
  substrateAppliesOrientationalBias : T.Description -> Prop
  substratePinsTranslationalDegreesOfFreedom : T.Description -> Prop
  threeElasticConstantsDescribeSubstrate :
    T.ElasticModulus -> T.ElasticModulus -> T.ElasticModulus ->
      T.Description -> Prop
  dislocationHamiltonianHasVectorGasForm :
    T.Description -> T.Interaction -> T.Interaction -> Prop
  periodicSubstrateRecursionRelationsDerived :
    T.Description -> T.Interaction -> T.Interaction ->
      T.Coupling -> T.Coupling -> Prop
  periodicSubstrateDerivationGivesSameRecursions :
    T.Description -> T.Interaction -> T.Interaction ->
      T.Coupling -> T.Coupling -> Prop
  squareLatticeCalculationComplete : T.Lattice -> Prop
  largerBurgersVectorsAffectCriticalResults : T.Defect -> Prop
  diluteInitialDensityGuaranteedForRealSolid : T.Defect -> Prop
  alternateHighDensityFlowExcluded : T.Description -> Prop
  discussionRestrictedToSolidSideThroughTransition : T.Description -> Prop
  higherDisclinationTransitionAnalyzed : T.Defect -> Prop

namespace VectorCoulombGasFramework

variable {T : MeltingTypes}

def toValidityContext
    (framework : VectorCoulombGasFramework T) :
    ScaleAndRegime.ValidityContext T.Description T.Regime :=
  framework.validity

/-- The integer coefficients of the selected vector-Coulomb-gas charges. -/
def toNeutralDefectConfigurationContext
    (framework : VectorCoulombGasFramework T) :
    PhysicsLogic.Framework.NeutralDefectConfigurationContext
      T.Description T.Regime T.Defect where
  selectedDescription := framework.longDistanceDescription
  selectedRegime := framework.lowTemperature
  selectedDefect := framework.dislocation
  chargeRank := 2
  charges := framework.selectedBurgersCharges
  validity := framework.validity

def BurgersChargeConfigurationAt
    (framework : VectorCoulombGasFramework T) : Prop :=
  framework.toNeutralDefectConfigurationContext
    |>.AdmissibleNeutralDefectPairAt

/-- The source's vector-gas logarithmic binding, core cost, and entropy data. -/
def toLogarithmicDefectThermodynamicsContext
    (framework : VectorCoulombGasFramework T) :
    PhysicsLogic.Framework.LogarithmicDefectThermodynamicsContext
      T.Description T.Regime T.Defect where
  selectedDescription := framework.longDistanceDescription
  selectedRegime := framework.lowTemperature
  selectedDefect := framework.dislocation
  spatialDimension := 2
  boltzmannConstant := framework.boltzmannConstantValue
  temperature := framework.selectedLowTemperatureValue
  coreScale := framework.dislocationCoreScaleValue
  systemScale := framework.systemLengthScaleValue
  coreEnergy := framework.dislocationCoreEnergyValue
  bareBindingCoefficient := framework.bareDislocationBindingCoefficientValue
  screenedBindingCoefficient :=
    framework.screenedDislocationBindingCoefficientValue
  positionalEntropyExponent := framework.positionalEntropyExponentValue
  validity := framework.validity

def LogarithmicDefectThermodynamicsAt
    (framework : VectorCoulombGasFramework T) : Prop :=
  (framework.toLogarithmicDefectThermodynamicsContext
      |>.LogarithmicDefectDomainAt) ∧
    (framework.toLogarithmicDefectThermodynamicsContext
      |>.PairScreeningAt)

/-- Young's linear-response dipole shell and scale-dependent elastic binding. -/
def toDipoleScreeningResponseContext
    (framework : VectorCoulombGasFramework T) :
    PhysicsLogic.Framework.DipoleScreeningResponseContext
      T.Description T.Regime T.Defect where
  selectedDescription := framework.longDistanceDescription
  selectedRegime := framework.lowTemperature
  selectedDefect := framework.dislocation
  coreScale := framework.dislocationCoreScaleValue
  innerScale := framework.screeningInnerScaleValue
  outerScale := framework.screeningOuterScaleValue
  bareBindingCoefficient := framework.bareDislocationBindingCoefficientValue
  shellMeasure := framework.dipoleShellMeasureValue
  shellPairDensity := framework.dipoleShellPairDensityValue
  shellPolarizability := framework.dipoleShellPolarizabilityValue
  susceptibilityPrefactor := framework.susceptibilityPrefactorValue
  innerSusceptibility := framework.innerSusceptibilityValue
  outerSusceptibility := framework.outerSusceptibilityValue
  innerDielectric := framework.innerDielectricValue
  outerDielectric := framework.outerDielectricValue
  innerBindingCoefficient := framework.innerBindingCoefficientValue
  outerBindingCoefficient := framework.outerBindingCoefficientValue
  validity := framework.validity

def DipoleScreeningResponseAt
    (framework : VectorCoulombGasFramework T) : Prop :=
  (framework.toDipoleScreeningResponseContext
      |>.DipoleScreeningDomainAt) /\
    (framework.toDipoleScreeningResponseContext
      |>.DipoleShellResponseAt) /\
      (framework.toDipoleScreeningResponseContext
        |>.DielectricResponseFormulaAt) /\
        (framework.toDipoleScreeningResponseContext
          |>.RenormalizedBindingFormulaAt)

def toDefectUnbindingTransitionContext
    (framework : VectorCoulombGasFramework T) :
    PhysicsLogic.Framework.DefectUnbindingTransitionContext
      T.Description T.Phase T.Regime T.Defect T.Coupling where
  selectedDescription := framework.longDistanceDescription
  selectedOrderedPhase := framework.triangularSolid
  selectedUnboundPhase := framework.orientationalLiquidCrystal
  selectedOrderedRegime := framework.lowTemperature
  selectedUnboundRegime := framework.aboveTransition
  selectedDefect := framework.dislocation
  selectedFugacity := framework.dislocationFugacity
  selectedStiffness := framework.renormalizedCoupling
  validity := framework.validity
  phaseOccursIn := framework.phaseOccursIn
  defectPairsBound := framework.defectPairsBound
  couplingFlowsToZero := framework.couplingFlowsToZero
  couplingFlowsLarge := framework.couplingFlowsLarge
  defectPairsUnbind := framework.defectPairsUnbind
  longDistanceRigidityPresent := fun phase regime =>
    framework.elasticModulusNonzero
      framework.shearModulus phase regime
  longDistanceRigidityLost := fun phase regime =>
    framework.elasticModulusZero
      framework.shearModulus phase regime

def defectUnbindingModel
    (framework : VectorCoulombGasFramework T) :
    PhysicsLogic.Framework.DefectUnbindingCalculationModel
      T.Description T.Phase T.Regime T.Defect T.Coupling :=
  framework.toDefectUnbindingTransitionContext.selectedModel

theorem defect_unbinding_model_retains_paper_semantics
    (framework : VectorCoulombGasFramework T) :
    framework.toDefectUnbindingTransitionContext
      |>.SelectedDefectUnbindingSemanticsAt
        framework.defectUnbindingModel :=
  rfl

def toDefectUnbindingInterpretation
    (framework : VectorCoulombGasFramework T) :
    PhysicsLogic.Framework.DefectUnbindingInterpretation
      YoungMeltingTheory YoungMeltingWorld
      T.Description T.Phase T.Regime T.Defect T.Coupling where
  theoryUsesDefectUnbindingModel := fun theory calculation =>
    theory = .vectorCoulombGasMeltingTheory /\
      calculation.description = framework.longDistanceDescription /\
        calculation.orderedPhase = framework.triangularSolid /\
          calculation.unboundPhase =
              framework.orientationalLiquidCrystal /\
            calculation.orderedRegime = framework.lowTemperature /\
              calculation.unboundRegime = framework.aboveTransition /\
                calculation.defect = framework.dislocation /\
                  calculation.fugacity =
                      framework.dislocationFugacity /\
                    calculation.stiffness =
                        framework.renormalizedCoupling /\
                      framework.latticeSelected framework.triangularLattice /\
                        framework.continuumElasticityDescription
                          framework.longDistanceDescription
                            framework.triangularLattice /\
                            framework.vectorCoulombGasDescription
                              framework.longDistanceDescription
                                framework.dislocation
  defectUnbindingModelRepresentsWorld := fun calculation world =>
    calculation.description = framework.longDistanceDescription /\
      calculation.orderedPhase = framework.triangularSolid /\
        calculation.unboundPhase = framework.orientationalLiquidCrystal /\
          calculation.orderedRegime = framework.lowTemperature /\
            calculation.unboundRegime = framework.aboveTransition /\
              calculation.defect = framework.dislocation /\
                calculation.fugacity = framework.dislocationFugacity /\
                  calculation.stiffness = framework.renormalizedCoupling /\
                    world = .selectedTriangularTwoDimensionalSolid /\
                      framework.latticeSelected framework.triangularLattice /\
                        framework.continuumElasticityDescription
                          framework.longDistanceDescription
                            framework.triangularLattice /\
                          framework.vectorCoulombGasDescription
                            framework.longDistanceDescription
                              framework.dislocation
  theoryClaim := fun _ calculation claim =>
    framework.toDefectUnbindingTransitionContext
      |>.DefectUnbindingClaimHoldsAt calculation claim
  physicalClaim := fun _ calculation claim =>
    framework.toDefectUnbindingTransitionContext
      |>.DefectUnbindingClaimHoldsAt calculation claim

def SolidSetup (framework : VectorCoulombGasFramework T) : Prop :=
  framework.toValidityContext.validAt
      framework.longDistanceDescription framework.lowTemperature /\
    framework.latticeSelected framework.triangularLattice /\
    framework.continuumElasticityDescription
      framework.longDistanceDescription framework.triangularLattice /\
    framework.vectorCoulombGasDescription
      framework.longDistanceDescription framework.dislocation /\
    framework.interactionIncluded framework.radialInteraction
      framework.longDistanceDescription /\
    framework.interactionIncluded framework.angularInteraction
      framework.longDistanceDescription /\
    framework.interactionsEqual framework.radialInteraction
      framework.angularInteraction framework.longDistanceDescription /\
    framework.unitBurgersVectorsRetained framework.dislocation /\
    framework.vectorChargeNeutrality framework.dislocation /\
    framework.phaseOccursIn framework.triangularSolid
      framework.lowTemperature /\
    framework.defectPairsBound framework.dislocation
      framework.triangularSolid framework.lowTemperature /\
    framework.elasticModulusNonzero framework.shearModulus
      framework.triangularSolid framework.lowTemperature /\
    framework.BurgersChargeConfigurationAt
    /\ framework.LogarithmicDefectThermodynamicsAt
    /\ framework.DipoleScreeningResponseAt

/--
Typed source token for Young's solid-side neutral vector-Burgers setup. It
retains the source setup rather than a completed shared neutral-pair endpoint.
-/
inductive YoungNeutralDefectDerivation where
  | solidVectorBurgersPair
deriving DecidableEq, Repr

/-- The exact paper-local premise retained by Young's neutral token. -/
def youngNeutralDefectDerivationObtains
    (framework : VectorCoulombGasFramework T) :
    YoungNeutralDefectDerivation -> Prop
  | .solidVectorBurgersPair => framework.SolidSetup

/--
Typed source token for Young's solid-side finite-core logarithmic
thermodynamics. It retains the source setup rather than a completed shared
thermodynamic endpoint.
-/
inductive YoungLogarithmicDefectDerivation where
  | solidFiniteCoreCompetition
deriving DecidableEq, Repr

/-- The exact paper-local premise retained by Young's thermodynamic token. -/
def youngLogarithmicDefectDerivationObtains
    (framework : VectorCoulombGasFramework T) :
    YoungLogarithmicDefectDerivation -> Prop
  | .solidFiniteCoreCompetition => framework.SolidSetup

/--
Typed source token for Young's bound-dislocation-shell screening step. The
relation retains the solid setup and independent positive shell inputs rather
than using a shared strict-binding endpoint as provenance.
-/
inductive YoungDipoleScreeningDerivation where
  | triangularBoundDislocationShell
deriving DecidableEq, Repr

/-- The exact paper-local premises retained by Young's screening token. -/
def youngDipoleScreeningDerivationObtains
    (framework : VectorCoulombGasFramework T) :
    YoungDipoleScreeningDerivation -> Prop
  | .triangularBoundDislocationShell =>
      framework.SolidSetup /\
        0 < framework.dipoleShellMeasureValue /\
          0 < framework.dipoleShellPairDensityValue /\
            0 < framework.dipoleShellPolarizabilityValue

def SolidCalculation (framework : VectorCoulombGasFramework T) : Prop :=
  framework.SolidSetup ->
    framework.boundPairsScreenAndRenormalizeCoupling
        framework.dislocation framework.renormalizedCoupling
        framework.lowTemperature /\
      framework.harmonicDescriptionExactAtLongDistanceWithRenormalizedConstants
        framework.triangularSolid framework.lowTemperature /\
      framework.powerLawDecay framework.positionalCorrelation
        framework.triangularSolid framework.lowTemperature

theorem bound_dislocation_pairs_yield_the_renormalized_solid
    (framework : VectorCoulombGasFramework T)
    (setup : framework.SolidSetup)
    (calculation : framework.SolidCalculation) :
    framework.boundPairsScreenAndRenormalizeCoupling
        framework.dislocation framework.renormalizedCoupling
        framework.lowTemperature /\
      framework.harmonicDescriptionExactAtLongDistanceWithRenormalizedConstants
        framework.triangularSolid framework.lowTemperature /\
      framework.powerLawDecay framework.positionalCorrelation
        framework.triangularSolid framework.lowTemperature :=
  calculation setup

theorem solid_setup_realizes_shared_neutral_dislocation_configuration
    (framework : VectorCoulombGasFramework T)
    (setup : framework.SolidSetup) :
    framework.toNeutralDefectConfigurationContext
      |>.ScopedNeutralDefectConfigurationAt := by
  rcases setup with
    ⟨scope, _lattice, _continuum, _vectorGas, _radial, _angular,
      _equalInteractions, _unitBurgers, _neutrality, _phase, _bound,
      _rigidity, charges, _thermodynamics, _screening⟩
  exact
    framework.toNeutralDefectConfigurationContext
      |>.scope_and_neutral_pair_establish_scoped_configuration
        scope charges

theorem solid_setup_realizes_nonvacuous_neutral_dislocations
    (framework : VectorCoulombGasFramework T)
    (setup : framework.SolidSetup) :
    framework.toNeutralDefectConfigurationContext
      |>.NonvacuousNeutralDefectConfigurationAt :=
  framework.toNeutralDefectConfigurationContext
    |>.scoped_neutral_pair_exhibits_nonvacuous_configuration
      (framework.solid_setup_realizes_shared_neutral_dislocation_configuration
        setup)

/--
Young's solid-side vector-Burgers setup source-sensitively explains the
selected inhabited rank-two neutral pair. Angular screening and recursion
remain later paper-local stages.
-/
theorem
    solid_setup_realizes_source_structural_neutral_defect_configuration_explanation
    (framework : VectorCoulombGasFramework T)
    (setup : framework.SolidSetup) :
    framework.toNeutralDefectConfigurationContext
      |>.SourceStructuralNeutralDefectConfigurationExplanationAt
        .solidVectorBurgersPair
          (youngNeutralDefectDerivationObtains framework) := by
  exact
    framework.toNeutralDefectConfigurationContext
      |>.source_derivation_and_nonvacuous_neutral_configuration_realize_source_structural_neutral_defect_configuration_explanation
        .solidVectorBurgersPair
          (youngNeutralDefectDerivationObtains framework)
          setup
          (framework.solid_setup_realizes_nonvacuous_neutral_dislocations
            setup)

theorem solid_setup_realizes_shared_logarithmic_defect_thermodynamics
    (framework : VectorCoulombGasFramework T)
    (setup : framework.SolidSetup) :
    framework.toLogarithmicDefectThermodynamicsContext
      |>.ScopedLogarithmicDefectThermodynamicsAt := by
  rcases setup with
    ⟨scope, _lattice, _continuum, _vectorGas, _radial, _angular,
      _equalInteractions, _unitBurgers, _neutrality, _phase, _bound,
      _rigidity, _charges, thermodynamics, _screening⟩
  exact ⟨scope, thermodynamics.1, thermodynamics.2⟩

theorem solid_setup_realizes_nonvacuous_logarithmic_thermodynamics
    (framework : VectorCoulombGasFramework T)
    (setup : framework.SolidSetup) :
    framework.toLogarithmicDefectThermodynamicsContext
      |>.NonvacuousLogarithmicDefectThermodynamicsAt :=
  framework.toLogarithmicDefectThermodynamicsContext
    |>.scoped_logarithmic_thermodynamics_exhibits_nonvacuous_competition
      (framework.solid_setup_realizes_shared_logarithmic_defect_thermodynamics
        setup)

/--
Young's solid-side finite-core setup source-sensitively explains the selected
logarithmic competition. Angular screening and self-consistent recursions
remain later paper-local stages.
-/
theorem
    solid_setup_realizes_source_structural_logarithmic_defect_thermodynamics_explanation
    (framework : VectorCoulombGasFramework T)
    (setup : framework.SolidSetup) :
    framework.toLogarithmicDefectThermodynamicsContext
      |>.SourceStructuralLogarithmicDefectThermodynamicsExplanationAt
        .solidFiniteCoreCompetition
          (youngLogarithmicDefectDerivationObtains framework) := by
  exact
    framework.toLogarithmicDefectThermodynamicsContext
      |>.source_derivation_and_nonvacuous_logarithmic_thermodynamics_realize_source_structural_logarithmic_defect_thermodynamics_explanation
        .solidFiniteCoreCompetition
          (youngLogarithmicDefectDerivationObtains framework)
          setup
          (framework.solid_setup_realizes_nonvacuous_logarithmic_thermodynamics
            setup)

theorem solid_setup_realizes_shared_dipole_screening_response
    (framework : VectorCoulombGasFramework T)
    (setup : framework.SolidSetup) :
    framework.toDipoleScreeningResponseContext
      |>.ScopedDipoleScreeningResponseAt := by
  rcases setup with
    ⟨scope, _lattice, _continuum, _vectorGas, _radial, _angular,
      _equalInteractions, _unitBurgers, _neutrality, _phase, _bound,
      _rigidity, _charges, _thermodynamics, screening⟩
  exact
    ⟨scope, screening.1, screening.2.1, screening.2.2.1,
      screening.2.2.2⟩

theorem positive_solid_shell_realizes_nonvacuous_dipole_screening
    (framework : VectorCoulombGasFramework T)
    (setup : framework.SolidSetup)
    (measure : 0 < framework.dipoleShellMeasureValue)
    (density : 0 < framework.dipoleShellPairDensityValue)
    (polarizability : 0 < framework.dipoleShellPolarizabilityValue) :
    framework.toDipoleScreeningResponseContext
      |>.NonvacuousDipoleScreeningResponseAt :=
  framework.toDipoleScreeningResponseContext
    |>.scoped_positive_shell_realizes_nonvacuous_dipole_response
      (framework.solid_setup_realizes_shared_dipole_screening_response setup)
      measure density polarizability

/--
Young's solid setup and positive bound-dislocation shell source-sensitively
explain the selected strict binding weakening. The angular force,
pair-density integral, and recursion analysis remain paper-local.
-/
theorem
    positive_solid_shell_realizes_source_structural_dipole_screening_response_explanation
    (framework : VectorCoulombGasFramework T)
    (setup : framework.SolidSetup)
    (measure : 0 < framework.dipoleShellMeasureValue)
    (density : 0 < framework.dipoleShellPairDensityValue)
    (polarizability : 0 < framework.dipoleShellPolarizabilityValue) :
    framework.toDipoleScreeningResponseContext
      |>.SourceStructuralDipoleScreeningResponseExplanationAt
        .triangularBoundDislocationShell
          (youngDipoleScreeningDerivationObtains framework) := by
  exact
    framework.toDipoleScreeningResponseContext
      |>.source_derivation_and_nonvacuous_dipole_screening_realize_source_structural_dipole_screening_response_explanation
        .triangularBoundDislocationShell
          (youngDipoleScreeningDerivationObtains framework)
          ⟨setup, measure, density, polarizability⟩
          (framework.positive_solid_shell_realizes_nonvacuous_dipole_screening
            setup measure density polarizability)

def RecursionLocalSetup
    (framework : VectorCoulombGasFramework T) : Prop :=
  framework.toValidityContext.validAt
      framework.perturbativeDescription framework.diluteDislocationRegime /\
    framework.lowVectorChargeDensityAssumed
      framework.perturbativeDescription framework.diluteDislocationRegime /\
    framework.continuumApproximationAtLargeDistance
      framework.perturbativeDescription framework.diluteDislocationRegime /\
    framework.unitBurgersVectorsRetained framework.dislocation

def RecursionSetup (framework : VectorCoulombGasFramework T) : Prop :=
  framework.SolidSetup /\
    framework.RecursionLocalSetup

def selectedYoungRecursionFormulaReadout
    (framework : VectorCoulombGasFramework T) :
    YoungRecursionFormulaReadout where
  stiffness := framework.couplingValue framework.renormalizedCoupling
  fugacity := framework.couplingValue framework.dislocationFugacity
  inverseStiffnessScaleDerivative :=
    framework.inverseStiffnessScaleDerivativeValue
  fugacityScaleDerivative := framework.fugacityScaleDerivativeValue
  modifiedBesselI0 := framework.modifiedBesselI0Value
  modifiedBesselI1 := framework.modifiedBesselI1Value
  reducedX := framework.reducedXValue
  reducedY := framework.reducedYValue
  reducedXScaleDerivative := framework.reducedXScaleDerivativeValue
  reducedYScaleDerivative := framework.reducedYScaleDerivativeValue
  criticalAlpha := framework.criticalAlphaValue
  separatrixSlope := framework.separatrixSlopeValue

def EquationsTwentyFiveRecursionFormulaAt
    (framework : VectorCoulombGasFramework T) : Prop :=
  framework.selectedYoungRecursionFormulaReadout.EquationsTwentyFiveAt

def EquationsTwentySixThroughTwentyNineCriticalFormulaAt
    (framework : VectorCoulombGasFramework T) : Prop :=
  framework.selectedYoungRecursionFormulaReadout
    |>.EquationsTwentySixThroughTwentyNineAt

noncomputable def OriginalTriangularRecursionValuesAt
    (framework : VectorCoulombGasFramework T) : Prop :=
  let readout := framework.originalTriangularDefectReadout
  readout.dislocationFugacityValue =
      framework.couplingValue framework.dislocationFugacity ∧
    readout.triangularQuadraticFugacityCoefficientValue =
        2 * Real.pi *
          framework.modifiedBesselI0Value
            (Real.pi *
              framework.couplingValue framework.renormalizedCoupling) ∧
      readout.HasOriginalTriangularDefectMechanism

theorem solid_setup_and_recursion_local_setup_yield_recursion_setup
    (framework : VectorCoulombGasFramework T)
    (solidSetup : framework.SolidSetup)
    (localSetup : framework.RecursionLocalSetup) :
    framework.RecursionSetup :=
  ⟨solidSetup, localSetup⟩

def RecursionCalculation (framework : VectorCoulombGasFramework T) : Prop :=
  framework.RecursionSetup ->
    framework.couplingEquationMadeSelfConsistent
        framework.renormalizedCoupling /\
      framework.fugacityEquationMadeSelfConsistent
        framework.dislocationFugacity /\
      framework.twoUnitBurgersVectorsFormThirdUnitVector
        framework.dislocation /\
      framework.physicalTriangularRecursionRelationsDerived
        framework.renormalizedCoupling framework.dislocationFugacity /\
      framework.generalVectorGasRecursionRelationsDerived
        framework.radialInteraction framework.angularInteraction
        framework.renormalizedCoupling framework.dislocationFugacity /\
      framework.physicalRecursionRecoveredFromGeneralCase
        framework.radialInteraction framework.angularInteraction /\
      framework.EquationsTwentyFiveRecursionFormulaAt /\
      framework.OriginalTriangularRecursionValuesAt

theorem self_consistent_screening_yields_physical_and_general_recursions
    (framework : VectorCoulombGasFramework T)
    (setup : framework.RecursionSetup)
    (calculation : framework.RecursionCalculation) :
    framework.couplingEquationMadeSelfConsistent
        framework.renormalizedCoupling /\
      framework.fugacityEquationMadeSelfConsistent
        framework.dislocationFugacity /\
      framework.twoUnitBurgersVectorsFormThirdUnitVector
        framework.dislocation /\
      framework.physicalTriangularRecursionRelationsDerived
        framework.renormalizedCoupling framework.dislocationFugacity /\
      framework.generalVectorGasRecursionRelationsDerived
        framework.radialInteraction framework.angularInteraction
        framework.renormalizedCoupling framework.dislocationFugacity /\
      framework.physicalRecursionRecoveredFromGeneralCase
        framework.radialInteraction framework.angularInteraction :=
  by
    rcases calculation setup with
      ⟨coupling, fugacity, composite, physical, general, recovered,
        _formula, _originalGeometry⟩
    exact ⟨coupling, fugacity, composite, physical, general, recovered⟩

theorem recursion_calculation_retains_equations_twenty_five_a_and_b
    (framework : VectorCoulombGasFramework T)
    (setup : framework.RecursionSetup)
    (calculation : framework.RecursionCalculation) :
    framework.EquationsTwentyFiveRecursionFormulaAt := by
  rcases calculation setup with
    ⟨_coupling, _fugacity, _composite, _physical, _general, _recovered,
      formulas, _originalGeometry⟩
  exact formulas

theorem recursion_route_retains_triangular_burgers_fusion_and_genuine_quadratic_channel
    (framework : VectorCoulombGasFramework T)
    (setup : framework.RecursionSetup)
    (calculation : framework.RecursionCalculation) :
    framework.OriginalTriangularRecursionValuesAt := by
  exact (calculation setup).2.2.2.2.2.2.2

def FlowCalculation (framework : VectorCoulombGasFramework T) : Prop :=
  framework.physicalTriangularRecursionRelationsDerived
      framework.renormalizedCoupling framework.dislocationFugacity ->
    framework.couplingFlowsToZero
        framework.dislocationFugacity framework.lowTemperature /\
      framework.couplingFlowsLarge
        framework.dislocationFugacity framework.aboveTransition /\
      framework.couplingFlowsToZero
        framework.renormalizedCoupling framework.aboveTransition

def UnbindingBridge (framework : VectorCoulombGasFramework T) : Prop :=
  framework.couplingFlowsLarge
      framework.dislocationFugacity framework.aboveTransition ->
    framework.couplingFlowsToZero
        framework.renormalizedCoupling framework.aboveTransition ->
      framework.defectPairsUnbind
          framework.dislocation framework.aboveTransition /\
        framework.freeDefectsPermitShearRelaxation
          framework.dislocation framework.aboveTransition /\
        framework.elasticModulusZero framework.shearModulus
          framework.orientationalLiquidCrystal framework.aboveTransition /\
        framework.exponentialDecay framework.positionalCorrelation
          framework.orientationalLiquidCrystal framework.aboveTransition /\
        framework.powerLawDecay framework.angularCorrelation
          framework.orientationalLiquidCrystal framework.aboveTransition /\
        framework.phaseOccursIn framework.orientationalLiquidCrystal
          framework.aboveTransition

theorem solid_and_flow_realize_shared_bound_defect_phase
    (framework : VectorCoulombGasFramework T)
    (solidSetup : framework.SolidSetup)
    (recursionSetup : framework.RecursionSetup)
    (recursionCalculation : framework.RecursionCalculation)
    (flowCalculation : framework.FlowCalculation) :
    framework.toDefectUnbindingTransitionContext
      |>.SelectedBoundDefectPhaseAt framework.defectUnbindingModel := by
  have recursions :=
    framework.self_consistent_screening_yields_physical_and_general_recursions
      recursionSetup recursionCalculation
  have flow := flowCalculation recursions.2.2.2.1
  let shared := framework.toDefectUnbindingTransitionContext
  apply
    shared.selected_semantics_and_context_bound_phase_establish_model_bound_phase
      framework.defect_unbinding_model_retains_paper_semantics
  exact
    ⟨solidSetup.1, solidSetup.2.2.2.2.2.2.2.2.2.1,
      solidSetup.2.2.2.2.2.2.2.2.2.2.1, flow.1,
      solidSetup.2.2.2.2.2.2.2.2.2.2.2.1⟩

theorem recursion_flow_realizes_shared_unbinding_calculation
    (framework : VectorCoulombGasFramework T)
    (recursionSetup : framework.RecursionSetup)
    (recursionCalculation : framework.RecursionCalculation)
    (flowCalculation : framework.FlowCalculation) :
    framework.toDefectUnbindingTransitionContext
      |>.UnbindingFlowCalculationAt framework.defectUnbindingModel := by
  have recursions :=
    framework.self_consistent_screening_yields_physical_and_general_recursions
      recursionSetup recursionCalculation
  have flow := flowCalculation recursions.2.2.2.1
  exact ⟨flow.2.1, flow.2.2⟩

theorem paper_bridge_realizes_shared_unbinding_interpretation
    (framework : VectorCoulombGasFramework T)
    (bridge : framework.UnbindingBridge) :
    framework.toDefectUnbindingTransitionContext
      |>.UnbindingInterpretationBridgeAt framework.defectUnbindingModel := by
  intro fugacityGrowth stiffnessLoss
  have result := bridge fugacityGrowth stiffnessLoss
  exact ⟨result.1, result.2.2.2.2.2, result.2.2.1⟩

theorem young_inputs_make_shared_unbinding_route_applicable
    (framework : VectorCoulombGasFramework T)
    (solidSetup : framework.SolidSetup)
    (recursionSetup : framework.RecursionSetup)
    (recursionCalculation : framework.RecursionCalculation)
    (flowCalculation : framework.FlowCalculation)
    (bridge : framework.UnbindingBridge) :
    framework.toDefectUnbindingTransitionContext
      |>.DefectUnbindingRouteApplicableAt framework.defectUnbindingModel := by
  let shared := framework.toDefectUnbindingTransitionContext
  exact
    shared.setup_calculation_and_bridge_make_unbinding_route_applicable
      (framework.solid_and_flow_realize_shared_bound_defect_phase
        solidSetup recursionSetup recursionCalculation flowCalculation)
      (framework.recursion_flow_realizes_shared_unbinding_calculation
        recursionSetup recursionCalculation flowCalculation)
      (framework.paper_bridge_realizes_shared_unbinding_interpretation bridge)

theorem young_route_realizes_shared_defect_unbinding_transition
    (framework : VectorCoulombGasFramework T)
    (solidSetup : framework.SolidSetup)
    (recursionSetup : framework.RecursionSetup)
    (recursionCalculation : framework.RecursionCalculation)
    (flowCalculation : framework.FlowCalculation)
    (bridge : framework.UnbindingBridge) :
    framework.toDefectUnbindingTransitionContext
      |>.EstablishedDefectUnbindingTransitionAt
        framework.defectUnbindingModel := by
  let shared := framework.toDefectUnbindingTransitionContext
  exact
    shared.applicable_route_establishes_defect_unbinding_transition
      (framework.young_inputs_make_shared_unbinding_route_applicable
        solidSetup recursionSetup recursionCalculation flowCalculation bridge)

theorem young_route_exhibits_nonvacuous_shared_defect_unbinding_transition
    (framework : VectorCoulombGasFramework T)
    (solidSetup : framework.SolidSetup)
    (recursionSetup : framework.RecursionSetup)
    (recursionCalculation : framework.RecursionCalculation)
    (flowCalculation : framework.FlowCalculation)
    (bridge : framework.UnbindingBridge) :
    framework.defectUnbindingModel
      |>.NonvacuousDefectUnbindingTransitionAt :=
  framework.toDefectUnbindingTransitionContext
    |>.established_transition_exhibits_nonvacuous_defect_unbinding_transition
      (framework
        |>.young_route_realizes_shared_defect_unbinding_transition
          solidSetup recursionSetup recursionCalculation flowCalculation bridge)

/--
Young's neutral vector Coulomb gas, screened finite-core thermodynamics, and
self-consistent radial/angular recursion remain distinct selected objects.
-/
def selectedNeutralLogarithmicDislocationHandoff
    (framework : VectorCoulombGasFramework T) :
    PhysicsLogic.Framework.NeutralLogarithmicDefectUnbindingHandoff
      T.Description T.Phase T.Regime T.Defect T.Defect T.Defect T.Coupling
    where
  neutralConfiguration := framework.toNeutralDefectConfigurationContext
  thermodynamics := framework.toLogarithmicDefectThermodynamicsContext
  transitionModel := framework.defectUnbindingModel
  neutralDefectMatchesThermodynamicSpeciesAt :=
    fun neutral thermodynamic => neutral = thermodynamic
  thermodynamicSpeciesMatchesUnbindingDefectAt :=
    fun thermodynamic dislocation => thermodynamic = dislocation
  neutralLogarithmicUnbindingCalculationAt :=
    fun neutral thermodynamics transition =>
      neutral.chargeRank = 2 ∧
        neutral.charges = framework.selectedBurgersCharges ∧
          thermodynamics.coreEnergy = framework.dislocationCoreEnergyValue ∧
            thermodynamics.bareBindingCoefficient =
                framework.bareDislocationBindingCoefficientValue ∧
              thermodynamics.screenedBindingCoefficient =
                  framework.screenedDislocationBindingCoefficientValue ∧
                transition.orderedRegime = framework.lowTemperature ∧
                  transition.unboundRegime = framework.aboveTransition ∧
                    framework.SolidSetup ∧
                      framework.RecursionSetup ∧
                        framework.RecursionCalculation ∧
                          framework.FlowCalculation ∧
                            framework.UnbindingBridge ∧
                              framework.physicalTriangularRecursionRelationsDerived
                                framework.renormalizedCoupling
                                  framework.dislocationFugacity ∧
                                framework.generalVectorGasRecursionRelationsDerived
                                  framework.radialInteraction
                                    framework.angularInteraction
                                      framework.renormalizedCoupling
                                        framework.dislocationFugacity ∧
                                  framework.physicalRecursionRecoveredFromGeneralCase
                                    framework.radialInteraction
                                      framework.angularInteraction ∧
                                    framework.EquationsTwentyFiveRecursionFormulaAt

/-- Typed source token for Young's cross-stage vector-gas composition. -/
inductive YoungDefectCompositionDerivation where
  | neutralLogarithmicSelfConsistentVectorGasHandoff
deriving DecidableEq, Repr

/--
The cross-stage source token retains Young's solid setup, physical and
general vector-gas recursions, their recovery relation, equations (25), and
the separate unbinding bridge. It is not reconstructed from shared endpoints.
-/
def youngDefectCompositionDerivationObtains
    (framework : VectorCoulombGasFramework T) :
    YoungDefectCompositionDerivation -> Prop
  | .neutralLogarithmicSelfConsistentVectorGasHandoff =>
      framework.SolidSetup ∧
        framework.RecursionSetup ∧
          framework.RecursionCalculation ∧
            framework.FlowCalculation ∧
              framework.UnbindingBridge ∧
                framework.physicalTriangularRecursionRelationsDerived
                  framework.renormalizedCoupling
                    framework.dislocationFugacity ∧
                  framework.generalVectorGasRecursionRelationsDerived
                    framework.radialInteraction framework.angularInteraction
                      framework.renormalizedCoupling
                        framework.dislocationFugacity ∧
                    framework.physicalRecursionRecoveredFromGeneralCase
                      framework.radialInteraction framework.angularInteraction ∧
                      framework.EquationsTwentyFiveRecursionFormulaAt

/--
The original self-consistent vector-gas derivation composes actual neutral
Burgers pairs and screened logarithmic thermodynamics with both the physical
and general radial/angular recursions, the displayed equations (25), and the
separate phase-interpretation bridge.
-/
theorem
    self_consistent_vector_gas_realizes_composed_defect_unbinding
    (framework : VectorCoulombGasFramework T)
    (solidSetup : framework.SolidSetup)
    (recursionSetup : framework.RecursionSetup)
    (recursionCalculation : framework.RecursionCalculation)
    (flowCalculation : framework.FlowCalculation)
    (bridge : framework.UnbindingBridge) :
    framework.selectedNeutralLogarithmicDislocationHandoff
      |>.NonvacuousNeutralThermodynamicsGroundedDefectUnbindingAt := by
  have recursions :=
    framework.self_consistent_screening_yields_physical_and_general_recursions
      recursionSetup recursionCalculation
  have formulas :=
    framework.recursion_calculation_retains_equations_twenty_five_a_and_b
      recursionSetup recursionCalculation
  let handoff := framework.selectedNeutralLogarithmicDislocationHandoff
  apply
    handoff
      |>.neutral_thermodynamics_handoff_and_unbinding_transition_realize_composition
  · exact framework.solid_setup_realizes_nonvacuous_neutral_dislocations solidSetup
  · exact
      framework.solid_setup_realizes_nonvacuous_logarithmic_thermodynamics
        solidSetup
  · constructor
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        solidSetup, recursionSetup, recursionCalculation, flowCalculation,
        bridge, recursions.2.2.2.1, recursions.2.2.2.2.1,
        recursions.2.2.2.2.2, formulas⟩
  · exact
      framework.young_route_exhibits_nonvacuous_shared_defect_unbinding_transition
        solidSetup recursionSetup recursionCalculation flowCalculation bridge

/--
Young's self-consistent recursion and flow route realizes the shared
mechanistic explanation of defect unbinding and rigidity loss. Coulomb-gas
and correlation semantics remain paper-local.
-/
theorem young_route_realizes_mechanistic_defect_unbinding_explanation
    (framework : VectorCoulombGasFramework T)
    (solidSetup : framework.SolidSetup)
    (recursionSetup : framework.RecursionSetup)
    (recursionCalculation : framework.RecursionCalculation)
    (flowCalculation : framework.FlowCalculation)
    (bridge : framework.UnbindingBridge) :
    framework.defectUnbindingModel
      |>.DirectMechanisticDefectUnbindingExplanationAt :=
  framework.toDefectUnbindingTransitionContext
    |>.established_transition_realizes_mechanistic_explanation
      (framework
        |>.young_route_realizes_shared_defect_unbinding_transition
          solidSetup recursionSetup recursionCalculation flowCalculation
            bridge)

theorem established_young_transition_realizes_every_shared_claim
    (framework : VectorCoulombGasFramework T)
    (established :
      framework.toDefectUnbindingTransitionContext
        |>.EstablishedDefectUnbindingTransitionAt
          framework.defectUnbindingModel) :
    ∀ claim,
      framework.toDefectUnbindingTransitionContext
        |>.DefectUnbindingClaimHoldsAt
          framework.defectUnbindingModel claim :=
  framework.toDefectUnbindingTransitionContext
    |>.established_transition_realizes_every_shared_claim
      framework.defectUnbindingModel established

/--
The triangular lattice, continuum elasticity, and vector-Coulomb-gas
description ground the exact model once the ordered bound-dislocation phase is
inhabited, without assuming the unbinding flow, bridge, or transition.
-/
theorem defect_unbinding_model_inputs_establish_theory_model_grounding
    (framework : VectorCoulombGasFramework T)
    (selectedBoundPhase :
      framework.toDefectUnbindingTransitionContext
        |>.SelectedBoundDefectPhaseAt framework.defectUnbindingModel)
    (lattice : framework.latticeSelected framework.triangularLattice)
    (continuum :
      framework.continuumElasticityDescription
        framework.longDistanceDescription framework.triangularLattice)
    (gas :
      framework.vectorCoulombGasDescription
        framework.longDistanceDescription framework.dislocation) :
    framework.toDefectUnbindingTransitionContext
      |>.TheoryModelGroundingAt
        framework.toDefectUnbindingInterpretation
        .vectorCoulombGasMeltingTheory
        .selectedTriangularTwoDimensionalSolid
        framework.defectUnbindingModel := by
  have theoryUse :
      framework.toDefectUnbindingInterpretation
        |>.theoryUsesDefectUnbindingModel
          .vectorCoulombGasMeltingTheory framework.defectUnbindingModel :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      lattice, continuum, gas⟩
  have represents :
      framework.toDefectUnbindingInterpretation
        |>.defectUnbindingModelRepresentsWorld
          framework.defectUnbindingModel
          .selectedTriangularTwoDimensionalSolid :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      lattice, continuum, gas⟩
  apply
    framework.toDefectUnbindingTransitionContext
      |>.theory_model_inputs_establish_grounding
        framework.toDefectUnbindingInterpretation
        selectedBoundPhase
        theoryUse represents
  · intro _claim modelConclusion
    exact modelConclusion
  · intro _claim modelConclusion
    exact modelConclusion

theorem young_route_establishes_theory_model_grounded_transition
    (framework : VectorCoulombGasFramework T)
    (solidSetup : framework.SolidSetup)
    (recursionSetup : framework.RecursionSetup)
    (recursionCalculation : framework.RecursionCalculation)
    (flowCalculation : framework.FlowCalculation)
    (bridge : framework.UnbindingBridge) :
    framework.toDefectUnbindingTransitionContext
      |>.TheoryModelGroundedDefectUnbindingTransitionAt
        framework.toDefectUnbindingInterpretation
        .vectorCoulombGasMeltingTheory
        .selectedTriangularTwoDimensionalSolid
        framework.defectUnbindingModel := by
  have established :=
    framework.young_route_realizes_shared_defect_unbinding_transition
      solidSetup recursionSetup recursionCalculation flowCalculation bridge
  exact
    framework.toDefectUnbindingTransitionContext
      |>.established_transition_and_grounding_establish_grounded_transition
        framework.toDefectUnbindingInterpretation established
        (framework
          |>.defect_unbinding_model_inputs_establish_theory_model_grounding
            (framework.solid_and_flow_realize_shared_bound_defect_phase
              solidSetup recursionSetup recursionCalculation flowCalculation)
            solidSetup.2.1 solidSetup.2.2.1 solidSetup.2.2.2.1)

theorem grounded_young_transition_transfers_every_shared_claim
    (framework : VectorCoulombGasFramework T)
    (solidSetup : framework.SolidSetup)
    (recursionSetup : framework.RecursionSetup)
    (recursionCalculation : framework.RecursionCalculation)
    (flowCalculation : framework.FlowCalculation)
    (bridge : framework.UnbindingBridge) :
    ∀ claim,
      (framework.toDefectUnbindingTransitionContext
        |>.toTheoryModelContext
          framework.toDefectUnbindingInterpretation
        |>.theoryEntails
          (PhysicsLogic.Framework.defectUnbindingTheoryAt
            YoungMeltingTheory.vectorCoulombGasMeltingTheory
            framework.defectUnbindingModel)
          claim ()) ∧
        (framework.toDefectUnbindingTransitionContext
          |>.toTheoryModelContext
            framework.toDefectUnbindingInterpretation
          |>.trueIn
            (PhysicsLogic.Framework.defectUnbindingWorldAt
              YoungMeltingWorld.selectedTriangularTwoDimensionalSolid
              framework.defectUnbindingModel)
            claim ()) := by
  have grounded :=
    framework.young_route_establishes_theory_model_grounded_transition
      solidSetup recursionSetup recursionCalculation flowCalculation bridge
  exact
    framework.toDefectUnbindingTransitionContext
      |>.grounded_transition_transfers_all_claims_to_theory_and_world
        framework.toDefectUnbindingInterpretation grounded

theorem recursion_instability_yields_the_nonrigid_orientational_phase
    (framework : VectorCoulombGasFramework T)
    (solidSetup : framework.SolidSetup)
    (recursionSetup : framework.RecursionSetup)
    (recursionCalculation : framework.RecursionCalculation)
    (flowCalculation : framework.FlowCalculation)
    (bridge : framework.UnbindingBridge) :
    framework.defectPairsUnbind
        framework.dislocation framework.aboveTransition /\
      framework.freeDefectsPermitShearRelaxation
        framework.dislocation framework.aboveTransition /\
      framework.elasticModulusZero framework.shearModulus
        framework.orientationalLiquidCrystal framework.aboveTransition /\
      framework.exponentialDecay framework.positionalCorrelation
        framework.orientationalLiquidCrystal framework.aboveTransition /\
      framework.powerLawDecay framework.angularCorrelation
        framework.orientationalLiquidCrystal framework.aboveTransition /\
      framework.phaseOccursIn framework.orientationalLiquidCrystal
        framework.aboveTransition := by
  have shared :=
    framework.young_route_realizes_shared_defect_unbinding_transition
      solidSetup recursionSetup recursionCalculation flowCalculation bridge
  have sharedResult :=
    framework.toDefectUnbindingTransitionContext
      |>.established_transition_exposes_unbound_nonrigid_phase shared
  have flow :=
    framework.recursion_flow_realizes_shared_unbinding_calculation
      recursionSetup recursionCalculation flowCalculation
  have localResult := bridge flow.1 flow.2
  exact
    ⟨sharedResult.1, localResult.2.1, sharedResult.2.2,
      localResult.2.2.2.1, localResult.2.2.2.2.1,
      sharedResult.2.1⟩

theorem
    recursion_result_flow_and_unbinding_bridge_yield_the_nonrigid_orientational_phase
    (framework : VectorCoulombGasFramework T)
    (recursions :
      framework.couplingEquationMadeSelfConsistent
          framework.renormalizedCoupling /\
        framework.fugacityEquationMadeSelfConsistent
          framework.dislocationFugacity /\
        framework.twoUnitBurgersVectorsFormThirdUnitVector
          framework.dislocation /\
        framework.physicalTriangularRecursionRelationsDerived
          framework.renormalizedCoupling framework.dislocationFugacity /\
        framework.generalVectorGasRecursionRelationsDerived
          framework.radialInteraction framework.angularInteraction
          framework.renormalizedCoupling framework.dislocationFugacity /\
        framework.physicalRecursionRecoveredFromGeneralCase
          framework.radialInteraction framework.angularInteraction)
    (flowCalculation : framework.FlowCalculation)
    (bridge : framework.UnbindingBridge) :
    framework.defectPairsUnbind
        framework.dislocation framework.aboveTransition /\
      framework.freeDefectsPermitShearRelaxation
        framework.dislocation framework.aboveTransition /\
      framework.elasticModulusZero framework.shearModulus
        framework.orientationalLiquidCrystal framework.aboveTransition /\
      framework.exponentialDecay framework.positionalCorrelation
        framework.orientationalLiquidCrystal framework.aboveTransition /\
      framework.powerLawDecay framework.angularCorrelation
        framework.orientationalLiquidCrystal framework.aboveTransition /\
      framework.phaseOccursIn framework.orientationalLiquidCrystal
        framework.aboveTransition := by
  have flow := flowCalculation recursions.2.2.2.1
  exact bridge flow.2.1 flow.2.2

def CriticalBehaviorCalculation
    (framework : VectorCoulombGasFramework T) : Prop :=
  framework.physicalTriangularRecursionRelationsDerived
      framework.renormalizedCoupling framework.dislocationFugacity ->
    framework.generalVectorGasRecursionRelationsDerived
      framework.radialInteraction framework.angularInteraction
      framework.renormalizedCoupling framework.dislocationFugacity ->
    framework.criticalCouplingHasFiniteUniversalValue
        framework.renormalizedCoupling framework.twoOverPi /\
      framework.criticalApproachHasExponent
        framework.renormalizedCoupling framework.physicalExponent /\
      framework.exponentVariesWithInteractionRatio
        framework.radialInteraction framework.angularInteraction /\
      framework.shearAndBulkApproachWithSameExponent
        framework.shearModulus framework.bulkModulus
        framework.physicalExponent /\
      framework.criticalElasticModuliFiniteAndNonuniversal
        framework.shearModulus framework.bulkModulus /\
      framework.universalInverseElasticRelationAtTransition
        framework.shearModulus framework.bulkModulus /\
      framework.correlationLengthHasEssentialSingularity
        framework.criticalRegion /\
      framework.freeEnergyHasOnlyEssentialSingularity
        framework.criticalRegion /\
      framework.EquationsTwentySixThroughTwentyNineCriticalFormulaAt /\
      framework.originalMeltingCriticalScopeReadout.HasPrintedEqualForceCriticalExponent /\
        framework.originalMeltingCriticalScopeReadout.HasDislocationDrivenShearLoss /\
          framework.originalMeltingCriticalScopeReadout.HasVacancyCorrectedTrueBulkModulus

theorem separatrix_and_elastic_response_yield_critical_behavior
    (framework : VectorCoulombGasFramework T)
    (recursionSetup : framework.RecursionSetup)
    (recursionCalculation : framework.RecursionCalculation)
    (calculation : framework.CriticalBehaviorCalculation) :
    framework.criticalCouplingHasFiniteUniversalValue
        framework.renormalizedCoupling framework.twoOverPi /\
      framework.criticalApproachHasExponent
        framework.renormalizedCoupling framework.physicalExponent /\
      framework.exponentVariesWithInteractionRatio
        framework.radialInteraction framework.angularInteraction /\
      framework.shearAndBulkApproachWithSameExponent
        framework.shearModulus framework.bulkModulus
        framework.physicalExponent /\
      framework.criticalElasticModuliFiniteAndNonuniversal
        framework.shearModulus framework.bulkModulus /\
      framework.universalInverseElasticRelationAtTransition
        framework.shearModulus framework.bulkModulus /\
      framework.correlationLengthHasEssentialSingularity
        framework.criticalRegion /\
      framework.freeEnergyHasOnlyEssentialSingularity
        framework.criticalRegion := by
  have recursions :=
    framework.self_consistent_screening_yields_physical_and_general_recursions
      recursionSetup recursionCalculation
  rcases calculation recursions.2.2.2.1 recursions.2.2.2.2.1 with
    ⟨criticalValue, exponent, ratio, elasticApproach, finiteModuli,
      inverseRelation, correlationLength, freeEnergy, _formula,
      _originalExponent, _originalShear, _originalBulk⟩
  exact
    ⟨criticalValue, exponent, ratio, elasticApproach, finiteModuli,
      inverseRelation, correlationLength, freeEnergy⟩

theorem recursion_result_and_critical_calculation_yield_critical_behavior
    (framework : VectorCoulombGasFramework T)
    (recursions :
      framework.couplingEquationMadeSelfConsistent
          framework.renormalizedCoupling /\
        framework.fugacityEquationMadeSelfConsistent
          framework.dislocationFugacity /\
        framework.twoUnitBurgersVectorsFormThirdUnitVector
          framework.dislocation /\
        framework.physicalTriangularRecursionRelationsDerived
          framework.renormalizedCoupling framework.dislocationFugacity /\
        framework.generalVectorGasRecursionRelationsDerived
          framework.radialInteraction framework.angularInteraction
          framework.renormalizedCoupling framework.dislocationFugacity /\
        framework.physicalRecursionRecoveredFromGeneralCase
          framework.radialInteraction framework.angularInteraction)
    (calculation : framework.CriticalBehaviorCalculation) :
    framework.criticalCouplingHasFiniteUniversalValue
        framework.renormalizedCoupling framework.twoOverPi /\
      framework.criticalApproachHasExponent
        framework.renormalizedCoupling framework.physicalExponent /\
      framework.exponentVariesWithInteractionRatio
        framework.radialInteraction framework.angularInteraction /\
      framework.shearAndBulkApproachWithSameExponent
        framework.shearModulus framework.bulkModulus
        framework.physicalExponent /\
      framework.criticalElasticModuliFiniteAndNonuniversal
        framework.shearModulus framework.bulkModulus /\
      framework.universalInverseElasticRelationAtTransition
        framework.shearModulus framework.bulkModulus /\
      framework.correlationLengthHasEssentialSingularity
        framework.criticalRegion /\
      framework.freeEnergyHasOnlyEssentialSingularity
        framework.criticalRegion :=
  by
    rcases calculation recursions.2.2.2.1 recursions.2.2.2.2.1 with
      ⟨criticalValue, exponent, ratio, elasticApproach, finiteModuli,
        inverseRelation, correlationLength, freeEnergy, _formula,
        _originalExponent, _originalShear, _originalBulk⟩
    exact
      ⟨criticalValue, exponent, ratio, elasticApproach, finiteModuli,
        inverseRelation, correlationLength, freeEnergy⟩

theorem
    critical_calculation_retains_equations_twenty_six_through_twenty_nine
    (framework : VectorCoulombGasFramework T)
    (recursions :
      framework.couplingEquationMadeSelfConsistent
          framework.renormalizedCoupling /\
        framework.fugacityEquationMadeSelfConsistent
          framework.dislocationFugacity /\
        framework.twoUnitBurgersVectorsFormThirdUnitVector
          framework.dislocation /\
        framework.physicalTriangularRecursionRelationsDerived
          framework.renormalizedCoupling framework.dislocationFugacity /\
        framework.generalVectorGasRecursionRelationsDerived
          framework.radialInteraction framework.angularInteraction
          framework.renormalizedCoupling framework.dislocationFugacity /\
        framework.physicalRecursionRecoveredFromGeneralCase
          framework.radialInteraction framework.angularInteraction)
    (calculation : framework.CriticalBehaviorCalculation) :
    framework.EquationsTwentySixThroughTwentyNineCriticalFormulaAt := by
  rcases calculation recursions.2.2.2.1 recursions.2.2.2.2.1 with
    ⟨_criticalValue, _exponent, _ratio, _elasticApproach, _finiteModuli,
      _inverseRelation, _correlationLength, _freeEnergy, formulas,
      _originalExponent, _originalShear, _originalBulk⟩
  exact formulas

theorem critical_route_retains_original_exponent_shear_loss_and_true_bulk_correction
    (framework : VectorCoulombGasFramework T)
    (recursions :
      framework.couplingEquationMadeSelfConsistent
          framework.renormalizedCoupling /\
        framework.fugacityEquationMadeSelfConsistent
          framework.dislocationFugacity /\
        framework.twoUnitBurgersVectorsFormThirdUnitVector
          framework.dislocation /\
        framework.physicalTriangularRecursionRelationsDerived
          framework.renormalizedCoupling framework.dislocationFugacity /\
        framework.generalVectorGasRecursionRelationsDerived
          framework.radialInteraction framework.angularInteraction
          framework.renormalizedCoupling framework.dislocationFugacity /\
        framework.physicalRecursionRecoveredFromGeneralCase
          framework.radialInteraction framework.angularInteraction)
    (calculation : framework.CriticalBehaviorCalculation) :
    framework.originalMeltingCriticalScopeReadout.HasPrintedEqualForceCriticalExponent /\
      framework.originalMeltingCriticalScopeReadout.HasDislocationDrivenShearLoss /\
        framework.originalMeltingCriticalScopeReadout.HasVacancyCorrectedTrueBulkModulus := by
  exact
    (calculation recursions.2.2.2.1 recursions.2.2.2.2.1).2.2.2.2.2.2.2.2.2

def PeriodicSubstrateSetup
    (framework : VectorCoulombGasFramework T) : Prop :=
  framework.periodicSubstrateSelected
      framework.periodicSubstrateDescription /\
    framework.substrateAppliesOrientationalBias
      framework.periodicSubstrateDescription /\
    Not (framework.substratePinsTranslationalDegreesOfFreedom
      framework.periodicSubstrateDescription) /\
    framework.threeElasticConstantsDescribeSubstrate
      framework.shearModulus framework.bulkModulus
      framework.substrateRotationalModulus
      framework.periodicSubstrateDescription /\
    framework.dislocationHamiltonianHasVectorGasForm
      framework.periodicSubstrateDescription
      framework.radialInteraction framework.angularInteraction /\
    Not (framework.interactionsEqual
      framework.radialInteraction framework.angularInteraction
      framework.periodicSubstrateDescription)

def PeriodicSubstrateCalculation
    (framework : VectorCoulombGasFramework T) : Prop :=
  framework.PeriodicSubstrateSetup ->
    framework.periodicSubstrateRecursionRelationsDerived
      framework.periodicSubstrateDescription
      framework.radialInteraction framework.angularInteraction
      framework.renormalizedCoupling framework.dislocationFugacity

theorem periodic_substrate_elasticity_independently_yields_recursions
    (framework : VectorCoulombGasFramework T)
    (setup : framework.PeriodicSubstrateSetup)
    (calculation : framework.PeriodicSubstrateCalculation) :
    framework.periodicSubstrateRecursionRelationsDerived
      framework.periodicSubstrateDescription
      framework.radialInteraction framework.angularInteraction
      framework.renormalizedCoupling framework.dislocationFugacity :=
  calculation setup

def PeriodicSubstrateConsistencyBridge
    (framework : VectorCoulombGasFramework T) : Prop :=
  framework.generalVectorGasRecursionRelationsDerived
      framework.radialInteraction framework.angularInteraction
      framework.renormalizedCoupling framework.dislocationFugacity ->
    framework.periodicSubstrateRecursionRelationsDerived
      framework.periodicSubstrateDescription
      framework.radialInteraction framework.angularInteraction
      framework.renormalizedCoupling framework.dislocationFugacity ->
    framework.periodicSubstrateDerivationGivesSameRecursions
      framework.periodicSubstrateDescription
      framework.radialInteraction framework.angularInteraction
      framework.renormalizedCoupling framework.dislocationFugacity

theorem periodic_substrate_derivation_checks_general_vector_gas_recursions
    (framework : VectorCoulombGasFramework T)
    (generalRecursions :
      framework.generalVectorGasRecursionRelationsDerived
        framework.radialInteraction framework.angularInteraction
        framework.renormalizedCoupling framework.dislocationFugacity)
    (substrateRecursions :
      framework.periodicSubstrateRecursionRelationsDerived
        framework.periodicSubstrateDescription
        framework.radialInteraction framework.angularInteraction
        framework.renormalizedCoupling framework.dislocationFugacity)
    (bridge : framework.PeriodicSubstrateConsistencyBridge) :
    framework.periodicSubstrateDerivationGivesSameRecursions
      framework.periodicSubstrateDescription
      framework.radialInteraction framework.angularInteraction
      framework.renormalizedCoupling framework.dislocationFugacity :=
  bridge generalRecursions substrateRecursions

def ScopeSetup (framework : VectorCoulombGasFramework T) : Prop :=
  framework.toValidityContext.validAt
      framework.perturbativeDescription framework.diluteDislocationRegime /\
    framework.lowVectorChargeDensityAssumed
      framework.perturbativeDescription framework.diluteDislocationRegime /\
    framework.continuumApproximationAtLargeDistance
      framework.perturbativeDescription framework.diluteDislocationRegime

theorem recursion_setup_yields_scope_setup
    (framework : VectorCoulombGasFramework T)
    (recursionSetup : framework.RecursionSetup) :
    framework.ScopeSetup :=
  ⟨recursionSetup.2.1, recursionSetup.2.2.1,
    recursionSetup.2.2.2.1⟩

def ScopeAssessment (framework : VectorCoulombGasFramework T) : Prop :=
  Not (framework.squareLatticeCalculationComplete
      framework.squareLattice) /\
    Not (framework.largerBurgersVectorsAffectCriticalResults
      framework.dislocation) /\
    Not (framework.diluteInitialDensityGuaranteedForRealSolid
      framework.dislocation) /\
    Not (framework.alternateHighDensityFlowExcluded
      framework.perturbativeDescription) /\
    framework.discussionRestrictedToSolidSideThroughTransition
      framework.longDistanceDescription /\
    Not (framework.higherDisclinationTransitionAnalyzed
      framework.disclination) /\
    framework.originalMeltingCriticalScopeReadout.HasRestrictedSolidSideScope

theorem paper_scope_retains_caveats_and_the_unanalyzed_second_transition
    (framework : VectorCoulombGasFramework T)
    (scopeSetup : framework.ScopeSetup)
    (assessment : framework.ScopeAssessment) :
    framework.toValidityContext.validAt
        framework.perturbativeDescription framework.diluteDislocationRegime /\
      framework.lowVectorChargeDensityAssumed
        framework.perturbativeDescription framework.diluteDislocationRegime /\
      framework.continuumApproximationAtLargeDistance
        framework.perturbativeDescription framework.diluteDislocationRegime /\
      Not (framework.squareLatticeCalculationComplete
        framework.squareLattice) /\
      Not (framework.largerBurgersVectorsAffectCriticalResults
        framework.dislocation) /\
      Not (framework.diluteInitialDensityGuaranteedForRealSolid
        framework.dislocation) /\
      Not (framework.alternateHighDensityFlowExcluded
        framework.perturbativeDescription) /\
      framework.discussionRestrictedToSolidSideThroughTransition
        framework.longDistanceDescription /\
      Not (framework.higherDisclinationTransitionAnalyzed
        framework.disclination) /\
      framework.originalMeltingCriticalScopeReadout.HasRestrictedSolidSideScope := by
  exact
    ⟨scopeSetup.1, scopeSetup.2.1, scopeSetup.2.2,
      assessment.1, assessment.2.1, assessment.2.2.1,
      assessment.2.2.2.1, assessment.2.2.2.2.1,
      assessment.2.2.2.2.2.1,
      assessment.2.2.2.2.2.2⟩

theorem scope_route_leaves_disclination_and_first_order_alternatives_unproved
    (framework : VectorCoulombGasFramework T)
    (assessment : framework.ScopeAssessment) :
    framework.originalMeltingCriticalScopeReadout.HasRestrictedSolidSideScope := by
  exact assessment.2.2.2.2.2.2

/-!
Young's source route computes bound-pair screening, makes both coupling and
fugacity equations self-consistent in the triangular vector Coulomb gas,
derives the unbinding flow, and independently reproduces the general vector-
gas recursions from a three-elastic-constant periodic-substrate model.
-/
def youngDefectUnbindingDerivationObtains
    (framework : VectorCoulombGasFramework T) :
    YoungDefectUnbindingDerivation -> Prop
  | .selfConsistentVectorGasRecursionAndPeriodicSubstrateConsistencyCheck =>
      framework.SolidSetup ∧
        framework.SolidCalculation ∧
          framework.RecursionSetup ∧
            framework.RecursionCalculation ∧
              framework.PeriodicSubstrateSetup ∧
                framework.PeriodicSubstrateCalculation ∧
                  framework.PeriodicSubstrateConsistencyBridge ∧
                    framework.periodicSubstrateDerivationGivesSameRecursions
                      framework.periodicSubstrateDescription
                        framework.radialInteraction framework.angularInteraction
                          framework.renormalizedCoupling
                            framework.dislocationFugacity ∧
                      framework.FlowCalculation ∧
                        framework.UnbindingBridge

/-!
The self-consistent vector-gas and independent substrate premises realize a
source-sensitive mechanism without accepting the established shared
transition or its ordinary mechanistic explanation.
-/
theorem
    self_consistent_vector_gas_and_substrate_check_realize_source_mechanistic_defect_unbinding_explanation
    (framework : VectorCoulombGasFramework T)
    (solidSetup : framework.SolidSetup)
    (solidCalculation : framework.SolidCalculation)
    (recursionSetup : framework.RecursionSetup)
    (recursionCalculation : framework.RecursionCalculation)
    (periodicSetup : framework.PeriodicSubstrateSetup)
    (periodicCalculation : framework.PeriodicSubstrateCalculation)
    (consistencyBridge : framework.PeriodicSubstrateConsistencyBridge)
    (flowCalculation : framework.FlowCalculation)
    (bridge : framework.UnbindingBridge) :
    framework.defectUnbindingModel
      |>.DirectSourceMechanisticDefectUnbindingExplanationAt
        .selfConsistentVectorGasRecursionAndPeriodicSubstrateConsistencyCheck
          framework.youngDefectUnbindingDerivationObtains := by
  have recursions :=
    framework.self_consistent_screening_yields_physical_and_general_recursions
      recursionSetup recursionCalculation
  have substrateRecursions :=
    framework.periodic_substrate_elasticity_independently_yields_recursions
      periodicSetup periodicCalculation
  have consistency :=
    framework.periodic_substrate_derivation_checks_general_vector_gas_recursions
      recursions.2.2.2.2.1 substrateRecursions consistencyBridge
  have route :=
    framework.young_inputs_make_shared_unbinding_route_applicable
      solidSetup recursionSetup recursionCalculation flowCalculation bridge
  have sourceRealized :
      framework.youngDefectUnbindingDerivationObtains
        .selfConsistentVectorGasRecursionAndPeriodicSubstrateConsistencyCheck :=
    ⟨solidSetup, solidCalculation, recursionSetup, recursionCalculation,
      periodicSetup, periodicCalculation, consistencyBridge, consistency,
      flowCalculation, bridge⟩
  exact
    framework.toDefectUnbindingTransitionContext
      |>.source_derivation_and_applicable_route_realize_source_mechanistic_defect_unbinding_explanation
        .selfConsistentVectorGasRecursionAndPeriodicSubstrateConsistencyCheck
          framework.youngDefectUnbindingDerivationObtains sourceRealized route

/--
The source-sensitive composition retains Young's neutral Burgers pair,
logarithmic solid-side competition, self-consistent transition derivation, and
cross-stage vector-gas handoff as four separately typed source obligations.
-/
theorem
    self_consistent_vector_gas_realizes_source_sensitive_composed_defect_unbinding
    (framework : VectorCoulombGasFramework T)
    (solidSetup : framework.SolidSetup)
    (solidCalculation : framework.SolidCalculation)
    (recursionSetup : framework.RecursionSetup)
    (recursionCalculation : framework.RecursionCalculation)
    (periodicSetup : framework.PeriodicSubstrateSetup)
    (periodicCalculation : framework.PeriodicSubstrateCalculation)
    (consistencyBridge : framework.PeriodicSubstrateConsistencyBridge)
    (flowCalculation : framework.FlowCalculation)
    (bridge : framework.UnbindingBridge) :
    framework.selectedNeutralLogarithmicDislocationHandoff
      |>.SourceSensitiveNeutralThermodynamicsGroundedDefectUnbindingAt
        .solidVectorBurgersPair
          (framework.youngNeutralDefectDerivationObtains)
            .solidFiniteCoreCompetition
              (framework.youngLogarithmicDefectDerivationObtains)
              .selfConsistentVectorGasRecursionAndPeriodicSubstrateConsistencyCheck
                (framework.youngDefectUnbindingDerivationObtains)
                .neutralLogarithmicSelfConsistentVectorGasHandoff
                  (framework.youngDefectCompositionDerivationObtains) := by
  have recursions :=
    framework.self_consistent_screening_yields_physical_and_general_recursions
      recursionSetup recursionCalculation
  have formulas :=
    framework.recursion_calculation_retains_equations_twenty_five_a_and_b
      recursionSetup recursionCalculation
  let handoff := framework.selectedNeutralLogarithmicDislocationHandoff
  apply
    handoff
      |>.source_explanations_and_handoff_derivation_realize_source_sensitive_composition
  · exact
      framework.self_consistent_vector_gas_realizes_composed_defect_unbinding
        solidSetup recursionSetup recursionCalculation flowCalculation bridge
  · exact
      framework
        |>.solid_setup_realizes_source_structural_neutral_defect_configuration_explanation
          solidSetup
  · exact
      framework
        |>.solid_setup_realizes_source_structural_logarithmic_defect_thermodynamics_explanation
          solidSetup
  · exact
      framework
        |>.self_consistent_vector_gas_and_substrate_check_realize_source_mechanistic_defect_unbinding_explanation
          solidSetup solidCalculation recursionSetup recursionCalculation
            periodicSetup periodicCalculation consistencyBridge
              flowCalculation bridge
  · exact
      ⟨solidSetup, recursionSetup, recursionCalculation, flowCalculation,
        bridge, recursions.2.2.2.1, recursions.2.2.2.2.1,
        recursions.2.2.2.2.2, formulas⟩

namespace DependencyCountermodels

structure ReducedSubstrateRecursionReadout where
  orientationalBiasValue : Real
  translationalPinningValue : Real
  vectorGasFirstRecursionCoefficient : Real
  substrateFirstRecursionCoefficient : Real
  vectorGasSecondRecursionCoefficient : Real
  substrateSecondRecursionCoefficient : Real
  completedTransitionCalculationCount : Nat
  completedCriticalResponseCalculationCount : Nat
  competingFirstOrderLatentHeatValue : Real

def ReducedSubstrateRecursionReadout.HasOrientationalBiasWithoutPinning
    (readout : ReducedSubstrateRecursionReadout) : Prop :=
  0 < readout.orientationalBiasValue ∧ readout.translationalPinningValue = 0

def ReducedSubstrateRecursionReadout.HasSelectedRecursionAgreement
    (readout : ReducedSubstrateRecursionReadout) : Prop :=
  readout.vectorGasFirstRecursionCoefficient =
    readout.substrateFirstRecursionCoefficient

def ReducedSubstrateRecursionReadout.HasFullRecursionAgreement
    (readout : ReducedSubstrateRecursionReadout) : Prop :=
  readout.HasSelectedRecursionAgreement ∧
    readout.vectorGasSecondRecursionCoefficient =
      readout.substrateSecondRecursionCoefficient

def ReducedSubstrateRecursionReadout.HasCompletedTransitionCalculation
    (readout : ReducedSubstrateRecursionReadout) : Prop :=
  0 < readout.completedTransitionCalculationCount

def ReducedSubstrateRecursionReadout.HasCompletedCriticalResponseCalculation
    (readout : ReducedSubstrateRecursionReadout) : Prop :=
  0 < readout.completedCriticalResponseCalculationCount

def ReducedSubstrateRecursionReadout.ExcludesCompetingFirstOrderTransition
    (readout : ReducedSubstrateRecursionReadout) : Prop :=
  readout.competingFirstOrderLatentHeatValue = 0

noncomputable def selectedSubstrateRecursionWithOpenMeltingAlternatives :
    ReducedSubstrateRecursionReadout where
  orientationalBiasValue := 1
  translationalPinningValue := 0
  vectorGasFirstRecursionCoefficient := 2
  substrateFirstRecursionCoefficient := 2
  vectorGasSecondRecursionCoefficient := 1
  substrateSecondRecursionCoefficient := 0
  completedTransitionCalculationCount := 0
  completedCriticalResponseCalculationCount := 0
  competingFirstOrderLatentHeatValue := 1

theorem
    periodic_substrate_consistency_does_not_require_transition_or_critical_results :
    selectedSubstrateRecursionWithOpenMeltingAlternatives.HasOrientationalBiasWithoutPinning ∧
      selectedSubstrateRecursionWithOpenMeltingAlternatives.HasSelectedRecursionAgreement ∧
        ¬selectedSubstrateRecursionWithOpenMeltingAlternatives.HasCompletedTransitionCalculation ∧
          ¬selectedSubstrateRecursionWithOpenMeltingAlternatives.HasCompletedCriticalResponseCalculation := by
  norm_num [ReducedSubstrateRecursionReadout.HasOrientationalBiasWithoutPinning,
    ReducedSubstrateRecursionReadout.HasSelectedRecursionAgreement,
    ReducedSubstrateRecursionReadout.HasCompletedTransitionCalculation,
    ReducedSubstrateRecursionReadout.HasCompletedCriticalResponseCalculation,
    selectedSubstrateRecursionWithOpenMeltingAlternatives]

theorem single_recursion_coefficient_does_not_establish_full_substrate_equivalence :
    selectedSubstrateRecursionWithOpenMeltingAlternatives.HasSelectedRecursionAgreement ∧
      ¬selectedSubstrateRecursionWithOpenMeltingAlternatives.HasFullRecursionAgreement := by
  norm_num [ReducedSubstrateRecursionReadout.HasSelectedRecursionAgreement,
    ReducedSubstrateRecursionReadout.HasFullRecursionAgreement,
    selectedSubstrateRecursionWithOpenMeltingAlternatives]

theorem periodic_substrate_consistency_does_not_exclude_first_order_transition :
    selectedSubstrateRecursionWithOpenMeltingAlternatives.HasOrientationalBiasWithoutPinning ∧
      selectedSubstrateRecursionWithOpenMeltingAlternatives.HasSelectedRecursionAgreement ∧
        ¬selectedSubstrateRecursionWithOpenMeltingAlternatives.ExcludesCompetingFirstOrderTransition := by
  norm_num [ReducedSubstrateRecursionReadout.HasOrientationalBiasWithoutPinning,
    ReducedSubstrateRecursionReadout.HasSelectedRecursionAgreement,
    ReducedSubstrateRecursionReadout.ExcludesCompetingFirstOrderTransition,
    selectedSubstrateRecursionWithOpenMeltingAlternatives]

theorem triangular_unit_burgers_fusion_does_not_exist_for_two_square_unit_vectors :
    OriginalTriangularDefectReadout.originalTriangularAndSquareBurgersGeometries.HasTriangularUnitBurgersFusion ∧
      ¬(OriginalTriangularDefectReadout.squareSquaredLength
        OriginalTriangularDefectReadout.originalTriangularAndSquareBurgersGeometries.squareCompositeBurgersVector = 1) := by
  norm_num [OriginalTriangularDefectReadout.HasTriangularUnitBurgersFusion,
    OriginalTriangularDefectReadout.triangularSquaredLength,
    OriginalTriangularDefectReadout.squareSquaredLength,
    OriginalTriangularDefectReadout.originalTriangularAndSquareBurgersGeometries]

noncomputable def triangularGeometryWithoutUnitFusion :
    OriginalTriangularDefectReadout :=
  { OriginalTriangularDefectReadout.originalTriangularAndSquareBurgersGeometries with
    fusedTriangularBurgersVector := (1, 1) }

theorem triangular_lattice_geometry_does_not_by_itself_supply_unit_burgers_fusion :
    triangularGeometryWithoutUnitFusion.HasDistinctTriangularAndSquareDualGeometry ∧
      ¬triangularGeometryWithoutUnitFusion.HasTriangularUnitBurgersFusion := by
  norm_num [OriginalTriangularDefectReadout.HasDistinctTriangularAndSquareDualGeometry,
    OriginalTriangularDefectReadout.HasTriangularUnitBurgersFusion,
    OriginalTriangularDefectReadout.triangularSquaredLength,
    triangularGeometryWithoutUnitFusion,
    OriginalTriangularDefectReadout.originalTriangularAndSquareBurgersGeometries]

noncomputable def triangularFusionWithoutAngularForce :
    OriginalTriangularDefectReadout :=
  { OriginalTriangularDefectReadout.originalTriangularAndSquareBurgersGeometries with
    angularInteractionStrengthValue := 0 }

theorem unit_burgers_fusion_does_not_supply_the_physical_angular_force :
    triangularFusionWithoutAngularForce.HasTriangularUnitBurgersFusion ∧
      ¬triangularFusionWithoutAngularForce.HasPhysicalEqualRadialAndAngularForces := by
  norm_num [OriginalTriangularDefectReadout.HasTriangularUnitBurgersFusion,
    OriginalTriangularDefectReadout.triangularSquaredLength,
    OriginalTriangularDefectReadout.HasPhysicalEqualRadialAndAngularForces,
    triangularFusionWithoutAngularForce,
    OriginalTriangularDefectReadout.originalTriangularAndSquareBurgersGeometries]

noncomputable def triangularFusionWithZeroFugacity :
    OriginalTriangularDefectReadout :=
  { OriginalTriangularDefectReadout.originalTriangularAndSquareBurgersGeometries with
    dislocationFugacityValue := 0 }

theorem unit_vector_fusion_does_not_supply_a_nonzero_dislocation_fugacity :
    triangularFusionWithZeroFugacity.HasTriangularUnitBurgersFusion ∧
      ¬triangularFusionWithZeroFugacity.HasTriangularOnlyQuadraticFugacityChannel := by
  norm_num [OriginalTriangularDefectReadout.HasTriangularUnitBurgersFusion,
    OriginalTriangularDefectReadout.triangularSquaredLength,
    OriginalTriangularDefectReadout.HasTriangularOnlyQuadraticFugacityChannel,
    triangularFusionWithZeroFugacity,
    OriginalTriangularDefectReadout.originalTriangularAndSquareBurgersGeometries]

noncomputable def nonzeroFugacityWithoutCompositeChannel :
    OriginalTriangularDefectReadout :=
  { OriginalTriangularDefectReadout.originalTriangularAndSquareBurgersGeometries with
    triangularQuadraticFugacityCoefficientValue := 0 }

theorem nonzero_dislocation_fugacity_does_not_supply_the_composite_charge_channel :
    0 < nonzeroFugacityWithoutCompositeChannel.dislocationFugacityValue ∧
      ¬nonzeroFugacityWithoutCompositeChannel.HasTriangularOnlyQuadraticFugacityChannel := by
  norm_num [OriginalTriangularDefectReadout.HasTriangularOnlyQuadraticFugacityChannel,
    nonzeroFugacityWithoutCompositeChannel,
    OriginalTriangularDefectReadout.originalTriangularAndSquareBurgersGeometries]

theorem the_physical_angular_force_cannot_be_identified_with_a_radial_only_model :
    OriginalTriangularDefectReadout.originalTriangularAndSquareBurgersGeometries.HasPhysicalEqualRadialAndAngularForces ∧
      ¬(OriginalTriangularDefectReadout.originalTriangularAndSquareBurgersGeometries.angularInteractionStrengthValue = 0) := by
  norm_num [OriginalTriangularDefectReadout.HasPhysicalEqualRadialAndAngularForces,
    OriginalTriangularDefectReadout.originalTriangularAndSquareBurgersGeometries]

theorem the_triangular_quadratic_fugacity_channel_is_absent_on_the_square_lattice :
    0 < OriginalTriangularDefectReadout.originalTriangularAndSquareBurgersGeometries.triangularQuadraticFugacityCoefficientValue ∧
      ¬(0 < OriginalTriangularDefectReadout.originalTriangularAndSquareBurgersGeometries.squareQuadraticFugacityCoefficientValue) := by
  constructor
  · exact
      OriginalTriangularDefectReadout.triangular_unit_burgers_fusion_has_a_genuine_quadratic_channel_absent_on_the_square_lattice.2.2.2.2.2.1
  · norm_num [OriginalTriangularDefectReadout.originalTriangularAndSquareBurgersGeometries]

theorem the_physical_equal_force_exponent_is_not_the_scalar_coulomb_gas_exponent :
    OriginalMeltingCriticalScopeReadout.originalEqualForceCriticalResponseAndOpenScope.HasPrintedEqualForceCriticalExponent ∧
      ¬(OriginalMeltingCriticalScopeReadout.originalEqualForceCriticalResponseAndOpenScope.physicalCriticalExponentValue = (1 / 2 : Real)) := by
  constructor
  · exact
      OriginalMeltingCriticalScopeReadout.original_exponent_shear_loss_bulk_correction_and_unanalyzed_transition_are_inhabited.1
  · norm_num [OriginalMeltingCriticalScopeReadout.originalEqualForceCriticalResponseAndOpenScope]

noncomputable def equalForcesWithIncorrectExponent :
    OriginalMeltingCriticalScopeReadout :=
  { OriginalMeltingCriticalScopeReadout.originalEqualForceCriticalResponseAndOpenScope with
    physicalCriticalExponentValue := 1 / 2 }

theorem equal_radial_and_angular_forces_do_not_by_themselves_fix_the_critical_exponent :
    equalForcesWithIncorrectExponent.angularInteractionStrengthValue =
        equalForcesWithIncorrectExponent.radialInteractionStrengthValue ∧
      ¬equalForcesWithIncorrectExponent.HasPrintedEqualForceCriticalExponent := by
  norm_num [OriginalMeltingCriticalScopeReadout.HasPrintedEqualForceCriticalExponent,
    equalForcesWithIncorrectExponent,
    OriginalMeltingCriticalScopeReadout.originalEqualForceCriticalResponseAndOpenScope]

theorem dislocation_shear_relaxation_does_not_make_the_true_bulk_modulus_vanish :
    OriginalMeltingCriticalScopeReadout.originalEqualForceCriticalResponseAndOpenScope.HasDislocationDrivenShearLoss ∧
      ¬(OriginalMeltingCriticalScopeReadout.originalEqualForceCriticalResponseAndOpenScope.trueBulkModulusValue = 0) := by
  constructor
  · exact
      OriginalMeltingCriticalScopeReadout.original_exponent_shear_loss_bulk_correction_and_unanalyzed_transition_are_inhabited.2.1
  · norm_num [OriginalMeltingCriticalScopeReadout.originalEqualForceCriticalResponseAndOpenScope]

theorem dislocation_shear_relaxation_does_not_destroy_orientational_correlations :
    OriginalMeltingCriticalScopeReadout.originalEqualForceCriticalResponseAndOpenScope.HasDislocationDrivenShearLoss ∧
      ¬(OriginalMeltingCriticalScopeReadout.originalEqualForceCriticalResponseAndOpenScope.orientationalCorrelationExponentValue = 0) := by
  constructor
  · exact
      OriginalMeltingCriticalScopeReadout.original_exponent_shear_loss_bulk_correction_and_unanalyzed_transition_are_inhabited.2.1
  · norm_num [OriginalMeltingCriticalScopeReadout.originalEqualForceCriticalResponseAndOpenScope]

theorem the_dislocation_only_bulk_response_is_not_the_true_bulk_modulus :
    OriginalMeltingCriticalScopeReadout.originalEqualForceCriticalResponseAndOpenScope.HasVacancyCorrectedTrueBulkModulus ∧
      ¬(OriginalMeltingCriticalScopeReadout.originalEqualForceCriticalResponseAndOpenScope.dislocationOnlyBulkModulusValue =
        OriginalMeltingCriticalScopeReadout.originalEqualForceCriticalResponseAndOpenScope.trueBulkModulusValue) := by
  constructor
  · exact
      OriginalMeltingCriticalScopeReadout.original_exponent_shear_loss_bulk_correction_and_unanalyzed_transition_are_inhabited.2.2.1
  · norm_num [OriginalMeltingCriticalScopeReadout.originalEqualForceCriticalResponseAndOpenScope]

noncomputable def negativeVacancyInterstitialBulkCorrection :
    OriginalMeltingCriticalScopeReadout :=
  { OriginalMeltingCriticalScopeReadout.originalEqualForceCriticalResponseAndOpenScope with
    vacancyInterstitialBulkContributionValue := -1
    trueBulkModulusValue := 4 }

theorem a_distinct_vacancy_corrected_bulk_modulus_does_not_determine_the_correction_sign :
    negativeVacancyInterstitialBulkCorrection.HasVacancyCorrectedTrueBulkModulus ∧
      ¬(0 < negativeVacancyInterstitialBulkCorrection.vacancyInterstitialBulkContributionValue) := by
  norm_num [OriginalMeltingCriticalScopeReadout.HasVacancyCorrectedTrueBulkModulus,
    negativeVacancyInterstitialBulkCorrection,
    OriginalMeltingCriticalScopeReadout.originalEqualForceCriticalResponseAndOpenScope]
  rfl

theorem a_solid_side_recursion_does_not_analyze_the_later_disclination_transition :
    OriginalMeltingCriticalScopeReadout.originalEqualForceCriticalResponseAndOpenScope.HasRestrictedSolidSideScope ∧
      ¬(0 < OriginalMeltingCriticalScopeReadout.originalEqualForceCriticalResponseAndOpenScope.analyzedDisclinationTransitionCount) := by
  constructor
  · exact
      OriginalMeltingCriticalScopeReadout.original_exponent_shear_loss_bulk_correction_and_unanalyzed_transition_are_inhabited.2.2.2
  · norm_num [OriginalMeltingCriticalScopeReadout.originalEqualForceCriticalResponseAndOpenScope]

theorem the_physical_critical_exponent_does_not_exclude_competing_first_order_melting :
    OriginalMeltingCriticalScopeReadout.originalEqualForceCriticalResponseAndOpenScope.HasPrintedEqualForceCriticalExponent ∧
      ¬(0 < OriginalMeltingCriticalScopeReadout.originalEqualForceCriticalResponseAndOpenScope.excludedCompetingFirstOrderTransitionCount) := by
  constructor
  · exact
      OriginalMeltingCriticalScopeReadout.original_exponent_shear_loss_bulk_correction_and_unanalyzed_transition_are_inhabited.1
  · norm_num [OriginalMeltingCriticalScopeReadout.originalEqualForceCriticalResponseAndOpenScope]

end DependencyCountermodels

end VectorCoulombGasFramework

end PhysicsLogic.Papers.Young1979
