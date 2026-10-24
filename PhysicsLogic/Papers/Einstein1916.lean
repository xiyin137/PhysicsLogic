import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PhysicsLogic.Philosophy.Covariance
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.EquivalencePrinciples
import PhysicsLogic.Paradigm.SpacetimeAndBackground
import PhysicsLogic.Framework.AcceleratedFrameGravity
import PhysicsLogic.Framework.Conservation
import PhysicsLogic.Framework.GravitationalFrequencyShift
import PhysicsLogic.Framework.GravitationalRayDeflection
import PhysicsLogic.Framework.MetricConnectionCurvature
import PhysicsLogic.Framework.VacuumMetricDynamics
import PhysicsLogic.Papers.Einstein1916.CoordinateBalance

/-!
# Formal Logic of Einstein's 1916 General Relativity Paper

This file formalizes the paper's principal physical routes without rebuilding
its tensor calculus. Coordinate arguments, curvature calculations, field-
equation calculations, approximations, and numerical predictions enter as
named proposition-valued interfaces with their exact paper-level outputs.

The formalization preserves two qualifications that are easy to erase in a
modern summary. Einstein treats the general geodesic equation as a natural
extension from the locally reducible case, and he explicitly says that the
matter source term is not fixed by the relativity postulate alone.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Einstein1916

open PhysicsLogic.Philosophy
open PhysicsLogic.Paradigm
open scoped BigOperators

universe u

/-- A coordinate point for Einstein's four-dimensional component formulas. -/
abbrev CoordinatePoint := Fin 4 → Real

/-- Spatial component indices in Einstein's three-dimensional Maxwell
translations on journal pp. 813-814. -/
abbrev SpatialIndex := Fin 3

/--
Embed the paper's spatial indices 1,2,3 into its four-coordinate indices
1,2,3. Lean's zero-based Fin values make the embedding explicit.
-/
def spatialCoordinateIndex (axis : SpatialIndex) : Fin 4 :=
  ⟨axis.1, lt_trans axis.2 (by decide)⟩

/-- Einstein's fourth coordinate x_4, used as time in equations (60b),
(63a), and (65a). -/
def fourthCoordinateIndex : Fin 4 :=
  ⟨3, by decide⟩

/-- The four-dimensional coordinate Kronecker delta used in equation (52). -/
def coordinateKroneckerDeltaValueAt (mu sigma : Fin 4) : Real :=
  if mu = sigma then 1 else 0

/--
The theory role used by the shared vacuum metric-dynamics interpretation is
Einstein's general theory of relativity, not the selected metric calculation
itself.
-/
inductive EinsteinVacuumTheory where
  | generalRelativity

/-- Typed name for Einstein's original vacuum-metric/free-motion route. -/
inductive Einstein1916VacuumMetricDynamicsDerivation where
  | metricGravitationalFieldVacuumSelectionAndGeneralGeodesicExtension
deriving DecidableEq, Repr

inductive Einstein1916FrequencyWorld where
  | selectedStaticPointMassComparison

/-- Typed name for the original static-metric frequency-shift route. -/
inductive Einstein1916FrequencyShiftDerivation where
  | staticMetricLocalClockComparison
deriving DecidableEq, Repr

inductive Einstein1916DeflectionWorld where
  | selectedStaticPointMassGrazingRay

/-- Typed name for the original static-metric/null-ray deflection route. -/
inductive Einstein1916RayDeflectionDerivation where
  | staticMetricNullRaySolarDeflection
deriving DecidableEq, Repr

/-- Typed source for the static-metric clock/null-ray optical comparison. -/
inductive Einstein1916OpticalHandoffDerivation where
  | staticMetricClockNullRaySpatialRodSolarOptics
deriving DecidableEq, Repr

/-- The theory role for Einstein's matter-conservation reduction. -/
inductive EinsteinMatterConservationTheory where
  | generalRelativity

/-- Typed name for Einstein's absent-gravitational-exchange balance route. -/
inductive Einstein1916BalanceConservationDerivation where
  | covariantMatterBalanceWithAbsentGravitationalExchange
deriving DecidableEq, Repr

/-- Original pp. 800-802 direct Christoffel, Riemann, and contraction route. -/
inductive Einstein1916MetricCurvatureDerivation where
  | directChristoffelRiemannAndSeparateContraction
deriving DecidableEq, Repr

/-- Theory role for the paper's accelerated-frame motivation. -/
inductive Einstein1916AcceleratedFrameTheory where
  | extendedRelativityMotivation

/-- The paper's composition-independent accelerated-coordinate route. -/
inductive Einstein1916AcceleratedFrameDerivation where
  | compositionIndependentFreeFallAndAcceleratedCoordinateAssessment
deriving DecidableEq, Repr

inductive EinsteinMetricDomain where
  | rodClockGeometry
  | localFreeMotion
deriving DecidableEq

/-- Paper-local carrier types for the physical vocabulary of the article. -/
structure RelativityTypes where
  CoordinateSystem : Type u
  Transformation : Type u
  Law : Type u
  Situation : Type u
  Observable : Type u
  Value : Type u
  Region : Type u
  Metric : Type u
  Connection : Type u
  MotionEquation : Type u
  CurvatureTensor : Type u
  ContractedCurvature : Type u
  Worldline : Type u
  Body : Type u
  Trial : Type u
  Acceleration : Type u
  Source : Type u
  EnergyTensor : Type u
  EnergyTrace : Type u
  FieldEquation : Type u
  TotalEnergyComplex : Type u
  Fluid : Type u
  Pressure : Type u
  Density : Type u
  FourVelocity : Type u
  EquationOfState : Type u
  ElectromagneticPotential : Type u
  ElectromagneticField : Type u
  ElectricCurrent : Type u
  ElectromagneticForceDensity : Type u
  MaterialEquation : Type u
  Approximation : Type u
  Phenomenon : Type u
  Location : Type u
  Signal : Type u
  LightRay : Type u

/-- Data identifying one represented accelerated-frame comparison. -/
structure Einstein1916AcceleratedFrameWorld (T : RelativityTypes) where
  inertialFrame : T.CoordinateSystem
  acceleratedFrame : T.CoordinateSystem
  trial : T.Trial
  region : T.Region

structure ArcsecondMeasure where
  tenthsOfArcsecond : Nat
deriving DecidableEq

def solarLimbDeflectionPaperValue : ArcsecondMeasure where
  tenthsOfArcsecond := 17

def ArcsecondMeasure.Nonzero
    (value : ArcsecondMeasure) : Prop :=
  value.tenthsOfArcsecond ≠ 0

theorem solarLimbDeflectionPaperValue_is_nonzero :
    ArcsecondMeasure.Nonzero solarLimbDeflectionPaperValue := by
  simp [ArcsecondMeasure.Nonzero, solarLimbDeflectionPaperValue]

structure ArcsecondsPerCenturyMeasure where
  arcsecondsPerCentury : Nat
deriving DecidableEq

def mercuryPerihelionPaperValue : ArcsecondsPerCenturyMeasure where
  arcsecondsPerCentury := 43

/--
Paper-local semantics for Einstein's physical argument. Fields provide data
and predicates only. No field supplies a proof of a desired conclusion.
-/
structure RelativityFramework (T : RelativityTypes) where
  gravitationalLaw : T.Law

  admissibleTransformation : T.Transformation → Prop
  coordinateReexpressionOneToOne : T.Transformation → Prop
  coordinateReexpressionContinuous : T.Transformation → Prop
  reexpresses :
    T.Transformation →
      T.CoordinateSystem → T.CoordinateSystem → Prop
  lawSatisfied : T.Law → T.CoordinateSystem → Prop
  represents :
    T.CoordinateSystem → T.Situation → Prop
  observableValue :
    T.CoordinateSystem → T.Observable → T.Value

  regionIn : T.Region → T.Situation → Prop
  locallyInertial : T.Region → T.Situation → Prop
  curvatureDetected : T.Region → T.Situation → Prop

  physicalMetric : T.Metric → Prop
  metricDynamicallyRelevant : T.Metric → Prop
  metricFixedIndependentlyOfSource : T.Metric → Prop
  metricGovernedByFieldEquation :
    T.Metric → T.Situation → Prop
  sourcePresent : T.Source → T.Situation → Prop
  sourceChangesMetric :
    T.Source → T.Metric →
      T.Situation → T.Situation → Prop

  testBody : T.Body → Prop
  trialAt : T.Trial → T.Region → Prop
  freeFallAcceleration :
    T.Body → T.Trial → T.Acceleration

  rotatingBodiesShowDifferentShapes : T.Situation → Prop
  observableCauseRequired : T.Situation → Prop
  absoluteGalileanSpaceObservable : T.Situation → Prop
  distantMatterCanSupplyObservableCause : T.Situation → Prop
  noAPrioriPreferredReferenceSystems : T.Situation → Prop

  inertialCoordinateSystem : T.CoordinateSystem → Prop
  acceleratedRelativeTo :
    T.CoordinateSystem → T.CoordinateSystem → Prop
  universalFreeFallIn : T.Trial → T.Region → Prop
  acceleratedDescriptionMatchesGravity :
    T.CoordinateSystem → T.Region → Prop
  acceleratedAndGravitationalDescriptionsEquivalent :
    T.CoordinateSystem → T.CoordinateSystem → T.Region → Prop
  extendedRelativityPostulate : T.Situation → Prop
  gravityTheoryRequired : T.Situation → Prop

  rotatingCoordinateSystem : T.CoordinateSystem → Prop
  directRodClockCoordinateMeaning :
    T.CoordinateSystem → Prop
  euclideanRodGeometryValid : T.CoordinateSystem → Prop
  globalIdenticalClockTimeValid :
    T.CoordinateSystem → Prop
  coordinatesServeAsEventLabels : T.CoordinateSystem → Prop
  experienceReducibleToCoincidences : T.Situation → Prop
  coincidencesPreservedBy :
    T.Transformation → Prop

  localSpecialRelativityValid : T.Region → Prop
  invariantLineElementIn : T.Region → Prop
  metricRepresentsLineElement :
    T.Metric → T.Region → Prop
  metricDeterminesRodClockMeasurements :
    T.Metric → T.Region → Prop
  metricDescribesGravitationalField :
    T.Metric → T.Situation → Prop
  metricDeterminesSpacetimeGeometry :
    T.Metric → T.Situation → Prop
  finiteFlatCoordinatesExist : T.Situation → Prop
  connectionOfMetric : T.Metric → T.Connection
  geodesicEquationOf :
    T.Metric → T.Connection → T.MotionEquation

  /-
  Value-level symbols for journal pp. 801-802, equations (44)-(46). Coordinate
  derivatives and sums are imported mathematical operations; the paper-local
  formulas retain Einstein's sign convention without proving differentiability
  or evaluating those operations.
  -/
  coordinateIndexSumValueAt : (Fin 4 → Real) → Real
  coordinatePairSumValueAt : (Fin 4 → Fin 4 → Real) → Real
  coordinateDerivativeValueAt :
    (CoordinatePoint → Real) → CoordinatePoint → Fin 4 → Real
  coordinateSecondDerivativeValueAt :
    (CoordinatePoint → Real) → CoordinatePoint → Fin 4 → Fin 4 → Real
  coordinatePointAdmissibleIn :
    CoordinatePoint → T.CoordinateSystem → Prop
  squareRootNegativeDeterminantValueAt :
    T.Metric → CoordinatePoint → Real
  logSquareRootNegativeDeterminantValueAt :
    T.Metric → CoordinatePoint → Real
  /-- Original bracket order: the two lower indices precede the upper index. -/
  christoffelSecondKindValueAt :
    T.Metric → CoordinatePoint → Fin 4 → Fin 4 → Fin 4 → Real
  connectionComponentValueAt :
    T.Connection → CoordinatePoint → Fin 4 → Fin 4 → Fin 4 → Real
  inverseMetricComponentValueAt :
    T.Metric → CoordinatePoint → Fin 4 → Fin 4 → Real
  covariantMetricComponentValueAt :
    T.Metric → CoordinatePoint → Fin 4 → Fin 4 → Real
  matterEnergyMixedComponentValueAt :
    T.EnergyTensor → CoordinatePoint → Fin 4 → Fin 4 → Real
  matterEnergyCovariantComponentValueAt :
    T.EnergyTensor → CoordinatePoint → Fin 4 → Fin 4 → Real
  energyTraceValueAt :
    T.EnergyTrace → CoordinatePoint → Real
  gravitationalEnergyMixedComponentValueAt :
    T.Metric → CoordinatePoint → Fin 4 → Fin 4 → Real
  gravitationalEnergyTraceValueAt :
    T.Metric → CoordinatePoint → Real
  gravitationalCouplingValue : Real
  riemannCurvatureComponentValueAt :
    T.CurvatureTensor → CoordinatePoint →
      Fin 4 → Fin 4 → Fin 4 → Fin 4 → Real
  contractedCurvatureComponentValueAt :
    T.ContractedCurvature → CoordinatePoint → Fin 4 → Fin 4 → Real
  worldlineCoordinateValueAt :
    T.Worldline → Fin 4 → Real → Real
  worldlineCoordinateFirstDerivativeValueAt :
    T.Worldline → Fin 4 → Real → Real
  worldlineCoordinateSecondDerivativeValueAt :
    T.Worldline → Fin 4 → Real → Real

  /-
  Value-level symbols for journal pp. 812-815, the covariant part of
  equations (59)-(66a). The coordinate derivative and finite component sums
  remain imported mathematics; the selected potential, field, current, force,
  and electromagnetic energy components remain distinct paper-local values.
  -/
  electromagneticPotentialCovariantComponentValueAt :
    T.ElectromagneticPotential → CoordinatePoint → Fin 4 → Real
  electromagneticFieldCovariantComponentValueAt :
    T.ElectromagneticField → CoordinatePoint → Fin 4 → Fin 4 → Real
  electromagneticFieldContravariantComponentValueAt :
    T.ElectromagneticField → CoordinatePoint → Fin 4 → Fin 4 → Real
  electricCurrentContravariantComponentValueAt :
    T.ElectricCurrent → CoordinatePoint → Fin 4 → Real
  electromagneticForceCovariantComponentValueAt :
    T.ElectromagneticForceDensity → CoordinatePoint → Fin 4 → Real
  electromagneticEnergyMixedComponentValueAt :
    T.EnergyTensor → CoordinatePoint → Fin 4 → Fin 4 → Real
  electromagneticElectricFieldComponentValueAt :
    T.ElectromagneticField → CoordinatePoint → SpatialIndex → Real
  electromagneticMagneticFieldComponentValueAt :
    T.ElectromagneticField → CoordinatePoint → SpatialIndex → Real
  electromagneticRaisedElectricFieldComponentValueAt :
    T.ElectromagneticField → CoordinatePoint → SpatialIndex → Real
  electromagneticRaisedMagneticFieldComponentValueAt :
    T.ElectromagneticField → CoordinatePoint → SpatialIndex → Real
  specialRelativisticMetricInCoordinates :
    T.Metric → T.CoordinateSystem → Prop
  electricCurrentSpatialComponentValueAt :
    T.ElectricCurrent → CoordinatePoint → SpatialIndex → Real
  electricChargeDensityValueAt :
    T.ElectricCurrent → CoordinatePoint → Real
  spatialCurlComponentValueAt :
    (CoordinatePoint → SpatialIndex → Real) →
      CoordinatePoint → SpatialIndex → Real
  spatialDivergenceValueAt :
    (CoordinatePoint → SpatialIndex → Real) → CoordinatePoint → Real
  spatialCrossProductComponentValueAt :
    (SpatialIndex → Real) → (SpatialIndex → Real) → SpatialIndex → Real
  spatialDotProductValue :
    (SpatialIndex → Real) → (SpatialIndex → Real) → Real

  curvatureTensorOf :
    T.Connection → T.CurvatureTensor
  contractedCurvatureOf :
    T.CurvatureTensor → T.ContractedCurvature

  freeBodyWorldline :
    T.Body → T.Worldline → T.Situation → Prop
  straightUniformIn :
    T.Worldline → T.CoordinateSystem → Prop
  geodesicIn :
    T.Worldline → T.Metric → T.Situation → Prop
  worldlineSatisfiesMotionEquation :
    T.Worldline → T.MotionEquation → T.Situation → Prop
  connectionRepresentsGravitationalField :
    T.Connection → T.Situation → Prop
  motionIndependentOfBodyComposition :
    T.Worldline → T.Situation → Prop

  matterAbsent : T.Situation → Prop
  curvatureComputedFromConnection :
    T.CurvatureTensor → T.Connection → T.Situation → Prop
  contractedCurvatureComputedFrom :
    T.ContractedCurvature → T.CurvatureTensor →
      T.Situation → Prop
  secondOrderLinearHighestDerivatives :
    T.Law → Prop
  minimalArbitrarinessAmongCandidates :
    T.Law → Prop
  vacuumFieldEquationSatisfied :
    T.Metric → T.Situation → Prop
  nonflatVacuumFieldAllowed :
    T.Metric → T.Situation → Prop

  matterEnergyTensorDefined :
    T.Source → T.EnergyTensor → T.Situation → Prop
  inertialMassIsEnergy : T.Situation → Prop
  allEnergyGravitates : T.Situation → Prop
  unimodularCoordinateCondition :
    T.CoordinateSystem → Prop
  energyTraceOf : T.EnergyTensor → T.EnergyTrace
  sourcedFieldEquationOf :
    T.Metric → T.EnergyTensor → T.EnergyTrace →
      T.FieldEquation
  fieldEquationUsesTraceAdjustedMatterSource :
    T.FieldEquation → T.Metric → T.EnergyTensor →
      T.EnergyTrace → Prop
  fieldEquationSatisfied :
    T.FieldEquation → T.Metric → T.Source →
      T.Situation → Prop
  sourceInsertionFollowsFromRelativityPostulate :
    T.Situation → Prop
  totalEnergyComplexOf :
    T.EnergyTensor → T.CoordinateSystem →
      T.TotalEnergyComplex
  totalEnergyComplexCombinesMatterAndGravity :
    T.TotalEnergyComplex → T.EnergyTensor →
      T.CoordinateSystem → T.Situation → Prop
  matterEnergyMomentumCovariantlyDivergenceFree :
    T.EnergyTensor → T.Situation → Prop
  ordinaryMatterEnergyMomentumConserved :
    T.EnergyTensor → T.Situation → Prop
  gravitationalFieldAbsent : T.Situation → Prop
  gravitationalFieldTransfersEnergyMomentum :
    T.EnergyTensor → T.Situation → Prop
  matterEquationsConstrainedByFieldEquations :
    T.Source → T.Situation → Prop
  materialProcessCharacterizedByFourIndependentDifferentialEquations :
    T.Source → T.Situation → Prop
  fieldEquationsDetermineMaterialProcess :
    T.Source → T.Situation → Prop

  frictionlessAdiabaticFluid : T.Fluid → Prop
  pressureAssignedToFluid : T.Pressure → T.Fluid → Prop
  densityAssignedToFluid : T.Density → T.Fluid → Prop
  equationOfStateRelates :
    T.EquationOfState → T.Pressure → T.Density → Prop
  fourVelocityDescribesFluid :
    T.FourVelocity → T.Fluid → T.Situation → Prop
  fourVelocityNormalizedByMetric :
    T.FourVelocity → T.Metric → T.Situation → Prop
  fluidEnergyTensorHasPressureDensityVelocityForm :
    T.EnergyTensor → T.Pressure → T.Density →
      T.FourVelocity → T.Metric → T.Situation → Prop
  matterBalanceSpecializesToEulerEquation :
    T.EnergyTensor → T.MaterialEquation → T.Situation → Prop
  eulerEquationAndStateDetermineFluidMotion :
    T.MaterialEquation → T.EquationOfState → T.FourVelocity →
      T.Fluid → T.Metric → T.Situation → Prop

  electromagneticPotentialDefinesFieldStrength :
    T.ElectromagneticPotential → T.ElectromagneticField → Prop
  fieldStrengthSatisfiesHomogeneousMaxwell :
    T.ElectromagneticField → T.Situation → Prop
  metricRaisesElectromagneticFieldIndices :
    T.Metric → T.ElectromagneticField → Prop
  electricCurrentDefinedIn :
    T.ElectricCurrent → T.Situation → Prop
  fieldStrengthSatisfiesInhomogeneousMaxwell :
    T.ElectromagneticField → T.ElectricCurrent →
      T.Metric → T.Situation → Prop
  freeElectricChargesUnderElectromagneticField :
    T.ElectricCurrent → T.ElectromagneticField → T.Situation → Prop
  electromagneticForceDensityHasFieldCurrentForm :
    T.ElectromagneticForceDensity → T.ElectromagneticField →
      T.ElectricCurrent → T.Situation → Prop
  electromagneticEnergyTensorConstructedFromField :
    T.EnergyTensor → T.ElectromagneticField →
      T.Metric → T.Situation → Prop
  electromagneticEnergyBalanceHasForceDensity :
    T.ElectromagneticForceDensity → T.EnergyTensor →
      T.Metric → T.Situation → Prop
  freeElectricChargesMakeForceDensityVanish :
    T.ElectricCurrent → T.ElectromagneticField →
      T.ElectromagneticForceDensity → T.Situation → Prop
  vanishingForceDensityRecoversMatterBalance :
    T.ElectromagneticForceDensity → T.EnergyTensor →
      T.Situation → Prop
  maxwellPoyntingLimitRecovered :
    T.EnergyTensor → T.Situation → Prop
  relativityPostulateFixesNarrowMatterNature : T.Situation → Prop
  electromagneticAndGravitationalFieldsEstablishMatterBasis :
    T.Situation → Prop

  weakMetricDeviation : T.Approximation → T.Situation → Prop
  isolatedFiniteSource : T.Source → T.Situation → Prop
  slowTestBodyMotion :
    T.Approximation → T.Worldline → Prop
  quasiStaticSource :
    T.Approximation → T.Source → Prop
  matterDensityDominatesEnergyTensor :
    T.Approximation → T.EnergyTensor → Prop
  neglectsSecondAndHigherOrders : T.Approximation → Prop
  newtonianMotionEquationRecovered :
    T.Approximation → T.Worldline → T.Situation → Prop
  poissonEquationRecovered :
    T.Approximation → T.Metric → T.Source →
      T.Situation → Prop
  couplingMatchesNewtonConstant :
    T.Approximation → Prop
  newtonianGravityRecovered :
    T.Approximation → T.Situation → Prop

  nearSourceLocation : T.Location
  distantObservationLocation : T.Location
  selectedLightSignal : T.Signal
  selectedLightRay : T.LightRay
  staticGravitationalComparison :
    T.Location → T.Location → T.Situation → Prop
  sameKindLocalClocks :
    T.Location → T.Location → T.Situation → Prop
  signalTransferred :
    T.Signal → T.Location → T.Location → T.Situation → Prop
  frequencyShiftRelativeToLocalClocks :
    T.Signal → T.Location → T.Location → T.Situation → Prop
  localClockRatesDifferAt :
    T.Location → T.Location → T.Situation → Prop
  spectralShiftPredictedFor :
    T.Phenomenon → T.Signal →
      T.Location → T.Location → T.Situation → Prop

  pointMassSource : T.Source → T.Situation → Prop
  lightRayPassesPointMassSource :
    T.LightRay → T.Source → T.Situation → Prop
  staticFirstOrderMetricSolution :
    T.Approximation → T.Metric → T.Source →
      T.Situation → Prop
  radialRodCoordinateContraction :
    T.Metric → T.Situation → Prop
  tangentialRodCoordinateLengthUnchanged :
    T.Metric → T.Situation → Prop
  clockRunsSlowerNearSource :
    T.Metric → T.Situation → Prop
  stellarSpectralRedshiftPredicted :
    T.Phenomenon → T.Situation → Prop
  redshiftEmpiricallyConclusive :
    T.Phenomenon → T.Situation → Prop
  lightDeflectionPredictedAt :
    T.Phenomenon → T.LightRay →
      T.Situation → ArcsecondMeasure → Prop
  perihelionAdvancePredictedAt :
    T.Phenomenon → T.Situation →
      ArcsecondsPerCenturyMeasure → Prop
  mercuryObservedResidualAt :
    ArcsecondsPerCenturyMeasure → Prop

/-- A selected matter tensor in one represented physical situation. -/
structure EinsteinMatterConservationWorld (T : RelativityTypes) where
  energy : T.EnergyTensor
  situation : T.Situation

namespace RelativityFramework

variable {T : RelativityTypes}

open PhysicsLogic.Framework

/-- The equation of motion built from the connection determined by a metric. -/
def metricGeodesicEquation
    (framework : RelativityFramework T)
    (metric : T.Metric) : T.MotionEquation :=
  framework.geodesicEquationOf metric
    (framework.connectionOfMetric metric)

/-- A worldline satisfies the metric's explicit geodesic equation. -/
def satisfiesMetricGeodesicEquation
    (framework : RelativityFramework T)
    (worldline : T.Worldline) (metric : T.Metric)
    (situation : T.Situation) : Prop :=
  framework.worldlineSatisfiesMotionEquation worldline
    (framework.metricGeodesicEquation metric) situation

/-- The curvature tensor explicitly constructed from the metric connection. -/
def metricCurvatureTensor
    (framework : RelativityFramework T)
    (metric : T.Metric) : T.CurvatureTensor :=
  framework.curvatureTensorOf (framework.connectionOfMetric metric)

/-- The contracted curvature explicitly constructed from that curvature. -/
def metricContractedCurvature
    (framework : RelativityFramework T)
    (metric : T.Metric) : T.ContractedCurvature :=
  framework.contractedCurvatureOf
    (framework.metricCurvatureTensor metric)

def metricCurvatureConstructed
    (framework : RelativityFramework T)
    (metric : T.Metric) (situation : T.Situation) : Prop :=
  framework.curvatureComputedFromConnection
    (framework.metricCurvatureTensor metric)
    (framework.connectionOfMetric metric) situation

def metricContractedCurvatureConstructed
    (framework : RelativityFramework T)
    (metric : T.Metric) (situation : T.Situation) : Prop :=
  framework.contractedCurvatureComputedFrom
    (framework.metricContractedCurvature metric)
    (framework.metricCurvatureTensor metric) situation

/-- Equation (52), formed with the trace of the selected matter tensor. -/
def selectedSourcedFieldEquation
    (framework : RelativityFramework T)
    (metric : T.Metric) (energy : T.EnergyTensor) :
    T.FieldEquation :=
  framework.sourcedFieldEquationOf metric energy
    (framework.energyTraceOf energy)

/-- The exact trace-adjusted source structure of equation (52). -/
def selectedEquationUsesTraceAdjustedMatterSource
    (framework : RelativityFramework T)
    (metric : T.Metric) (energy : T.EnergyTensor) : Prop :=
  framework.fieldEquationUsesTraceAdjustedMatterSource
    (framework.selectedSourcedFieldEquation metric energy)
    metric energy (framework.energyTraceOf energy)

/-- Satisfaction of the selected equation (52) by the paper's metric. -/
def selectedSourcedFieldEquationSatisfied
    (framework : RelativityFramework T)
    (metric : T.Metric) (source : T.Source)
    (energy : T.EnergyTensor) (situation : T.Situation) : Prop :=
  framework.fieldEquationSatisfied
    (framework.selectedSourcedFieldEquation metric energy)
    metric source situation

/--
The coordinate-dependent total energy complex used in equations (52a)-(56).
It combines the matter tensor with Einstein's gravitational pseudotensor.
-/
def selectedTotalEnergyComplex
    (framework : RelativityFramework T)
    (energy : T.EnergyTensor)
    (coordinates : T.CoordinateSystem) :
    T.TotalEnergyComplex :=
  framework.totalEnergyComplexOf energy coordinates

def selectedTotalEnergyComplexCombinesMatterAndGravity
    (framework : RelativityFramework T)
    (energy : T.EnergyTensor)
    (coordinates : T.CoordinateSystem)
    (situation : T.Situation) : Prop :=
  framework.totalEnergyComplexCombinesMatterAndGravity
    (framework.selectedTotalEnergyComplex energy coordinates)
    energy coordinates situation

def selectedTotalEnergyCurrent
    (framework : RelativityFramework T) (metric : T.Metric)
    (energy : T.EnergyTensor) (component : Fin 4) : CoordinateBalance.Current :=
  fun point axis => framework.gravitationalEnergyMixedComponentValueAt metric point component axis +
    framework.matterEnergyMixedComponentValueAt energy point component axis

/-- The matrix inside the ordinary divergence in equation (52a), with actual
finite coordinate sums. Its differential identity (55) is a separate input. -/
noncomputable def selectedConservationDifferentialSource
    (framework : RelativityFramework T) (metric : T.Metric)
    (energy : T.EnergyTensor) (coordinates : T.CoordinateSystem) (component : Fin 4) :
    CoordinateBalance.DifferentialSource where
  coupling := framework.gravitationalCouplingValue
  matter := fun point axis => framework.matterEnergyMixedComponentValueAt energy point component axis
  gravity := fun point axis => framework.gravitationalEnergyMixedComponentValueAt metric point component axis
  potential := fun alpha sigma point =>
    (∑ beta : Fin 4, framework.inverseMetricComponentValueAt metric point sigma beta *
      framework.connectionComponentValueAt (framework.connectionOfMetric metric) point alpha component beta) -
    (1 / 2 : Real) * coordinateKroneckerDeltaValueAt component sigma *
      (∑ beta : Fin 4, ∑ lambda : Fin 4,
        framework.inverseMetricComponentValueAt metric point beta lambda *
          framework.connectionComponentValueAt (framework.connectionOfMetric metric) point alpha beta lambda)
  domain := {point | framework.coordinatePointAdmissibleIn point coordinates}

def selectedTotalEnergyComplexOrdinaryDivergenceFree
    (framework : RelativityFramework T)
    (metric : T.Metric)
    (energy : T.EnergyTensor)
    (coordinates : T.CoordinateSystem)
    (_situation : T.Situation) : Prop :=
  ∀ component : Fin 4,
    CoordinateBalance.NonvacuousLocalBalance (framework.selectedTotalEnergyCurrent metric energy component)
      {point | framework.coordinatePointAdmissibleIn point coordinates}

/-- The original volume-balance consequence keeps its analytic premises as
parameters; it does not assert that the flux or charge derivative vanishes. -/
def selectedTotalEnergyIntegralBalance
    (framework : RelativityFramework T) (metric : T.Metric) (energy : T.EnergyTensor)
    (coordinates : T.CoordinateSystem) : Prop :=
  ∀ component (region : CoordinateBalance.Region) time,
    region.IntegralInput (framework.selectedTotalEnergyCurrent metric energy component)
      {point | framework.coordinatePointAdmissibleIn point coordinates} time →
    region.IntegralBalance (framework.selectedTotalEnergyCurrent metric energy component) time

theorem differentiated_field_equation_and_metric_identity_establish_total_balance
    (framework : RelativityFramework T) (metric : T.Metric) (energy : T.EnergyTensor)
    (coordinates : T.CoordinateSystem) (situation : T.Situation)
    (input : ∀ component,
      (framework.selectedConservationDifferentialSource metric energy coordinates component).DifferentialInput) :
    framework.selectedTotalEnergyComplexOrdinaryDivergenceFree metric energy coordinates situation := by
  intro component
  exact CoordinateBalance.DifferentialSource.field_equation_and_metric_identity_give_local_balance
    (framework.selectedConservationDifferentialSource metric energy coordinates component) (input component)

/-- Ordinary coordinate balance does not assert a tensor transformation law. -/
theorem metric_identity_realizes_nonvacuous_coordinate_balance
    (framework : RelativityFramework T) (metric : T.Metric) (energy : T.EnergyTensor)
    (coordinates : T.CoordinateSystem) (component : Fin 4)
    (input : (framework.selectedConservationDifferentialSource
      metric energy coordinates component).DifferentialInput) :
    PhysicsLogic.Framework.CoordinateCurrent.NonvacuousLocalBalance
      (framework.selectedTotalEnergyCurrent metric energy component)
      {point | framework.coordinatePointAdmissibleIn point coordinates} := by
  have balance := CoordinateBalance.DifferentialSource.field_equation_and_metric_identity_give_local_balance
    (framework.selectedConservationDifferentialSource metric energy coordinates component) input
  exact PhysicsLogic.Framework.CoordinateCurrent.nonvacuous_balance_of_local_balance _ _
    (by decide) balance.1 balance.2

theorem coordinate_total_balance_has_the_source_integral_consequence
    (framework : RelativityFramework T) (metric : T.Metric) (energy : T.EnergyTensor)
    (coordinates : T.CoordinateSystem) (situation : T.Situation)
    (balance : framework.selectedTotalEnergyComplexOrdinaryDivergenceFree metric energy coordinates situation) :
    framework.selectedTotalEnergyIntegralBalance metric energy coordinates := by
  intro component region time input
  exact region.local_balance_and_integral_inputs_give_equation_49a _ _ time (balance component).2 input

/--
One selected matter tensor and situation viewed through the shared
balance-to-conservation semantics. Covariant divergence is the balance
equation; absence of the gravitational exchange channel is the paper-local
scope condition.
-/
def selectedMatterConservationContext
    (framework : RelativityFramework T)
    (energy : T.EnergyTensor) (situation : T.Situation) :
    ConservationContext T.EnergyTensor T.Situation Unit where
  selectedQuantity := energy
  selectedSystem := situation
  selectedRegime := ()
  balanceEquation := fun selectedEnergy selectedSituation _ =>
    selectedEnergy = energy ∧
      selectedSituation = situation ∧
        framework.matterEnergyMomentumCovariantlyDivergenceFree
          selectedEnergy selectedSituation
  conservationScope := fun selectedEnergy selectedSituation _ =>
    selectedEnergy = energy ∧
      selectedSituation = situation ∧
        framework.gravitationalFieldAbsent selectedSituation
  conservedAt := fun selectedEnergy selectedSituation _ =>
    selectedEnergy = energy ∧
      selectedSituation = situation ∧
        framework.ordinaryMatterEnergyMomentumConserved
          selectedEnergy selectedSituation

/--
The exact shared balance model selected by Einstein's absent-exchange route.
-/
def selectedMatterConservationModel
    (framework : RelativityFramework T)
    (energy : T.EnergyTensor) (situation : T.Situation) :
    BalanceModel T.EnergyTensor T.Situation Unit :=
  (framework.selectedMatterConservationContext energy situation)
    |>.selectedModel

theorem matter_conservation_model_retains_paper_semantics
    (framework : RelativityFramework T)
    (energy : T.EnergyTensor) (situation : T.Situation) :
    (framework.selectedMatterConservationContext energy situation)
      |>.SelectedConservationSemanticsAt
        (framework.selectedMatterConservationModel energy situation) :=
  rfl

theorem selected_matter_conservation_model_retains_energy_and_situation
    (framework : RelativityFramework T)
    (energy : T.EnergyTensor) (situation : T.Situation) :
    (framework.selectedMatterConservationModel energy situation).quantity =
        energy ∧
      (framework.selectedMatterConservationModel energy situation).system =
        situation :=
  ⟨rfl, rfl⟩

theorem absent_exchange_balance_realizes_shared_selected_conservation_setup
    (framework : RelativityFramework T)
    (energy : T.EnergyTensor) (situation : T.Situation)
    (absence : framework.gravitationalFieldAbsent situation)
    (covariant :
      framework.matterEnergyMomentumCovariantlyDivergenceFree
        energy situation) :
    (framework.selectedMatterConservationContext energy situation)
      |>.SelectedConservationSetupAt
        (framework.selectedMatterConservationModel energy situation) :=
  ⟨framework.matter_conservation_model_retains_paper_semantics
      energy situation,
    ⟨rfl, rfl, covariant⟩,
    ⟨rfl, rfl, absence⟩⟩

def selectedMatterConservationWorld
    (energy : T.EnergyTensor) (situation : T.Situation) :
    EinsteinMatterConservationWorld T :=
  ⟨energy, situation⟩

/--
Paper-local identification of the selected covariant balance model with
general relativity and the represented matter-energy situation.
-/
def selectedMatterConservationInterpretation
    (framework : RelativityFramework T)
    (energy : T.EnergyTensor) (situation : T.Situation) :
    ConservationInterpretation
      EinsteinMatterConservationTheory
      (EinsteinMatterConservationWorld T)
      T.EnergyTensor T.Situation Unit where
  theoryUsesBalanceModel := fun theory model =>
    theory = .generalRelativity ∧
      model.quantity = energy ∧
        model.system = situation
  balanceModelRepresentsWorld := fun model world =>
    model.quantity = energy ∧
      model.system = situation ∧
        world = selectedMatterConservationWorld energy situation ∧
          framework.gravitationalFieldAbsent situation
  theoryConservationClaim := fun theory model claim =>
    theory = .generalRelativity ∧
      (framework.selectedMatterConservationContext energy situation
        |>.ClaimHoldsAt model claim)
  physicalConservationClaim := fun world model claim =>
    world = selectedMatterConservationWorld energy situation ∧
      (framework.selectedMatterConservationContext energy situation
        |>.ClaimHoldsAt model claim)

/--
The paper's metric, vacuum equation, and free-body motion viewed through the
narrow shared vacuum metric-dynamics semantics.
-/
def selectedVacuumMetricDynamicsContext
    (framework : RelativityFramework T)
    (body : T.Body) (metric : T.Metric)
    (worldline : T.Worldline) (situation : T.Situation) :
    VacuumMetricDynamicsContext
      T.Metric T.Situation T.Worldline T.MotionEquation where
  selectedMetric := metric
  selectedSituation := situation
  selectedWorldline := worldline
  physicalMetric := framework.physicalMetric
  dynamicallyRelevant := framework.metricDynamicallyRelevant
  fixedIndependentlyOfSource :=
    framework.metricFixedIndependentlyOfSource
  governedByFieldEquation := framework.metricGovernedByFieldEquation
  matterAbsent := framework.matterAbsent
  vacuumEquationSatisfied := framework.vacuumFieldEquationSatisfied
  freeTestWorldlineAt := framework.freeBodyWorldline body
  motionEquationOf := framework.metricGeodesicEquation
  worldlineSatisfiesMotionEquation :=
    framework.worldlineSatisfiesMotionEquation

/--
Einstein's named proof-free model retains the selected metric, vacuum
situation, free-body worldline, and every route-used relation family.
-/
def selectedVacuumMetricDynamicsModel
    (framework : RelativityFramework T)
    (metric : T.Metric) (body : T.Body)
    (worldline : T.Worldline) (situation : T.Situation) :
    VacuumMetricCalculationModel
      T.Metric T.Situation T.Worldline T.MotionEquation :=
  (framework.selectedVacuumMetricDynamicsContext
      body metric worldline situation).modelAt

/-- The named Einstein model has exactly the paper-local context semantics. -/
theorem vacuum_metric_model_retains_paper_semantics
    (framework : RelativityFramework T)
    (metric : T.Metric) (body : T.Body)
    (worldline : T.Worldline) (situation : T.Situation) :
    (framework.selectedVacuumMetricDynamicsContext
      body metric worldline situation)
      |>.SelectedVacuumMetricSemanticsAt
        (framework.selectedVacuumMetricDynamicsModel
          metric body worldline situation) :=
  rfl

/--
Interpret Einstein's selected vacuum metric calculation as a model of general
relativity and of the physical gravitational situation it describes.

The representation bridge explicitly requires that the metric describe the
gravitational field and determine spacetime geometry. The shared transfer
does not include curvature calculations, the detailed field equation, source
terms, or observational tests.

Primary-source anchors: journal pp. 778-779 for the metric and line element,
p. 802 for the geodesic equation and its qualified general extension, and
pp. 803-804 for the matter-free gravitational field equations.
-/
def selectedVacuumMetricDynamicsInterpretation
    (framework : RelativityFramework T)
    (body : T.Body) (metric : T.Metric)
    (worldline : T.Worldline) (situation : T.Situation) :
    VacuumMetricDynamicsInterpretation
      EinsteinVacuumTheory T.Situation
        T.Metric T.Situation T.Worldline T.MotionEquation where
  theoryUsesMetricModel := fun theory model =>
    theory = .generalRelativity ∧
      framework.physicalMetric model.metric ∧
        framework.metricGovernedByFieldEquation
            model.metric model.situation ∧
          framework.freeBodyWorldline
            body model.worldline model.situation
  metricModelRepresentsWorld := fun model world =>
    world = model.situation ∧
      framework.metricDescribesGravitationalField model.metric world ∧
        framework.metricDeterminesSpacetimeGeometry model.metric world ∧
          framework.freeBodyWorldline body model.worldline world
  theoryClaim := fun theory model claim =>
    theory = .generalRelativity ∧
      ((framework.selectedVacuumMetricDynamicsContext
          body metric worldline situation)
        |>.ClaimHoldsAt model claim)
  physicalClaim := fun world model claim =>
    world = model.situation ∧
      ((framework.selectedVacuumMetricDynamicsContext
          body metric worldline situation)
        |>.ClaimHoldsAt model claim)

theorem absent_exchange_reduction_realizes_conservation_bridge
    (framework : RelativityFramework T)
    (energy : T.EnergyTensor) (situation : T.Situation)
    (reduction :
      framework.gravitationalFieldAbsent situation →
        framework.matterEnergyMomentumCovariantlyDivergenceFree
            energy situation →
          framework.ordinaryMatterEnergyMomentumConserved
            energy situation) :
    (framework.selectedMatterConservationContext
      energy situation).BalanceToConservationBridge := by
  intro selectedEnergy selectedSituation _ covariant absence
  change
    selectedEnergy = energy ∧
      selectedSituation = situation ∧
        framework.matterEnergyMomentumCovariantlyDivergenceFree
          selectedEnergy selectedSituation at covariant
  change
    selectedEnergy = energy ∧
      selectedSituation = situation ∧
        framework.gravitationalFieldAbsent selectedSituation at absence
  change
    selectedEnergy = energy ∧
      selectedSituation = situation ∧
        framework.ordinaryMatterEnergyMomentumConserved
          selectedEnergy selectedSituation
  rcases covariant with ⟨rfl, rfl, covariant⟩
  exact ⟨rfl, rfl, reduction absence.2.2 covariant⟩

theorem absent_exchange_balance_and_reduction_make_conservation_route_applicable
    (framework : RelativityFramework T)
    (energy : T.EnergyTensor) (situation : T.Situation)
    (absence : framework.gravitationalFieldAbsent situation)
    (covariant :
      framework.matterEnergyMomentumCovariantlyDivergenceFree
        energy situation)
    (reduction :
      framework.gravitationalFieldAbsent situation →
        framework.matterEnergyMomentumCovariantlyDivergenceFree
            energy situation →
          framework.ordinaryMatterEnergyMomentumConserved
            energy situation) :
    (framework.selectedMatterConservationContext
      energy situation).ConservationRouteApplicableAt
        (framework.selectedMatterConservationModel energy situation) :=
  ConservationContext.balance_scope_and_bridge_make_conservation_route_applicable
    (framework.selectedMatterConservationContext energy situation)
    (framework.matter_conservation_model_retains_paper_semantics
      energy situation)
    ⟨rfl, rfl, covariant⟩
    ⟨rfl, rfl, absence⟩
    (framework.absent_exchange_reduction_realizes_conservation_bridge
      energy situation reduction energy situation ())

/--
Journal pp. 809-810, equations (57)-(57a): covariant matter balance, absence
of gravitational exchange, and the corresponding reduction directly realize
the shared structural balance explanation. This source-input route does not
attribute a variational-symmetry origin to Einstein's argument.
-/
theorem einstein_source_inputs_realize_structural_balance_conservation_explanation
    (framework : RelativityFramework T)
    (energy : T.EnergyTensor) (situation : T.Situation)
    (absence : framework.gravitationalFieldAbsent situation)
    (covariant :
      framework.matterEnergyMomentumCovariantlyDivergenceFree
        energy situation)
    (reduction :
      framework.gravitationalFieldAbsent situation →
        framework.matterEnergyMomentumCovariantlyDivergenceFree
            energy situation →
          framework.ordinaryMatterEnergyMomentumConserved
            energy situation) :
    (framework.selectedMatterConservationContext energy situation)
      |>.DirectStructuralBalanceConservationExplanationAt
        (framework.selectedMatterConservationModel energy situation) :=
  (framework.selectedMatterConservationContext energy situation)
    |>.applicable_route_realizes_structural_balance_conservation_explanation
      (framework
        |>.absent_exchange_balance_and_reduction_make_conservation_route_applicable
        energy situation absence covariant reduction)

/-!
Einstein's source-sensitive relation preserves the route on journal
pp. 809-810, equations (57)-(57a): covariant matter balance, the physical
absence of gravitational energy-momentum exchange, and the reduction to
ordinary matter conservation.
-/
def einstein1916BalanceConservationDerivationObtains
    (framework : RelativityFramework T)
    (energy : T.EnergyTensor) (situation : T.Situation) :
    Einstein1916BalanceConservationDerivation -> Prop
  | .covariantMatterBalanceWithAbsentGravitationalExchange =>
      framework.gravitationalFieldAbsent situation ∧
        framework.matterEnergyMomentumCovariantlyDivergenceFree
            energy situation ∧
          (framework.gravitationalFieldAbsent situation →
            framework.matterEnergyMomentumCovariantlyDivergenceFree
                energy situation →
              framework.ordinaryMatterEnergyMomentumConserved
                energy situation)

/-!
The absent-exchange reduction realizes Einstein's source-sensitive balance
explanation. It consumes neither an established shared conservation endpoint
nor the ordinary explanation, and it does not import Noether's variational
symmetry origin.
-/
theorem
    absent_gravitational_exchange_realizes_source_structural_balance_conservation_explanation
    (framework : RelativityFramework T)
    (energy : T.EnergyTensor) (situation : T.Situation)
    (absence : framework.gravitationalFieldAbsent situation)
    (covariant :
      framework.matterEnergyMomentumCovariantlyDivergenceFree
        energy situation)
    (reduction :
      framework.gravitationalFieldAbsent situation →
        framework.matterEnergyMomentumCovariantlyDivergenceFree
            energy situation →
          framework.ordinaryMatterEnergyMomentumConserved
            energy situation) :
    (framework.selectedMatterConservationContext energy situation)
      |>.DirectSourceStructuralBalanceConservationExplanationAt
        (framework.selectedMatterConservationModel energy situation)
        .covariantMatterBalanceWithAbsentGravitationalExchange
        (framework.einstein1916BalanceConservationDerivationObtains
          energy situation) := by
  let shared :=
    framework.selectedMatterConservationContext energy situation
  have route :=
    framework
      |>.absent_exchange_balance_and_reduction_make_conservation_route_applicable
        energy situation absence covariant reduction
  have source :
      framework.einstein1916BalanceConservationDerivationObtains
        energy situation
          .covariantMatterBalanceWithAbsentGravitationalExchange :=
    ⟨absence, covariant, reduction⟩
  exact
    shared
      |>.source_derivation_and_applicable_route_realize_source_structural_balance_conservation_explanation
        .covariantMatterBalanceWithAbsentGravitationalExchange
          (framework.einstein1916BalanceConservationDerivationObtains
            energy situation)
          source route

theorem absent_exchange_balance_realizes_shared_conservation
    (framework : RelativityFramework T)
    (energy : T.EnergyTensor) (situation : T.Situation)
    (absence : framework.gravitationalFieldAbsent situation)
    (covariant :
      framework.matterEnergyMomentumCovariantlyDivergenceFree
        energy situation)
    (reduction :
      framework.gravitationalFieldAbsent situation →
        framework.matterEnergyMomentumCovariantlyDivergenceFree
            energy situation →
          framework.ordinaryMatterEnergyMomentumConserved
            energy situation) :
    (framework.selectedMatterConservationContext
      energy situation).ConservationEstablishedAt
        (framework.selectedMatterConservationModel energy situation) :=
  ConservationContext.applicable_route_establishes_conservation
    (framework.selectedMatterConservationContext energy situation)
    (framework
      |>.absent_exchange_balance_and_reduction_make_conservation_route_applicable
      energy situation absence covariant reduction)

/--
Journal pp. 809-810, equations (57)-(57a): covariant matter balance reduces
to matter-only energy-momentum conservation when the gravitational field
strength vanishes. The selected balance, absent-exchange scope, reduction
bridge, and conservation conclusion are therefore jointly active.
-/
theorem absent_exchange_balance_exhibits_nonvacuous_matter_conservation
    (framework : RelativityFramework T)
    (energy : T.EnergyTensor) (situation : T.Situation)
    (absence : framework.gravitationalFieldAbsent situation)
    (covariant :
      framework.matterEnergyMomentumCovariantlyDivergenceFree
        energy situation)
    (reduction :
      framework.gravitationalFieldAbsent situation →
        framework.matterEnergyMomentumCovariantlyDivergenceFree
            energy situation →
          framework.ordinaryMatterEnergyMomentumConserved
            energy situation) :
    (framework.selectedMatterConservationModel energy situation)
      |>.NonvacuousBalanceConservationAt :=
  ConservationContext.established_conservation_exhibits_nonvacuous_balance_conservation
    (framework.selectedMatterConservationContext energy situation)
    (framework.absent_exchange_balance_realizes_shared_conservation
      energy situation absence covariant reduction)

/--
Einstein's terminal absent-exchange balance result realizes the shared
structural explanation: the covariant matter balance together with the
no-gravitational-exchange scope necessitates ordinary matter conservation.
No variational-symmetry origin is attributed to this route.
-/
theorem absent_exchange_balance_realizes_structural_conservation_explanation
    (framework : RelativityFramework T)
    (energy : T.EnergyTensor) (situation : T.Situation)
    (absence : framework.gravitationalFieldAbsent situation)
    (covariant :
      framework.matterEnergyMomentumCovariantlyDivergenceFree
        energy situation)
    (reduction :
      framework.gravitationalFieldAbsent situation →
        framework.matterEnergyMomentumCovariantlyDivergenceFree
            energy situation →
          framework.ordinaryMatterEnergyMomentumConserved
            energy situation) :
    (framework.selectedMatterConservationContext energy situation)
      |>.DirectStructuralBalanceConservationExplanationAt
        (framework.selectedMatterConservationModel energy situation) :=
  (framework.selectedMatterConservationContext energy situation)
    |>.established_conservation_realizes_structural_balance_explanation
      (framework.absent_exchange_balance_realizes_shared_conservation
        energy situation absence covariant reduction)

theorem einstein_matter_balance_model_inputs_establish_theory_model_grounding
    (framework : RelativityFramework T)
    (energy : T.EnergyTensor) (situation : T.Situation)
    (absence : framework.gravitationalFieldAbsent situation)
    (covariant :
      framework.matterEnergyMomentumCovariantlyDivergenceFree
        energy situation) :
    (framework.selectedMatterConservationContext
      energy situation).TheoryModelGroundingAt
        (framework.selectedMatterConservationInterpretation
          energy situation)
        .generalRelativity
        (selectedMatterConservationWorld energy situation)
        (framework.selectedMatterConservationModel energy situation) := by
  let shared :=
    framework.selectedMatterConservationContext energy situation
  let interpretation :=
    framework.selectedMatterConservationInterpretation energy situation
  let model := framework.selectedMatterConservationModel energy situation
  apply
    shared.theory_model_inputs_establish_grounding
      interpretation .generalRelativity
        (selectedMatterConservationWorld energy situation) model
  · exact
      framework
        |>.absent_exchange_balance_realizes_shared_selected_conservation_setup
          energy situation absence covariant
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, absence⟩
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩

theorem absent_exchange_balance_realizes_theory_model_grounded_conservation
    (framework : RelativityFramework T)
    (energy : T.EnergyTensor) (situation : T.Situation)
    (absence : framework.gravitationalFieldAbsent situation)
    (covariant :
      framework.matterEnergyMomentumCovariantlyDivergenceFree
        energy situation)
    (reduction :
      framework.gravitationalFieldAbsent situation →
        framework.matterEnergyMomentumCovariantlyDivergenceFree
            energy situation →
          framework.ordinaryMatterEnergyMomentumConserved
            energy situation) :
    (framework.selectedMatterConservationContext
      energy situation).TheoryModelGroundedConservationAt
        (framework.selectedMatterConservationInterpretation
          energy situation)
        .generalRelativity
        (selectedMatterConservationWorld energy situation)
        (framework.selectedMatterConservationModel energy situation) := by
  let shared :=
    framework.selectedMatterConservationContext energy situation
  have established :=
    framework.absent_exchange_balance_realizes_shared_conservation
      energy situation absence covariant reduction
  exact
    shared
      |>.established_conservation_and_grounding_establish_theory_model_grounded_conservation
        (framework.selectedMatterConservationInterpretation
          energy situation)
        established
        (framework
          |>.einstein_matter_balance_model_inputs_establish_theory_model_grounding
            energy situation absence covariant)

/--
Einstein's complete absent-exchange route transfers every shared conservation
claim to general relativity and the represented matter-energy situation.
-/
theorem absent_exchange_balance_transfers_every_shared_conservation_claim
    (framework : RelativityFramework T)
    (energy : T.EnergyTensor) (situation : T.Situation)
    (absence : framework.gravitationalFieldAbsent situation)
    (covariant :
      framework.matterEnergyMomentumCovariantlyDivergenceFree
        energy situation)
    (reduction :
      framework.gravitationalFieldAbsent situation →
        framework.matterEnergyMomentumCovariantlyDivergenceFree
            energy situation →
          framework.ordinaryMatterEnergyMomentumConserved
            energy situation)
    (claim : ConservationClaim) :
    ((framework.selectedMatterConservationContext energy situation)
      |>.toTheoryModelContext
        (framework.selectedMatterConservationInterpretation
          energy situation)
      |>.theoryEntails
        (ConservationContext.conservationTheoryAt
          .generalRelativity
          (framework.selectedMatterConservationModel energy situation))
        claim ()) ∧
      ((framework.selectedMatterConservationContext energy situation)
        |>.toTheoryModelContext
          (framework.selectedMatterConservationInterpretation
            energy situation)
        |>.trueIn
          (ConservationContext.conservationWorldAt
            (selectedMatterConservationWorld energy situation)
            (framework.selectedMatterConservationModel energy situation))
          claim ()) := by
  have grounded :=
    framework.absent_exchange_balance_realizes_theory_model_grounded_conservation
      energy situation absence covariant reduction
  exact
    (framework.selectedMatterConservationContext energy situation)
      |>.grounded_conservation_transfers_every_shared_claim grounded claim

/--
The coordinate restrictions named in the footnote on p. 776. Einstein does
not claim that one-to-one assignment and continuity exhaust admissibility;
they are necessary scope conditions on every reexpression used below.
-/
def CoordinateReexpressionScope
    {Transformation : Type u}
    (admissible oneToOne continuous : Transformation → Prop) : Prop :=
  ∀ transformation,
    admissible transformation →
      oneToOne transformation ∧ continuous transformation

def AdmissibleCoordinateReexpressionScope
    (framework : RelativityFramework T) : Prop :=
  CoordinateReexpressionScope
    framework.admissibleTransformation
    framework.coordinateReexpressionOneToOne
    framework.coordinateReexpressionContinuous

theorem admissible_coordinate_reexpression_retains_one_to_one_and_continuity
    (framework : RelativityFramework T)
    (scope : framework.AdmissibleCoordinateReexpressionScope)
    (transformation : T.Transformation)
    (admissible : framework.admissibleTransformation transformation) :
    framework.coordinateReexpressionOneToOne transformation ∧
      framework.coordinateReexpressionContinuous transformation :=
  scope transformation admissible

/-- The paper-local coordinate data viewed through neutral covariance logic. -/
def selectedLawCovarianceContext
    (framework : RelativityFramework T) :
    Covariance.LawCovarianceContext
      T.CoordinateSystem T.Transformation T.Law where
  admissibleReexpression := framework.admissibleTransformation
  reexpresses := framework.reexpresses
  lawSatisfied := framework.lawSatisfied

/-- The paper-local metric viewed as a potentially dynamical background. -/
def selectedSourceResponseContext
    (framework : RelativityFramework T) :
    SpacetimeAndBackground.SourceResponseContext
      T.Metric T.Source T.Situation where
  physicalStructure := framework.physicalMetric
  dynamicallyRelevant := framework.metricDynamicallyRelevant
  fixedIndependentlyOfSource :=
    framework.metricFixedIndependentlyOfSource
  governedByFieldEquation := framework.metricGovernedByFieldEquation
  sourcePresent := framework.sourcePresent
  sourceChangesStructure := framework.sourceChangesMetric

/-- The article's local inertial and curvature predicates in neutral form. -/
def selectedLocalGeometryContext
    (framework : RelativityFramework T) :
    SpacetimeAndBackground.LocalGeometryContext
      T.Situation T.Region where
  regionIn := framework.regionIn
  locallyInertial := framework.locallyInertial
  curvatureDetected := framework.curvatureDetected

/-- The Eötvös/free-fall input viewed as weak-equivalence semantics. -/
def selectedWeakEquivalenceContext
    (framework : RelativityFramework T) :
    EquivalencePrinciples.FreeFallContext
      T.Body T.Trial T.Acceleration T.Region where
  testBody := framework.testBody
  trialAt := framework.trialAt
  freeFallResult := framework.freeFallAcceleration

/--
Weak-equivalence semantics restricted to the trial and region selected by one
accelerated-frame model. Unit indices prevent a claim about that one model
from silently becoming a claim about every paper-local trial and region.
-/
def selectedWeakEquivalenceContextAt
    (framework : RelativityFramework T)
    (trial : T.Trial) (region : T.Region) :
    EquivalencePrinciples.FreeFallContext
      T.Body Unit T.Acceleration Unit where
  testBody := framework.testBody
  trialAt := fun _trial _place => framework.trialAt trial region
  freeFallResult := fun body _trial =>
    framework.freeFallAcceleration body trial

/--
The body-indexed content required to interpret the paper's opaque selected
`universalFreeFallIn` predicate: one actual comparison of distinct test bodies
and composition-independent acceleration for that same trial.

Primary-source anchor: journal pp. 772-773, including independence from
material composition and physical state and the cited Eotvos comparison.
-/
def UniversalFreeFallBodyContentAt
    (framework : RelativityFramework T)
    (trial : T.Trial) (region : T.Region) : Prop :=
  (∃ first second,
      first ≠ second ∧
        framework.testBody first ∧
          framework.testBody second ∧ framework.trialAt trial region) ∧
    ∀ first second,
      framework.testBody first →
        framework.testBody second →
          framework.freeFallAcceleration first trial =
            framework.freeFallAcceleration second trial

/--
Explicitly interpret the selected universal-free-fall predicate by the exact
body-indexed content above. This bridge is paper evidence, not definitional
wordplay on the predicate's name.
-/
def UniversalFreeFallBodyContentRealizationAt
    (framework : RelativityFramework T)
    (trial : T.Trial) (region : T.Region) : Prop :=
  framework.universalFreeFallIn trial region →
    framework.UniversalFreeFallBodyContentAt trial region

theorem universal_free_fall_body_content_realizes_nonvacuous_weak_equivalence
    (framework : RelativityFramework T)
    (trial : T.Trial) (region : T.Region)
    (realization :
      framework.UniversalFreeFallBodyContentRealizationAt trial region)
    (universal : framework.universalFreeFallIn trial region) :
    framework.selectedWeakEquivalenceContextAt trial region
      |>.NonvacuousWeakEquivalencePrinciple := by
  obtain ⟨⟨first, second, distinct, firstTest, secondTest, trialAt⟩, law⟩ :=
    realization universal
  constructor
  · intro firstBody secondBody _trial _place
      firstBodyTest secondBodyTest _selectedTrial
    exact law firstBody secondBody firstBodyTest secondBodyTest
  · exact
      ⟨first, second, (), (), distinct,
        firstTest, secondTest, trialAt⟩

/-- Sections 2-3: the observable-cause criticism of privileged space. -/
def MachianReferenceAssessment
    (framework : RelativityFramework T)
    (situation : T.Situation) : Prop :=
  framework.rotatingBodiesShowDifferentShapes situation →
    framework.observableCauseRequired situation →
      ¬framework.absoluteGalileanSpaceObservable situation →
        framework.distantMatterCanSupplyObservableCause situation →
          framework.noAPrioriPreferredReferenceSystems situation

/-- Section 2: accelerated coordinates can reproduce universal free fall. -/
def AcceleratedFrameGravityAssessment
    (framework : RelativityFramework T)
    (inertial accelerated : T.CoordinateSystem)
    (trial : T.Trial) (region : T.Region) : Prop :=
  framework.inertialCoordinateSystem inertial →
    framework.acceleratedRelativeTo accelerated inertial →
      framework.universalFreeFallIn trial region →
        framework.acceleratedDescriptionMatchesGravity
            accelerated region ∧
          framework.acceleratedAndGravitationalDescriptionsEquivalent
            inertial accelerated region

/-- Exact paper-level bridge from the two motivations to extended relativity. -/
def RelativityExtensionCalculation
    (framework : RelativityFramework T)
    (situation : T.Situation)
    (inertial accelerated : T.CoordinateSystem)
    (region : T.Region) : Prop :=
  framework.noAPrioriPreferredReferenceSystems situation →
    framework.acceleratedDescriptionMatchesGravity accelerated region →
      framework.acceleratedAndGravitationalDescriptionsEquivalent
          inertial accelerated region →
        framework.extendedRelativityPostulate situation ∧
          framework.gravityTheoryRequired situation

/-- Sections 3-4: rods and clocks fail to give direct rotating coordinates. -/
def RotatingMeasurementCalculation
    (framework : RelativityFramework T)
    (coordinates : T.CoordinateSystem) : Prop :=
  framework.rotatingCoordinateSystem coordinates →
    ¬framework.euclideanRodGeometryValid coordinates ∧
      ¬framework.globalIdenticalClockTimeValid coordinates ∧
      ¬framework.directRodClockCoordinateMeaning coordinates

/--
The coincidence argument supplies covariance only through an explicit
calculation. It does not define physical equivalence by coordinate form.
-/
def GeneralCovarianceCalculation
    (framework : RelativityFramework T)
    (law : T.Law) (situation : T.Situation)
    (coordinates : T.CoordinateSystem) : Prop :=
  framework.AdmissibleCoordinateReexpressionScope →
    framework.coordinatesServeAsEventLabels coordinates →
      framework.experienceReducibleToCoincidences situation →
        (∀ transformation,
          framework.admissibleTransformation transformation →
            framework.coincidencesPreservedBy transformation) →
          (framework.selectedLawCovarianceContext).LawCovariant law

/-- Section 4: local special relativity and tensor conversion identify g. -/
def MetricIdentificationCalculation
    (framework : RelativityFramework T)
    (metric : T.Metric) (situation : T.Situation)
    (region : T.Region) : Prop :=
  framework.localSpecialRelativityValid region →
    framework.invariantLineElementIn region →
      framework.metricRepresentsLineElement metric region ∧
        framework.metricDeterminesRodClockMeasurements metric region ∧
          framework.metricDescribesGravitationalField metric situation ∧
          framework.metricDeterminesSpacetimeGeometry metric situation

def MetricMeaningResult
    (framework : RelativityFramework T)
    (metric : T.Metric) (situation : T.Situation)
    (region : T.Region) : Prop :=
  framework.metricRepresentsLineElement metric region ∧
    framework.metricDeterminesRodClockMeasurements metric region ∧
      framework.metricDescribesGravitationalField metric situation ∧
        framework.metricDeterminesSpacetimeGeometry metric situation

/--
Journal p. 802, equation (45): Einstein defines the gravitational-field
components Gamma with the minus sign relative to the Christoffel bracket used
earlier in the paper.
-/
def EquationFortyFiveConnectionSignFormulaAt
    (framework : RelativityFramework T)
    (metric : T.Metric) : Prop :=
  ∀ coordinates : CoordinatePoint, ∀ tau mu nu : Fin 4,
    framework.connectionComponentValueAt
        (framework.connectionOfMetric metric) coordinates tau mu nu =
      -framework.christoffelSecondKindValueAt
        metric coordinates mu nu tau

/--
Journal p. 802, equation (46): the free point's coordinate acceleration is
the imported double coordinate sum of Gamma times the two coordinate
velocities. This retains Einstein's equation-(45) Gamma convention.
-/
def EquationFortySixGeodesicComponentFormulaAt
    (framework : RelativityFramework T)
    (metric : T.Metric) (worldline : T.Worldline) : Prop :=
  ∀ tau : Fin 4, ∀ parameter : Real,
    let coordinates : CoordinatePoint :=
      fun index =>
        framework.worldlineCoordinateValueAt worldline index parameter
    framework.worldlineCoordinateSecondDerivativeValueAt
        worldline tau parameter =
      framework.coordinatePairSumValueAt (fun mu nu =>
        framework.connectionComponentValueAt
            (framework.connectionOfMetric metric) coordinates tau mu nu *
          framework.worldlineCoordinateFirstDerivativeValueAt
              worldline mu parameter *
            framework.worldlineCoordinateFirstDerivativeValueAt
              worldline nu parameter)

def EquationFortyFiveThroughFortySixGeodesicFormulaBundleAt
    (framework : RelativityFramework T)
    (metric : T.Metric) (worldline : T.Worldline) : Prop :=
  framework.EquationFortyFiveConnectionSignFormulaAt metric ∧
    framework.EquationFortySixGeodesicComponentFormulaAt metric worldline

/-- Section 13: coordinate conversion of local straight motion. -/
def LocalGeodesicCalculation
    (framework : RelativityFramework T)
    (metric : T.Metric) (body : T.Body)
    (worldline : T.Worldline) (situation : T.Situation)
    (localCoordinates : T.CoordinateSystem)
    (region : T.Region) : Prop :=
  framework.MetricMeaningResult metric situation region →
    framework.localSpecialRelativityValid region →
      framework.freeBodyWorldline body worldline situation →
        framework.straightUniformIn worldline localCoordinates →
          framework.geodesicIn worldline metric situation ∧
            framework.satisfiesMetricGeodesicEquation
              worldline metric situation ∧
            framework.connectionRepresentsGravitationalField
              (framework.connectionOfMetric metric) situation ∧
            framework.motionIndependentOfBodyComposition
              worldline situation ∧
              framework.EquationFortyFiveThroughFortySixGeodesicFormulaBundleAt
                metric worldline

def LocalMotionResult
    (framework : RelativityFramework T)
    (metric : T.Metric) (worldline : T.Worldline)
    (situation : T.Situation) : Prop :=
  framework.geodesicIn worldline metric situation ∧
    framework.satisfiesMetricGeodesicEquation
      worldline metric situation ∧
      framework.connectionRepresentsGravitationalField
        (framework.connectionOfMetric metric) situation ∧
      framework.motionIndependentOfBodyComposition
        worldline situation

def GeneralMotionResult
    (framework : RelativityFramework T)
    (metric : T.Metric) (worldline : T.Worldline)
    (situation : T.Situation) : Prop :=
  framework.geodesicIn worldline metric situation ∧
    framework.satisfiesMetricGeodesicEquation
      worldline metric situation ∧
      framework.motionIndependentOfBodyComposition worldline situation

/--
Einstein's explicitly stated natural extension from locally reducible fields
to gravitational fields not removable throughout a finite region.
-/
def GeneralGeodesicExtension
    (framework : RelativityFramework T)
    (metric : T.Metric) (body : T.Body)
    (worldline : T.Worldline) (situation : T.Situation) : Prop :=
  framework.LocalMotionResult metric worldline situation →
    framework.freeBodyWorldline body worldline situation →
      framework.GeneralMotionResult metric worldline situation

/--
Journal p. 800, equation (43): the full four-index Riemann-Christoffel
component has the printed `-d_tau + d_sigma - bracket*bracket +
bracket*bracket` ordering. Each Christoffel bracket keeps its original two
lower indices followed by its upper index; repeated alpha is an imported
finite-coordinate sum.
-/
def EquationFortyThreeRiemannChristoffelFormulaAt
    (framework : RelativityFramework T)
    (metric : T.Metric) : Prop :=
  ∀ coordinates : CoordinatePoint, ∀ rho mu sigma tau : Fin 4,
    framework.riemannCurvatureComponentValueAt
        (framework.curvatureTensorOf
          (framework.connectionOfMetric metric))
        coordinates rho mu sigma tau =
      -framework.coordinateDerivativeValueAt
          (fun point =>
            framework.christoffelSecondKindValueAt
              metric point mu sigma rho)
          coordinates tau +
        framework.coordinateDerivativeValueAt
          (fun point =>
            framework.christoffelSecondKindValueAt
              metric point mu tau rho)
          coordinates sigma -
        framework.coordinateIndexSumValueAt (fun alpha =>
          framework.christoffelSecondKindValueAt
              metric coordinates mu sigma alpha *
            framework.christoffelSecondKindValueAt
              metric coordinates alpha tau rho) +
        framework.coordinateIndexSumValueAt (fun alpha =>
          framework.christoffelSecondKindValueAt
              metric coordinates mu tau alpha *
            framework.christoffelSecondKindValueAt
              metric coordinates alpha sigma rho)

/--
Journal p. 801, equation (44): the R-part of Einstein's contracted
second-rank tensor, with the repeated alpha and alpha-beta indices represented
by imported coordinate sums.
-/
def EquationFortyFourRComponentValueAt
    (framework : RelativityFramework T)
    (metric : T.Metric) (coordinates : CoordinatePoint)
    (mu nu : Fin 4) : Real :=
  -framework.coordinateIndexSumValueAt (fun alpha =>
      framework.coordinateDerivativeValueAt
        (fun point =>
          framework.christoffelSecondKindValueAt
            metric point mu nu alpha)
        coordinates alpha) +
    framework.coordinatePairSumValueAt (fun alpha beta =>
      framework.christoffelSecondKindValueAt
          metric coordinates mu alpha beta *
        framework.christoffelSecondKindValueAt
          metric coordinates nu beta alpha)

/--
Journal p. 801, equation (44): the S-part carrying derivatives of
log(sqrt(-g)) before Einstein specializes to sqrt(-g) = 1.
-/
def EquationFortyFourSComponentValueAt
    (framework : RelativityFramework T)
    (metric : T.Metric) (coordinates : CoordinatePoint)
    (mu nu : Fin 4) : Real :=
  framework.coordinateSecondDerivativeValueAt
      (framework.logSquareRootNegativeDeterminantValueAt metric)
      coordinates mu nu -
    framework.coordinateIndexSumValueAt (fun alpha =>
      framework.christoffelSecondKindValueAt
          metric coordinates mu nu alpha *
        framework.coordinateDerivativeValueAt
          (framework.logSquareRootNegativeDeterminantValueAt metric)
          coordinates alpha)

/-- Journal p. 801 contracts the upper rho with the last lower index.
This source convention is the negative of the usual modern Ricci convention. -/
def EquationFortyFourIndexContractionAt
    (framework : RelativityFramework T)
    (metric : T.Metric) : Prop :=
  ∀ coordinates : CoordinatePoint, ∀ mu nu : Fin 4,
    framework.contractedCurvatureComponentValueAt
        (framework.contractedCurvatureOf
          (framework.curvatureTensorOf
            (framework.connectionOfMetric metric)))
        coordinates mu nu =
      framework.coordinateIndexSumValueAt (fun rho =>
        framework.riemannCurvatureComponentValueAt
          (framework.curvatureTensorOf (framework.connectionOfMetric metric))
          coordinates rho mu nu rho)

/-- Journal p. 801, equation (44): retain both the actual index contraction
of equation (43) and its separate R_mu_nu + S_mu_nu evaluation. -/
def EquationFortyFourContractedCurvatureFormulaAt
    (framework : RelativityFramework T)
    (metric : T.Metric) : Prop :=
  framework.EquationFortyFourIndexContractionAt metric ∧
  ∀ coordinates : CoordinatePoint, ∀ mu nu : Fin 4,
    framework.contractedCurvatureComponentValueAt
        (framework.contractedCurvatureOf
          (framework.curvatureTensorOf
            (framework.connectionOfMetric metric)))
        coordinates mu nu =
      framework.EquationFortyFourRComponentValueAt
          metric coordinates mu nu +
        framework.EquationFortyFourSComponentValueAt
          metric coordinates mu nu

/--
Journal p. 803, the second line of equation (47): the selected coordinates
carry sqrt(-g) = 1 at every admissible coordinate point.
-/
def EquationFortySevenUnimodularCoordinateFormulaAt
    (framework : RelativityFramework T)
    (metric : T.Metric) (coordinates : T.CoordinateSystem) : Prop :=
  ∀ point : CoordinatePoint,
    framework.coordinatePointAdmissibleIn point coordinates →
      framework.squareRootNegativeDeterminantValueAt metric point = 1

/--
Journal p. 803, the first line of equation (47): in the selected unimodular
coordinates, the contracted vacuum equation is the summed derivative of
Gamma plus its quadratic Gamma-Gamma term.
-/
def EquationFortySevenVacuumComponentFormulaAt
    (framework : RelativityFramework T)
    (metric : T.Metric) (coordinates : T.CoordinateSystem) : Prop :=
  ∀ point : CoordinatePoint,
    framework.coordinatePointAdmissibleIn point coordinates →
      ∀ mu nu : Fin 4,
        framework.coordinateIndexSumValueAt (fun alpha =>
            framework.coordinateDerivativeValueAt
              (fun fieldPoint =>
                framework.connectionComponentValueAt
                  (framework.connectionOfMetric metric)
                  fieldPoint alpha mu nu)
              point alpha) +
          framework.coordinatePairSumValueAt (fun alpha beta =>
            framework.connectionComponentValueAt
                (framework.connectionOfMetric metric)
                point alpha mu beta *
              framework.connectionComponentValueAt
                (framework.connectionOfMetric metric)
                point beta nu alpha) = 0

/-- The geometric vacuum equation before its unimodular component rewrite. -/
def EquationFortySevenContractedVacuumFormulaAt
    (framework : RelativityFramework T)
    (metric : T.Metric) (coordinates : T.CoordinateSystem) : Prop :=
  ∀ point : CoordinatePoint,
    framework.coordinatePointAdmissibleIn point coordinates →
      ∀ mu nu : Fin 4,
        framework.contractedCurvatureComponentValueAt
          (framework.contractedCurvatureOf
            (framework.curvatureTensorOf (framework.connectionOfMetric metric)))
          point mu nu = 0

def EquationFortySevenVacuumFormulaBundleAt
    (framework : RelativityFramework T)
    (metric : T.Metric) (coordinates : T.CoordinateSystem) : Prop :=
  framework.EquationFortySevenUnimodularCoordinateFormulaAt
      metric coordinates ∧
    framework.EquationFortySevenVacuumComponentFormulaAt
      metric coordinates ∧
    framework.EquationFortySevenContractedVacuumFormulaAt metric coordinates

/--
Journal p. 807, equation (52): in the selected unimodular coordinates, the
mixed-index divergence of inverse metric times Gamma equals the trace-adjusted
sum of gravitational and matter energy components. Coordinate derivatives and
sums remain imported operations.
-/
def EquationFiftyTwoMixedSourcedComponentFormulaAt
    (framework : RelativityFramework T)
    (metric : T.Metric) (energy : T.EnergyTensor)
    (coordinates : T.CoordinateSystem) : Prop :=
  ∀ point : CoordinatePoint,
    framework.coordinatePointAdmissibleIn point coordinates →
      ∀ mu sigma : Fin 4,
        framework.coordinateIndexSumValueAt (fun alpha =>
            framework.coordinateDerivativeValueAt
              (fun fieldPoint =>
                framework.coordinateIndexSumValueAt (fun beta =>
                  framework.inverseMetricComponentValueAt
                      metric fieldPoint sigma beta *
                    framework.connectionComponentValueAt
                      (framework.connectionOfMetric metric)
                        fieldPoint alpha mu beta))
              point alpha) =
          -framework.gravitationalCouplingValue *
            ((framework.gravitationalEnergyMixedComponentValueAt
                  metric point mu sigma +
                framework.matterEnergyMixedComponentValueAt
                  energy point mu sigma) -
              (1 / 2 : Real) *
                coordinateKroneckerDeltaValueAt mu sigma *
                  (framework.gravitationalEnergyTraceValueAt
                      metric point +
                    framework.energyTraceValueAt
                      (framework.energyTraceOf energy) point))

/--
Journal p. 808, equation (53): the covariant Gamma-derivative plus
Gamma-Gamma expression equals the trace-adjusted covariant matter source.
This is the component equation that replaces the vacuum equation (47).
-/
def EquationFiftyThreeCovariantSourcedComponentFormulaAt
    (framework : RelativityFramework T)
    (metric : T.Metric) (energy : T.EnergyTensor)
    (coordinates : T.CoordinateSystem) : Prop :=
  ∀ point : CoordinatePoint,
    framework.coordinatePointAdmissibleIn point coordinates →
      ∀ mu nu : Fin 4,
        framework.coordinateIndexSumValueAt (fun alpha =>
            framework.coordinateDerivativeValueAt
              (fun fieldPoint =>
                framework.connectionComponentValueAt
                  (framework.connectionOfMetric metric)
                  fieldPoint alpha mu nu)
              point alpha) +
          framework.coordinatePairSumValueAt (fun alpha beta =>
            framework.connectionComponentValueAt
                (framework.connectionOfMetric metric)
                point alpha mu beta *
              framework.connectionComponentValueAt
                (framework.connectionOfMetric metric)
                point beta nu alpha) =
          -framework.gravitationalCouplingValue *
            (framework.matterEnergyCovariantComponentValueAt
                energy point mu nu -
              (1 / 2 : Real) *
                framework.covariantMetricComponentValueAt
                  metric point mu nu *
                  framework.energyTraceValueAt
                    (framework.energyTraceOf energy) point)

/--
Equations (52)-(53) retain the shared unimodular coordinate scope and both
displayed sourced component forms instead of collapsing them to a field-
equation label.
-/
def EquationFiftyTwoThroughFiftyThreeSourcedFormulaBundleAt
    (framework : RelativityFramework T)
    (metric : T.Metric) (energy : T.EnergyTensor)
    (coordinates : T.CoordinateSystem) : Prop :=
  framework.EquationFortySevenUnimodularCoordinateFormulaAt
      metric coordinates ∧
    framework.EquationFiftyTwoMixedSourcedComponentFormulaAt
      metric energy coordinates ∧
    framework.EquationFiftyThreeCovariantSourcedComponentFormulaAt
      metric energy coordinates

/-- Sections 11-12: construct the Riemann tensor from the metric connection. -/
def CurvatureTensorCalculation
    (framework : RelativityFramework T)
    (metric : T.Metric) (situation : T.Situation) : Prop :=
  framework.metricDeterminesSpacetimeGeometry metric situation →
    framework.physicalMetric metric →
      framework.metricCurvatureConstructed metric situation ∧
        framework.EquationFortyThreeRiemannChristoffelFormulaAt metric

/--
Section 12: contract the already constructed Riemann tensor to the covariant
second-rank tensor used in the vacuum field equation.
-/
def CurvatureContractionCalculation
    (framework : RelativityFramework T)
    (metric : T.Metric) (situation : T.Situation) : Prop :=
  framework.metricCurvatureConstructed metric situation →
    framework.metricContractedCurvatureConstructed metric situation ∧
      framework.EquationFortyFourContractedCurvatureFormulaAt metric

/--
Section 14: select the vacuum equation while allowing Ricci-flat curvature.
-/
def VacuumEquationSelection
    (framework : RelativityFramework T)
    (metric : T.Metric) (situation : T.Situation)
    (coordinates : T.CoordinateSystem) : Prop :=
  framework.selectedLawCovarianceContext.LawCovariant
      framework.gravitationalLaw →
    framework.matterAbsent situation →
      framework.metricContractedCurvatureConstructed metric situation →
        framework.EquationFortyFourContractedCurvatureFormulaAt metric →
        framework.unimodularCoordinateCondition coordinates →
          framework.secondOrderLinearHighestDerivatives
              framework.gravitationalLaw →
            framework.minimalArbitrarinessAmongCandidates
                framework.gravitationalLaw →
              framework.vacuumFieldEquationSatisfied metric situation ∧
                framework.nonflatVacuumFieldAllowed metric situation ∧
                framework.EquationFortySevenVacuumFormulaBundleAt
                  metric coordinates

def VacuumEquationResult
    (framework : RelativityFramework T)
    (metric : T.Metric) (situation : T.Situation) : Prop :=
  framework.vacuumFieldEquationSatisfied metric situation ∧
    framework.nonflatVacuumFieldAllowed metric situation

/--
Sections 16-17: the sourced-equation calculation supplies equation (52).
Einstein's separate statement that relativity alone does not justify the
source insertion is retained as an explicit interpretive input downstream.
-/
def SourcedFieldEquationCalculation
    (framework : RelativityFramework T)
    (metric : T.Metric) (source : T.Source)
    (energy : T.EnergyTensor) (situation : T.Situation)
    (coordinates : T.CoordinateSystem) : Prop :=
  framework.VacuumEquationResult metric situation →
    framework.selectedLawCovarianceContext.LawCovariant
        framework.gravitationalLaw →
      framework.matterEnergyTensorDefined source energy situation →
        framework.inertialMassIsEnergy situation →
          framework.allEnergyGravitates situation →
            framework.unimodularCoordinateCondition coordinates →
              framework.selectedEquationUsesTraceAdjustedMatterSource
                  metric energy ∧
                framework.EquationFiftyTwoThroughFiftyThreeSourcedFormulaBundleAt
                  metric energy coordinates ∧
                  (framework.selectedEquationUsesTraceAdjustedMatterSource
                      metric energy →
                    framework.EquationFiftyTwoThroughFiftyThreeSourcedFormulaBundleAt
                      metric energy coordinates →
                      framework.selectedSourcedFieldEquationSatisfied
                        metric source energy situation)

/--
Sections 17-18: conservation and energy exchange from the field equation.
The ordinary divergence law applies to the coordinate-dependent total
matter-plus-gravity complex in the same `sqrt(-g) = 1` coordinates.
-/
def ConservationAndMatterCalculation
    (framework : RelativityFramework T)
    (metric : T.Metric) (source : T.Source)
    (energy : T.EnergyTensor) (situation : T.Situation)
    (coordinates : T.CoordinateSystem) : Prop :=
  framework.selectedSourcedFieldEquationSatisfied
      metric source energy situation →
    framework.unimodularCoordinateCondition coordinates →
      framework.selectedTotalEnergyComplexCombinesMatterAndGravity
          energy coordinates situation ∧
        (framework.selectedTotalEnergyComplexCombinesMatterAndGravity
            energy coordinates situation →
          ∀ component,
            (framework.selectedConservationDifferentialSource metric energy coordinates component).DifferentialInput) ∧
          framework.matterEnergyMomentumCovariantlyDivergenceFree
            energy situation ∧
          framework.gravitationalFieldTransfersEnergyMomentum
            energy situation ∧
          framework.matterEquationsConstrainedByFieldEquations
            source situation ∧
          (framework.materialProcessCharacterizedByFourIndependentDifferentialEquations
              source situation →
            framework.fieldEquationsDetermineMaterialProcess
              source situation)

/--
Section 19: Einstein supplies the pressure-density-velocity form of the
frictionless adiabatic-fluid energy tensor before inserting it into the
already established matter balance equation. The displayed coordinate
condition remains part of this fluid setup; the covariant matter balance is
supplied separately by the preceding conservation route.
-/
def FluidMaterialSetup
    (framework : RelativityFramework T)
    (fluid : T.Fluid) (pressure : T.Pressure) (density : T.Density)
    (velocity : T.FourVelocity) (equationOfState : T.EquationOfState)
    (energy : T.EnergyTensor) (metric : T.Metric)
    (situation : T.Situation) (coordinates : T.CoordinateSystem) : Prop :=
  framework.unimodularCoordinateCondition coordinates ∧
    framework.frictionlessAdiabaticFluid fluid ∧
      framework.pressureAssignedToFluid pressure fluid ∧
        framework.densityAssignedToFluid density fluid ∧
          framework.equationOfStateRelates
              equationOfState pressure density ∧
            framework.fourVelocityDescribesFluid
                velocity fluid situation ∧
              framework.fourVelocityNormalizedByMetric
                  velocity metric situation ∧
                framework.fluidEnergyTensorHasPressureDensityVelocityForm
                    energy pressure density velocity metric situation

def HydrodynamicMaterialCalculation
    (framework : RelativityFramework T)
    (fluid : T.Fluid) (pressure : T.Pressure) (density : T.Density)
    (velocity : T.FourVelocity) (equationOfState : T.EquationOfState)
    (energy : T.EnergyTensor) (metric : T.Metric)
    (situation : T.Situation) (coordinates : T.CoordinateSystem)
    (eulerEquation : T.MaterialEquation) : Prop :=
  framework.FluidMaterialSetup fluid pressure density velocity
      equationOfState energy metric situation coordinates →
    framework.matterEnergyMomentumCovariantlyDivergenceFree
        energy situation →
      framework.matterBalanceSpecializesToEulerEquation
          energy eulerEquation situation ∧
        framework.eulerEquationAndStateDetermineFluidMotion
          eulerEquation equationOfState velocity fluid metric situation

theorem fluid_tensor_and_covariant_balance_yield_general_relativistic_euler_motion
    (framework : RelativityFramework T)
    (fluid : T.Fluid) (pressure : T.Pressure) (density : T.Density)
    (velocity : T.FourVelocity) (equationOfState : T.EquationOfState)
    (energy : T.EnergyTensor) (metric : T.Metric)
    (situation : T.Situation) (coordinates : T.CoordinateSystem)
    (eulerEquation : T.MaterialEquation)
    (setup :
      framework.FluidMaterialSetup fluid pressure density velocity
        equationOfState energy metric situation coordinates)
    (matterBalance :
      framework.matterEnergyMomentumCovariantlyDivergenceFree
        energy situation)
    (calculation :
      framework.HydrodynamicMaterialCalculation fluid pressure density
        velocity equationOfState energy metric situation coordinates
          eulerEquation) :
    framework.matterBalanceSpecializesToEulerEquation
        energy eulerEquation situation ∧
      framework.eulerEquationAndStateDetermineFluidMotion
        eulerEquation equationOfState velocity fluid metric situation :=
  calculation setup matterBalance

/--
Imported extensionality of Einstein's coordinate derivative on the selected
coordinate chart. This is the mathematical input needed to differentiate the
equation-(59) identity without pretending that an arbitrary derivative field
is definitionally local.
-/
def CoordinateDerivativeRespectsAdmissibleEqualityAt
    (framework : RelativityFramework T)
    (coordinates : T.CoordinateSystem) : Prop :=
  ∀ (left right : CoordinatePoint → Real)
      (point : CoordinatePoint) (index : Fin 4),
    framework.coordinatePointAdmissibleIn point coordinates →
      (∀ fieldPoint : CoordinatePoint,
        framework.coordinatePointAdmissibleIn fieldPoint coordinates →
          left fieldPoint = right fieldPoint) →
        framework.coordinateDerivativeValueAt left point index =
          framework.coordinateDerivativeValueAt right point index

/-- Imported subtraction law for the selected coordinate derivative. -/
def CoordinateDerivativeSubtractsAt
    (framework : RelativityFramework T)
    (coordinates : T.CoordinateSystem) : Prop :=
  ∀ (left right : CoordinatePoint → Real)
      (point : CoordinatePoint) (index : Fin 4),
    framework.coordinatePointAdmissibleIn point coordinates →
      framework.coordinateDerivativeValueAt
          (fun fieldPoint => left fieldPoint - right fieldPoint)
          point index =
        framework.coordinateDerivativeValueAt left point index -
          framework.coordinateDerivativeValueAt right point index

/--
The imported equality of mixed coordinate derivatives used when Einstein says
that equation (60) follows from equation (59). It is stated only for the
selected electromagnetic potential and selected coordinate chart.
-/
def PotentialMixedCoordinateDerivativesCommuteAt
    (framework : RelativityFramework T)
    (potential : T.ElectromagneticPotential)
    (coordinates : T.CoordinateSystem) : Prop :=
  ∀ point : CoordinatePoint,
    framework.coordinatePointAdmissibleIn point coordinates →
      ∀ component first second : Fin 4,
        framework.coordinateDerivativeValueAt
            (fun firstPoint =>
              framework.coordinateDerivativeValueAt
                (fun secondPoint =>
                  framework.electromagneticPotentialCovariantComponentValueAt
                    potential secondPoint component)
                firstPoint first)
            point second =
          framework.coordinateDerivativeValueAt
            (fun firstPoint =>
              framework.coordinateDerivativeValueAt
                (fun secondPoint =>
                  framework.electromagneticPotentialCovariantComponentValueAt
                    potential secondPoint component)
                firstPoint second)
            point first

/--
Journal p. 812, equation (59): Einstein's covariant field components are the
coordinate curl of the covariant potential, with his printed order
`partial_sigma phi_rho - partial_rho phi_sigma`.
-/
def EquationFiftyNinePotentialCurlFormulaAt
    (framework : RelativityFramework T)
    (potential : T.ElectromagneticPotential)
    (field : T.ElectromagneticField)
    (coordinates : T.CoordinateSystem) : Prop :=
  ∀ point : CoordinatePoint,
    framework.coordinatePointAdmissibleIn point coordinates →
      ∀ rho sigma : Fin 4,
        framework.electromagneticFieldCovariantComponentValueAt
            field point rho sigma =
          framework.coordinateDerivativeValueAt
              (fun fieldPoint =>
                framework.electromagneticPotentialCovariantComponentValueAt
                  potential fieldPoint rho)
              point sigma -
            framework.coordinateDerivativeValueAt
              (fun fieldPoint =>
                framework.electromagneticPotentialCovariantComponentValueAt
                  potential fieldPoint sigma)
              point rho

/--
Journal p. 812, equation (60): the cyclic derivative of the covariant field
vanishes. The three index positions retain Einstein's printed
`(rho,sigma,tau)` order.
-/
def EquationSixtyHomogeneousMaxwellFormulaAt
    (framework : RelativityFramework T)
    (field : T.ElectromagneticField)
    (coordinates : T.CoordinateSystem) : Prop :=
  ∀ point : CoordinatePoint,
    framework.coordinatePointAdmissibleIn point coordinates →
      ∀ rho sigma tau : Fin 4,
        framework.coordinateDerivativeValueAt
            (fun fieldPoint =>
              framework.electromagneticFieldCovariantComponentValueAt
                field fieldPoint rho sigma)
            point tau +
          framework.coordinateDerivativeValueAt
            (fun fieldPoint =>
              framework.electromagneticFieldCovariantComponentValueAt
                field fieldPoint sigma tau)
            point rho +
          framework.coordinateDerivativeValueAt
            (fun fieldPoint =>
              framework.electromagneticFieldCovariantComponentValueAt
                field fieldPoint tau rho)
            point sigma = 0

/--
Equation (59) already fixes the antisymmetry that Einstein packages as a
covariant six-vector; a field-strength label alone would not.
-/
theorem equation_fifty_nine_yields_antisymmetric_field
    (framework : RelativityFramework T)
    (potential : T.ElectromagneticPotential)
    (field : T.ElectromagneticField)
    (coordinates : T.CoordinateSystem)
    (potentialCurl :
      framework.EquationFiftyNinePotentialCurlFormulaAt
        potential field coordinates) :
    ∀ point : CoordinatePoint,
      framework.coordinatePointAdmissibleIn point coordinates →
        ∀ rho sigma : Fin 4,
          framework.electromagneticFieldCovariantComponentValueAt
              field point rho sigma =
            -framework.electromagneticFieldCovariantComponentValueAt
              field point sigma rho := by
  intro point pointAdmissible rho sigma
  rw [potentialCurl point pointAdmissible rho sigma,
    potentialCurl point pointAdmissible sigma rho]
  ring

/--
Einstein's “from (59) follows (60)” step is checked from the printed
potential curl plus only the explicitly imported derivative extensionality,
subtraction, and commuting-partials laws.
-/
theorem equation_fifty_nine_and_commuting_partials_yield_equation_sixty
    (framework : RelativityFramework T)
    (potential : T.ElectromagneticPotential)
    (field : T.ElectromagneticField)
    (coordinates : T.CoordinateSystem)
    (derivativeExtensionality :
      framework.CoordinateDerivativeRespectsAdmissibleEqualityAt coordinates)
    (derivativeSubtracts :
      framework.CoordinateDerivativeSubtractsAt coordinates)
    (mixedPartials :
      framework.PotentialMixedCoordinateDerivativesCommuteAt
        potential coordinates)
    (potentialCurl :
      framework.EquationFiftyNinePotentialCurlFormulaAt
        potential field coordinates) :
    framework.EquationSixtyHomogeneousMaxwellFormulaAt
      field coordinates := by
  intro point pointAdmissible rho sigma tau
  have derivativeRhoSigma :
      framework.coordinateDerivativeValueAt
          (fun fieldPoint =>
            framework.electromagneticFieldCovariantComponentValueAt
              field fieldPoint rho sigma)
          point tau =
        framework.coordinateDerivativeValueAt
          (fun fieldPoint =>
            framework.coordinateDerivativeValueAt
                (fun potentialPoint =>
                  framework.electromagneticPotentialCovariantComponentValueAt
                    potential potentialPoint rho)
                fieldPoint sigma -
              framework.coordinateDerivativeValueAt
                (fun potentialPoint =>
                  framework.electromagneticPotentialCovariantComponentValueAt
                    potential potentialPoint sigma)
                fieldPoint rho)
          point tau := by
    apply derivativeExtensionality
    · exact pointAdmissible
    · intro fieldPoint fieldPointAdmissible
      exact potentialCurl fieldPoint fieldPointAdmissible rho sigma
  have derivativeSigmaTau :
      framework.coordinateDerivativeValueAt
          (fun fieldPoint =>
            framework.electromagneticFieldCovariantComponentValueAt
              field fieldPoint sigma tau)
          point rho =
        framework.coordinateDerivativeValueAt
          (fun fieldPoint =>
            framework.coordinateDerivativeValueAt
                (fun potentialPoint =>
                  framework.electromagneticPotentialCovariantComponentValueAt
                    potential potentialPoint sigma)
                fieldPoint tau -
              framework.coordinateDerivativeValueAt
                (fun potentialPoint =>
                  framework.electromagneticPotentialCovariantComponentValueAt
                    potential potentialPoint tau)
                fieldPoint sigma)
          point rho := by
    apply derivativeExtensionality
    · exact pointAdmissible
    · intro fieldPoint fieldPointAdmissible
      exact potentialCurl fieldPoint fieldPointAdmissible sigma tau
  have derivativeTauRho :
      framework.coordinateDerivativeValueAt
          (fun fieldPoint =>
            framework.electromagneticFieldCovariantComponentValueAt
              field fieldPoint tau rho)
          point sigma =
        framework.coordinateDerivativeValueAt
          (fun fieldPoint =>
            framework.coordinateDerivativeValueAt
                (fun potentialPoint =>
                  framework.electromagneticPotentialCovariantComponentValueAt
                    potential potentialPoint tau)
                fieldPoint rho -
              framework.coordinateDerivativeValueAt
                (fun potentialPoint =>
                  framework.electromagneticPotentialCovariantComponentValueAt
                    potential potentialPoint rho)
                fieldPoint tau)
          point sigma := by
    apply derivativeExtensionality
    · exact pointAdmissible
    · intro fieldPoint fieldPointAdmissible
      exact potentialCurl fieldPoint fieldPointAdmissible tau rho
  have splitRhoSigma :=
    derivativeSubtracts
      (fun fieldPoint =>
        framework.coordinateDerivativeValueAt
          (fun potentialPoint =>
            framework.electromagneticPotentialCovariantComponentValueAt
              potential potentialPoint rho)
          fieldPoint sigma)
      (fun fieldPoint =>
        framework.coordinateDerivativeValueAt
          (fun potentialPoint =>
            framework.electromagneticPotentialCovariantComponentValueAt
              potential potentialPoint sigma)
          fieldPoint rho)
      point tau pointAdmissible
  have splitSigmaTau :=
    derivativeSubtracts
      (fun fieldPoint =>
        framework.coordinateDerivativeValueAt
          (fun potentialPoint =>
            framework.electromagneticPotentialCovariantComponentValueAt
              potential potentialPoint sigma)
          fieldPoint tau)
      (fun fieldPoint =>
        framework.coordinateDerivativeValueAt
          (fun potentialPoint =>
            framework.electromagneticPotentialCovariantComponentValueAt
              potential potentialPoint tau)
          fieldPoint sigma)
      point rho pointAdmissible
  have splitTauRho :=
    derivativeSubtracts
      (fun fieldPoint =>
        framework.coordinateDerivativeValueAt
          (fun potentialPoint =>
            framework.electromagneticPotentialCovariantComponentValueAt
              potential potentialPoint tau)
          fieldPoint rho)
      (fun fieldPoint =>
        framework.coordinateDerivativeValueAt
          (fun potentialPoint =>
            framework.electromagneticPotentialCovariantComponentValueAt
              potential potentialPoint rho)
          fieldPoint tau)
      point sigma pointAdmissible
  have commuteRho :=
    mixedPartials point pointAdmissible rho sigma tau
  have commuteSigma :=
    mixedPartials point pointAdmissible sigma rho tau
  have commuteTau :=
    mixedPartials point pointAdmissible tau sigma rho
  rw [derivativeRhoSigma, derivativeSigmaTau, derivativeTauRho,
    splitRhoSigma, splitSigmaTau, splitTauRho, commuteRho,
    commuteSigma, commuteTau]
  ring

/-- Journal p. 813, equation (62): raise both field indices with the metric. -/
def EquationSixtyTwoRaisedFieldComponentValueAt
    (framework : RelativityFramework T)
    (field : T.ElectromagneticField) (metric : T.Metric)
    (point : CoordinatePoint) (mu nu : Fin 4) : Real :=
  framework.coordinatePairSumValueAt (fun alpha beta =>
    framework.inverseMetricComponentValueAt metric point mu alpha *
      framework.inverseMetricComponentValueAt metric point nu beta *
        framework.electromagneticFieldCovariantComponentValueAt
          field point alpha beta)

def EquationSixtyTwoRaisedFieldFormulaAt
    (framework : RelativityFramework T)
    (field : T.ElectromagneticField) (metric : T.Metric)
    (coordinates : T.CoordinateSystem) : Prop :=
  ∀ point : CoordinatePoint,
    framework.coordinatePointAdmissibleIn point coordinates →
      ∀ mu nu : Fin 4,
        framework.electromagneticFieldContravariantComponentValueAt
            field point mu nu =
          framework.EquationSixtyTwoRaisedFieldComponentValueAt
            field metric point mu nu

/--
Journal p. 813, equation (63): in the selected determinant-one coordinates,
the ordinary divergence of the raised field is the contravariant current.
-/
def EquationSixtyThreeInhomogeneousMaxwellFormulaAt
    (framework : RelativityFramework T)
    (field : T.ElectromagneticField) (current : T.ElectricCurrent)
    (coordinates : T.CoordinateSystem) : Prop :=
  ∀ point : CoordinatePoint,
    framework.coordinatePointAdmissibleIn point coordinates →
      ∀ mu : Fin 4,
        framework.coordinateIndexSumValueAt (fun nu =>
            framework.coordinateDerivativeValueAt
              (fun fieldPoint =>
                framework.electromagneticFieldContravariantComponentValueAt
                  field fieldPoint mu nu)
              point nu) =
          framework.electricCurrentContravariantComponentValueAt
            current point mu

/-- Journal p. 814, equation (65): the field-current inner product. -/
def EquationSixtyFiveForceDensityComponentValueAt
    (framework : RelativityFramework T)
    (field : T.ElectromagneticField) (current : T.ElectricCurrent)
    (point : CoordinatePoint) (sigma : Fin 4) : Real :=
  framework.coordinateIndexSumValueAt (fun mu =>
    framework.electromagneticFieldCovariantComponentValueAt
        field point sigma mu *
      framework.electricCurrentContravariantComponentValueAt
        current point mu)

def EquationSixtyFiveForceDensityFormulaAt
    (framework : RelativityFramework T)
    (field : T.ElectromagneticField) (current : T.ElectricCurrent)
    (forceDensity : T.ElectromagneticForceDensity)
    (coordinates : T.CoordinateSystem) : Prop :=
  ∀ point : CoordinatePoint,
    framework.coordinatePointAdmissibleIn point coordinates →
      ∀ sigma : Fin 4,
        framework.electromagneticForceCovariantComponentValueAt
            forceDensity point sigma =
          framework.EquationSixtyFiveForceDensityComponentValueAt
            field current point sigma

/--
Journal p. 815, equation (66a): Einstein's mixed electromagnetic energy
components, including the printed minus sign and one-quarter trace term.
-/
noncomputable def EquationSixtySixAEnergyMixedComponentValueAt
    (framework : RelativityFramework T)
    (field : T.ElectromagneticField)
    (point : CoordinatePoint) (sigma nu : Fin 4) : Real :=
  -framework.coordinateIndexSumValueAt (fun alpha =>
      framework.electromagneticFieldCovariantComponentValueAt
          field point sigma alpha *
        framework.electromagneticFieldContravariantComponentValueAt
          field point nu alpha) +
    (1 / 4 : Real) * coordinateKroneckerDeltaValueAt nu sigma *
      framework.coordinatePairSumValueAt (fun alpha beta =>
        framework.electromagneticFieldCovariantComponentValueAt
            field point alpha beta *
          framework.electromagneticFieldContravariantComponentValueAt
            field point alpha beta)

def EquationSixtySixAEnergyTensorFormulaAt
    (framework : RelativityFramework T)
    (field : T.ElectromagneticField) (energy : T.EnergyTensor)
    (coordinates : T.CoordinateSystem) : Prop :=
  ∀ point : CoordinatePoint,
    framework.coordinatePointAdmissibleIn point coordinates →
      ∀ sigma nu : Fin 4,
        framework.electromagneticEnergyMixedComponentValueAt
            energy point sigma nu =
          framework.EquationSixtySixAEnergyMixedComponentValueAt
            field point sigma nu

/--
The metric-exchange term in journal p. 815, equation (66):
`one-half g^(tau mu) partial_sigma g_(mu nu) T_tau^nu`.
-/
noncomputable def EquationSixtySixMetricExchangeComponentValueAt
    (framework : RelativityFramework T)
    (energy : T.EnergyTensor) (metric : T.Metric)
    (point : CoordinatePoint) (sigma : Fin 4) : Real :=
  (1 / 2 : Real) *
    framework.coordinateIndexSumValueAt (fun tau =>
      framework.coordinatePairSumValueAt (fun mu nu =>
        framework.inverseMetricComponentValueAt metric point tau mu *
          framework.coordinateDerivativeValueAt
            (fun fieldPoint =>
              framework.covariantMetricComponentValueAt
                metric fieldPoint mu nu)
            point sigma *
          framework.electromagneticEnergyMixedComponentValueAt
            energy point tau nu))

/--
Journal p. 815, equation (66): the force covector equals the ordinary
divergence of the mixed electromagnetic energy components minus the
metric-exchange term. The intervening tensor algebra remains an imported
paper calculation, but the displayed balance is not collapsed to a label.
-/
def EquationSixtySixEnergyBalanceFormulaAt
    (framework : RelativityFramework T)
    (forceDensity : T.ElectromagneticForceDensity)
    (energy : T.EnergyTensor) (metric : T.Metric)
    (coordinates : T.CoordinateSystem) : Prop :=
  ∀ point : CoordinatePoint,
    framework.coordinatePointAdmissibleIn point coordinates →
      ∀ sigma : Fin 4,
        framework.electromagneticForceCovariantComponentValueAt
            forceDensity point sigma =
          framework.coordinateIndexSumValueAt (fun nu =>
              framework.coordinateDerivativeValueAt
                (fun fieldPoint =>
                  framework.electromagneticEnergyMixedComponentValueAt
                    energy fieldPoint sigma nu)
                point nu) -
            framework.EquationSixtySixMetricExchangeComponentValueAt
              energy metric point sigma

/--
The covariant value-level core of journal pp. 812-815. Equations (61), (60b),
(64), (63a), and (65a) are the separate three-dimensional special-relativity
dictionary; this bundle retains the coordinate-covariant equations
(59), (60), (62), (63), (65), (66), and (66a) together with the exact imported
calculus laws used for Einstein's (59)-to-(60) step.
-/
def CovariantElectromagneticFormulaBundleAt
    (framework : RelativityFramework T)
    (potential : T.ElectromagneticPotential)
    (field : T.ElectromagneticField) (current : T.ElectricCurrent)
    (forceDensity : T.ElectromagneticForceDensity)
    (energy : T.EnergyTensor) (metric : T.Metric)
    (coordinates : T.CoordinateSystem) : Prop :=
  framework.EquationFortySevenUnimodularCoordinateFormulaAt
      metric coordinates ∧
    framework.CoordinateDerivativeRespectsAdmissibleEqualityAt coordinates ∧
      framework.CoordinateDerivativeSubtractsAt coordinates ∧
        framework.PotentialMixedCoordinateDerivativesCommuteAt
          potential coordinates ∧
          framework.EquationFiftyNinePotentialCurlFormulaAt
            potential field coordinates ∧
            framework.EquationSixtyHomogeneousMaxwellFormulaAt
              field coordinates ∧
              framework.EquationSixtyTwoRaisedFieldFormulaAt
                field metric coordinates ∧
                framework.EquationSixtyThreeInhomogeneousMaxwellFormulaAt
                  field current coordinates ∧
                  framework.EquationSixtyFiveForceDensityFormulaAt
                    field current forceDensity coordinates ∧
                    framework.EquationSixtySixAEnergyTensorFormulaAt
                      field energy coordinates ∧
                      framework.EquationSixtySixEnergyBalanceFormulaAt
                        forceDensity energy metric coordinates

/--
Journal p. 813, equation (61): the six covariant field components are
identified with the unprimed magnetic and electric three-vectors. Paper
indices 1,2,3,4 appear as zero-based Fin values 0,1,2,3.
-/
def EquationSixtyOneThreeDimensionalFieldDictionaryAt
    (framework : RelativityFramework T)
    (field : T.ElectromagneticField)
    (coordinates : T.CoordinateSystem) : Prop :=
  ∀ point : CoordinatePoint,
    framework.coordinatePointAdmissibleIn point coordinates →
      framework.electromagneticFieldCovariantComponentValueAt
          field point (spatialCoordinateIndex 1) (spatialCoordinateIndex 2) =
        framework.electromagneticMagneticFieldComponentValueAt
          field point 0 ∧
      framework.electromagneticFieldCovariantComponentValueAt
          field point (spatialCoordinateIndex 2) (spatialCoordinateIndex 0) =
        framework.electromagneticMagneticFieldComponentValueAt
          field point 1 ∧
      framework.electromagneticFieldCovariantComponentValueAt
          field point (spatialCoordinateIndex 0) (spatialCoordinateIndex 1) =
        framework.electromagneticMagneticFieldComponentValueAt
          field point 2 ∧
      framework.electromagneticFieldCovariantComponentValueAt
          field point (spatialCoordinateIndex 0) fourthCoordinateIndex =
        framework.electromagneticElectricFieldComponentValueAt
          field point 0 ∧
      framework.electromagneticFieldCovariantComponentValueAt
          field point (spatialCoordinateIndex 1) fourthCoordinateIndex =
        framework.electromagneticElectricFieldComponentValueAt
          field point 1 ∧
      framework.electromagneticFieldCovariantComponentValueAt
          field point (spatialCoordinateIndex 2) fourthCoordinateIndex =
        framework.electromagneticElectricFieldComponentValueAt
          field point 2

/--
Journal p. 813, equation (60b): equation (60) is written as
partial_t h + rot e = 0 and div h = 0 in three-dimensional vector
notation. Curl and divergence remain imported paper-local operations.
-/
def EquationSixtyBThreeDimensionalHomogeneousMaxwellFormulaAt
    (framework : RelativityFramework T)
    (field : T.ElectromagneticField)
    (coordinates : T.CoordinateSystem) : Prop :=
  (∀ point : CoordinatePoint,
    framework.coordinatePointAdmissibleIn point coordinates →
      ∀ axis : SpatialIndex,
        framework.coordinateDerivativeValueAt
            (fun fieldPoint =>
              framework.electromagneticMagneticFieldComponentValueAt
                field fieldPoint axis)
            point fourthCoordinateIndex +
          framework.spatialCurlComponentValueAt
            (fun fieldPoint component =>
              framework.electromagneticElectricFieldComponentValueAt
                field fieldPoint component)
            point axis = 0) ∧
    (∀ point : CoordinatePoint,
      framework.coordinatePointAdmissibleIn point coordinates →
        framework.spatialDivergenceValueAt
          (fun fieldPoint component =>
            framework.electromagneticMagneticFieldComponentValueAt
              field fieldPoint component)
          point = 0)

/--
Journal p. 813, equation (64): the six contravariant field components are
identified with the primed magnetic components and the negatives of the
primed electric components.
-/
def EquationSixtyFourThreeDimensionalRaisedFieldDictionaryAt
    (framework : RelativityFramework T)
    (field : T.ElectromagneticField)
    (coordinates : T.CoordinateSystem) : Prop :=
  ∀ point : CoordinatePoint,
    framework.coordinatePointAdmissibleIn point coordinates →
      framework.electromagneticFieldContravariantComponentValueAt
          field point (spatialCoordinateIndex 1) (spatialCoordinateIndex 2) =
        framework.electromagneticRaisedMagneticFieldComponentValueAt
          field point 0 ∧
      framework.electromagneticFieldContravariantComponentValueAt
          field point (spatialCoordinateIndex 2) (spatialCoordinateIndex 0) =
        framework.electromagneticRaisedMagneticFieldComponentValueAt
          field point 1 ∧
      framework.electromagneticFieldContravariantComponentValueAt
          field point (spatialCoordinateIndex 0) (spatialCoordinateIndex 1) =
        framework.electromagneticRaisedMagneticFieldComponentValueAt
          field point 2 ∧
      framework.electromagneticFieldContravariantComponentValueAt
          field point (spatialCoordinateIndex 0) fourthCoordinateIndex =
        -framework.electromagneticRaisedElectricFieldComponentValueAt
          field point 0 ∧
      framework.electromagneticFieldContravariantComponentValueAt
          field point (spatialCoordinateIndex 1) fourthCoordinateIndex =
        -framework.electromagneticRaisedElectricFieldComponentValueAt
          field point 1 ∧
      framework.electromagneticFieldContravariantComponentValueAt
          field point (spatialCoordinateIndex 2) fourthCoordinateIndex =
        -framework.electromagneticRaisedElectricFieldComponentValueAt
          field point 2

/--
The sentence following equation (64): in the special-relativistic metric
case, the primed magnetic and electric components agree with the unprimed
components introduced in equation (61).
-/
def EquationSixtyFourSpecialRelativisticAgreementAt
    (framework : RelativityFramework T)
    (field : T.ElectromagneticField) (metric : T.Metric)
    (coordinates : T.CoordinateSystem) : Prop :=
  framework.specialRelativisticMetricInCoordinates metric coordinates →
    ∀ point : CoordinatePoint,
      framework.coordinatePointAdmissibleIn point coordinates →
        ∀ axis : SpatialIndex,
          framework.electromagneticRaisedMagneticFieldComponentValueAt
              field point axis =
            framework.electromagneticMagneticFieldComponentValueAt
              field point axis ∧
          framework.electromagneticRaisedElectricFieldComponentValueAt
              field point axis =
            framework.electromagneticElectricFieldComponentValueAt
              field point axis

/--
The unnumbered current dictionary between equations (64) and (63a):
J^1,J^2,J^3 are the three current components and J^4 is charge density.
-/
def EquationSixtyThreeCurrentDictionaryAt
    (framework : RelativityFramework T)
    (current : T.ElectricCurrent)
    (coordinates : T.CoordinateSystem) : Prop :=
  ∀ point : CoordinatePoint,
    framework.coordinatePointAdmissibleIn point coordinates →
      framework.electricCurrentContravariantComponentValueAt
          current point (spatialCoordinateIndex 0) =
        framework.electricCurrentSpatialComponentValueAt current point 0 ∧
      framework.electricCurrentContravariantComponentValueAt
          current point (spatialCoordinateIndex 1) =
        framework.electricCurrentSpatialComponentValueAt current point 1 ∧
      framework.electricCurrentContravariantComponentValueAt
          current point (spatialCoordinateIndex 2) =
        framework.electricCurrentSpatialComponentValueAt current point 2 ∧
      framework.electricCurrentContravariantComponentValueAt
          current point fourthCoordinateIndex =
        framework.electricChargeDensityValueAt current point

/--
Journal p. 813, equation (63a): equation (63) becomes
rot h' - partial_t e' = i and div e' = rho.
-/
def EquationSixtyThreeAThreeDimensionalInhomogeneousMaxwellFormulaAt
    (framework : RelativityFramework T)
    (field : T.ElectromagneticField) (current : T.ElectricCurrent)
    (coordinates : T.CoordinateSystem) : Prop :=
  (∀ point : CoordinatePoint,
    framework.coordinatePointAdmissibleIn point coordinates →
      ∀ axis : SpatialIndex,
        framework.spatialCurlComponentValueAt
            (fun fieldPoint component =>
              framework.electromagneticRaisedMagneticFieldComponentValueAt
                field fieldPoint component)
            point axis -
          framework.coordinateDerivativeValueAt
            (fun fieldPoint =>
              framework.electromagneticRaisedElectricFieldComponentValueAt
                field fieldPoint axis)
            point fourthCoordinateIndex =
          framework.electricCurrentSpatialComponentValueAt
            current point axis) ∧
    (∀ point : CoordinatePoint,
      framework.coordinatePointAdmissibleIn point coordinates →
        framework.spatialDivergenceValueAt
          (fun fieldPoint component =>
            framework.electromagneticRaisedElectricFieldComponentValueAt
              field fieldPoint component)
          point =
          framework.electricChargeDensityValueAt current point)

/--
Journal p. 814, equation (65a): the spatial force components are
rho e + [i,h], while the fourth component is -(i,e).
-/
def EquationSixtyFiveAThreeDimensionalForceFormulaAt
    (framework : RelativityFramework T)
    (field : T.ElectromagneticField) (current : T.ElectricCurrent)
    (forceDensity : T.ElectromagneticForceDensity)
    (coordinates : T.CoordinateSystem) : Prop :=
  (∀ point : CoordinatePoint,
    framework.coordinatePointAdmissibleIn point coordinates →
      ∀ axis : SpatialIndex,
        framework.electromagneticForceCovariantComponentValueAt
            forceDensity point (spatialCoordinateIndex axis) =
          framework.electricChargeDensityValueAt current point *
              framework.electromagneticElectricFieldComponentValueAt
                field point axis +
            framework.spatialCrossProductComponentValueAt
              (fun component =>
                framework.electricCurrentSpatialComponentValueAt
                  current point component)
              (fun component =>
                framework.electromagneticMagneticFieldComponentValueAt
                  field point component)
              axis) ∧
    (∀ point : CoordinatePoint,
      framework.coordinatePointAdmissibleIn point coordinates →
        framework.electromagneticForceCovariantComponentValueAt
            forceDensity point fourthCoordinateIndex =
          -framework.spatialDotProductValue
            (fun component =>
              framework.electricCurrentSpatialComponentValueAt
                current point component)
            (fun component =>
              framework.electromagneticElectricFieldComponentValueAt
                field point component))

/--
The three-dimensional dictionary on journal pp. 813-814 is distinct from the
covariant formula bundle: it records the component identifications and vector
rewritings that Einstein uses to compare with ordinary Maxwell notation.
-/
def ThreeDimensionalElectromagneticDictionaryBundleAt
    (framework : RelativityFramework T)
    (field : T.ElectromagneticField) (current : T.ElectricCurrent)
    (forceDensity : T.ElectromagneticForceDensity)
    (metric : T.Metric)
    (coordinates : T.CoordinateSystem) : Prop :=
  framework.EquationSixtyOneThreeDimensionalFieldDictionaryAt
      field coordinates ∧
    framework.EquationSixtyBThreeDimensionalHomogeneousMaxwellFormulaAt
      field coordinates ∧
      framework.EquationSixtyFourThreeDimensionalRaisedFieldDictionaryAt
        field coordinates ∧
        framework.EquationSixtyFourSpecialRelativisticAgreementAt
          field metric coordinates ∧
          framework.EquationSixtyThreeCurrentDictionaryAt
            current coordinates ∧
            framework.EquationSixtyThreeAThreeDimensionalInhomogeneousMaxwellFormulaAt
              field current coordinates ∧
              framework.EquationSixtyFiveAThreeDimensionalForceFormulaAt
                field current forceDensity coordinates

/--
Section 20: the potential, field strength, raised-index field, and current
remain distinct data. The free-charge condition is not part of Maxwell's
general setup; Einstein invokes it only after deriving the force-density
balance.
-/
def ElectromagneticMaterialSetup
    (framework : RelativityFramework T)
    (potential : T.ElectromagneticPotential)
    (field : T.ElectromagneticField) (current : T.ElectricCurrent)
    (metric : T.Metric) (situation : T.Situation)
    (coordinates : T.CoordinateSystem) : Prop :=
  framework.unimodularCoordinateCondition coordinates ∧
    framework.electromagneticPotentialDefinesFieldStrength
        potential field ∧
      framework.metricRaisesElectromagneticFieldIndices metric field ∧
        framework.electricCurrentDefinedIn current situation

def ElectromagneticForceBalance
    (framework : RelativityFramework T)
    (field : T.ElectromagneticField) (current : T.ElectricCurrent)
    (forceDensity : T.ElectromagneticForceDensity)
    (energy : T.EnergyTensor) (metric : T.Metric)
    (situation : T.Situation) : Prop :=
  framework.electromagneticForceDensityHasFieldCurrentForm
      forceDensity field current situation ∧
    framework.electromagneticEnergyTensorConstructedFromField
        energy field metric situation ∧
      framework.electromagneticEnergyBalanceHasForceDensity
          forceDensity energy metric situation

def ElectromagneticMaterialCalculation
    (framework : RelativityFramework T)
    (potential : T.ElectromagneticPotential)
    (field : T.ElectromagneticField) (current : T.ElectricCurrent)
    (forceDensity : T.ElectromagneticForceDensity)
    (energy : T.EnergyTensor) (metric : T.Metric)
    (situation : T.Situation) (coordinates : T.CoordinateSystem) : Prop :=
  framework.ElectromagneticMaterialSetup potential field current
      metric situation coordinates →
    framework.CovariantElectromagneticFormulaBundleAt
        potential field current forceDensity energy metric coordinates ∧
      (framework.CovariantElectromagneticFormulaBundleAt
        potential field current forceDensity energy metric coordinates →
        framework.ThreeDimensionalElectromagneticDictionaryBundleAt
          field current forceDensity metric coordinates) ∧
        (framework.CovariantElectromagneticFormulaBundleAt
            potential field current forceDensity energy metric coordinates →
          framework.ThreeDimensionalElectromagneticDictionaryBundleAt
              field current forceDensity metric coordinates →
            framework.fieldStrengthSatisfiesHomogeneousMaxwell field situation ∧
              framework.fieldStrengthSatisfiesInhomogeneousMaxwell
                  field current metric situation ∧
                framework.ElectromagneticForceBalance
                    field current forceDensity energy metric situation ∧
                  framework.maxwellPoyntingLimitRecovered energy situation)

theorem electromagnetic_potential_and_metric_yield_covariant_maxwell_and_force_balance
    (framework : RelativityFramework T)
    (potential : T.ElectromagneticPotential)
    (field : T.ElectromagneticField) (current : T.ElectricCurrent)
    (forceDensity : T.ElectromagneticForceDensity)
    (energy : T.EnergyTensor) (metric : T.Metric)
    (situation : T.Situation) (coordinates : T.CoordinateSystem)
    (setup :
      framework.ElectromagneticMaterialSetup potential field current
        metric situation coordinates)
    (calculation :
      framework.ElectromagneticMaterialCalculation potential field current
        forceDensity energy metric situation coordinates) :
    framework.fieldStrengthSatisfiesHomogeneousMaxwell field situation ∧
      framework.fieldStrengthSatisfiesInhomogeneousMaxwell
          field current metric situation ∧
        framework.ElectromagneticForceBalance
            field current forceDensity energy metric situation ∧
          framework.maxwellPoyntingLimitRecovered energy situation :=
  let result := calculation setup
  result.2.2 result.1 (result.2.1 result.1)

/--
The Section 20 calculation retains Einstein's covariant displayed equations
instead of only returning named Maxwell and force-balance predicates.
-/
theorem electromagnetic_calculation_retains_covariant_formula_bundle
    (framework : RelativityFramework T)
    (potential : T.ElectromagneticPotential)
    (field : T.ElectromagneticField) (current : T.ElectricCurrent)
    (forceDensity : T.ElectromagneticForceDensity)
    (energy : T.EnergyTensor) (metric : T.Metric)
    (situation : T.Situation) (coordinates : T.CoordinateSystem)
    (setup :
      framework.ElectromagneticMaterialSetup potential field current
        metric situation coordinates)
    (calculation :
      framework.ElectromagneticMaterialCalculation potential field current
        forceDensity energy metric situation coordinates) :
    framework.CovariantElectromagneticFormulaBundleAt
      potential field current forceDensity energy metric coordinates :=
  (calculation setup).1

/--
The same Section 20 calculation separately retains Einstein's
three-dimensional Maxwell and force-component dictionary.
-/
theorem electromagnetic_calculation_retains_three_dimensional_dictionary
    (framework : RelativityFramework T)
    (potential : T.ElectromagneticPotential)
    (field : T.ElectromagneticField) (current : T.ElectricCurrent)
    (forceDensity : T.ElectromagneticForceDensity)
    (energy : T.EnergyTensor) (metric : T.Metric)
    (situation : T.Situation) (coordinates : T.CoordinateSystem)
    (setup :
      framework.ElectromagneticMaterialSetup potential field current
        metric situation coordinates)
    (calculation :
      framework.ElectromagneticMaterialCalculation potential field current
        forceDensity energy metric situation coordinates)
    (formula :
      framework.CovariantElectromagneticFormulaBundleAt
        potential field current forceDensity energy metric coordinates) :
    framework.ThreeDimensionalElectromagneticDictionaryBundleAt
      field current forceDensity metric coordinates :=
  (calculation setup).2.1 formula

def FreeChargeElectromagneticSetup
    (framework : RelativityFramework T)
    (current : T.ElectricCurrent) (field : T.ElectromagneticField)
    (situation : T.Situation) : Prop :=
  framework.freeElectricChargesUnderElectromagneticField
    current field situation

def FreeChargeElectromagneticBalanceCalculation
    (framework : RelativityFramework T)
    (field : T.ElectromagneticField) (current : T.ElectricCurrent)
    (forceDensity : T.ElectromagneticForceDensity)
    (energy : T.EnergyTensor) (metric : T.Metric)
    (situation : T.Situation) : Prop :=
  framework.ElectromagneticForceBalance
      field current forceDensity energy metric situation →
    framework.FreeChargeElectromagneticSetup current field situation →
      framework.freeElectricChargesMakeForceDensityVanish
          current field forceDensity situation ∧
        framework.vanishingForceDensityRecoversMatterBalance
            forceDensity energy situation ∧
          framework.matterEnergyMomentumCovariantlyDivergenceFree
            energy situation

theorem free_charge_condition_recovers_matter_balance_from_electromagnetic_force_balance
    (framework : RelativityFramework T)
    (field : T.ElectromagneticField) (current : T.ElectricCurrent)
    (forceDensity : T.ElectromagneticForceDensity)
    (energy : T.EnergyTensor) (metric : T.Metric)
    (situation : T.Situation)
    (forceBalance :
      framework.ElectromagneticForceBalance
        field current forceDensity energy metric situation)
    (freeChargeSetup :
      framework.FreeChargeElectromagneticSetup current field situation)
    (freeChargeCalculation :
      framework.FreeChargeElectromagneticBalanceCalculation
        field current forceDensity energy metric situation) :
    framework.freeElectricChargesMakeForceDensityVanish
        current field forceDensity situation ∧
      framework.vanishingForceDensityRecoversMatterBalance
          forceDensity energy situation ∧
        framework.matterEnergyMomentumCovariantlyDivergenceFree
          energy situation :=
  freeChargeCalculation forceBalance freeChargeSetup

def MaterialTheoryScope
    (framework : RelativityFramework T) (situation : T.Situation) : Prop :=
  ¬framework.relativityPostulateFixesNarrowMatterNature situation ∧
    ¬framework.electromagneticAndGravitationalFieldsEstablishMatterBasis
      situation

theorem material_generalization_leaves_matter_nature_and_unification_open
    (framework : RelativityFramework T) (situation : T.Situation)
    (scope : framework.MaterialTheoryScope situation) :
    ¬framework.relativityPostulateFixesNarrowMatterNature situation ∧
      ¬framework.electromagneticAndGravitationalFieldsEstablishMatterBasis
        situation :=
  scope

/-- Section 21: both approximation schemes needed for Newtonian gravity. -/
def NewtonianLimitCalculation
    (framework : RelativityFramework T)
    (approximation : T.Approximation)
    (metric : T.Metric) (source : T.Source)
    (energy : T.EnergyTensor) (worldline : T.Worldline)
    (situation : T.Situation) : Prop :=
  framework.GeneralMotionResult metric worldline situation →
    framework.selectedSourcedFieldEquationSatisfied
        metric source energy situation →
      framework.weakMetricDeviation approximation situation →
        framework.isolatedFiniteSource source situation →
          framework.slowTestBodyMotion approximation worldline →
            framework.quasiStaticSource approximation source →
              framework.matterDensityDominatesEnergyTensor
                  approximation energy →
                framework.neglectsSecondAndHigherOrders approximation →
                  framework.newtonianMotionEquationRecovered
                      approximation worldline situation ∧
                    framework.poissonEquationRecovered
                      approximation metric source situation ∧
                    framework.couplingMatchesNewtonConstant approximation ∧
                    framework.newtonianGravityRecovered
                      approximation situation

def NewtonianLimitResult
    (framework : RelativityFramework T)
    (approximation : T.Approximation) (situation : T.Situation) : Prop :=
  framework.couplingMatchesNewtonConstant approximation ∧
    framework.newtonianGravityRecovered approximation situation

/--
Section 22 selects a point-mass source, its first-order static solution, and
physically distinct near-source and distant-observer locations.
-/
def StaticPointMassComparisonSetup
    (framework : RelativityFramework T)
    (approximation : T.Approximation)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation) : Prop :=
  framework.pointMassSource source situation ∧
    framework.staticFirstOrderMetricSolution
        approximation metric source situation ∧
      framework.nearSourceLocation ≠
        framework.distantObservationLocation

theorem static_point_mass_comparison_uses_distinct_locations
    (framework : RelativityFramework T)
    {approximation : T.Approximation}
    {metric : T.Metric} {source : T.Source}
    {situation : T.Situation}
    (setup :
      framework.StaticPointMassComparisonSetup
        approximation metric source situation) :
    framework.nearSourceLocation ≠
      framework.distantObservationLocation :=
  setup.2.2

/--
Section 22: first-order static solution and the paper's observable outputs.
The unresolved redshift test is retained separately as an evidential input.
-/
def StaticFieldPredictionCalculation
    (framework : RelativityFramework T)
    (approximation : T.Approximation)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (redshift deflection perihelion : T.Phenomenon) : Prop :=
  framework.NewtonianLimitResult approximation situation →
    framework.pointMassSource source situation →
      framework.lightRayPassesPointMassSource
          framework.selectedLightRay source situation →
        framework.staticFirstOrderMetricSolution
            approximation metric source situation →
        framework.radialRodCoordinateContraction metric situation ∧
          framework.tangentialRodCoordinateLengthUnchanged
            metric situation ∧
          framework.clockRunsSlowerNearSource metric situation ∧
          framework.stellarSpectralRedshiftPredicted
            redshift situation ∧
          framework.lightDeflectionPredictedAt
            deflection framework.selectedLightRay
              situation solarLimbDeflectionPaperValue ∧
          framework.perihelionAdvancePredictedAt
            perihelion situation mercuryPerihelionPaperValue ∧
          framework.mercuryObservedResidualAt
            mercuryPerihelionPaperValue

/--
The light-ray part of section 22, separated from the rod, clock, redshift, and
orbit outputs. The selected ray passing the point-mass source is an explicit
physical premise rather than an implicit label on the predicted angle.
-/
def StaticLightDeflectionCalculation
    (framework : RelativityFramework T)
    (approximation : T.Approximation)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (deflection : T.Phenomenon) : Prop :=
  framework.pointMassSource source situation →
    framework.lightRayPassesPointMassSource
        framework.selectedLightRay source situation →
      framework.staticFirstOrderMetricSolution
          approximation metric source situation →
        framework.lightDeflectionPredictedAt
          deflection framework.selectedLightRay
            situation solarLimbDeflectionPaperValue

theorem static_field_prediction_supplies_light_deflection_calculation
    (framework : RelativityFramework T)
    (approximation : T.Approximation)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (redshift deflection perihelion : T.Phenomenon)
    (newtonian :
      framework.NewtonianLimitResult approximation situation)
    (calculation :
      framework.StaticFieldPredictionCalculation
        approximation metric source situation
          redshift deflection perihelion) :
    framework.StaticLightDeflectionCalculation
      approximation metric source situation deflection := by
  intro pointMass rayPasses solution
  exact
    (calculation newtonian pointMass rayPasses solution).2.2.2.2.1

/--
The clock and spectral part of section 22, separated from the rod, light
deflection, and perihelion calculations so that its exact shared content can
be compared with Einstein 1911.
-/
def StaticFrequencyShiftCalculation
    (framework : RelativityFramework T)
    (approximation : T.Approximation)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (redshift : T.Phenomenon) : Prop :=
  framework.StaticPointMassComparisonSetup
      approximation metric source situation →
    framework.staticGravitationalComparison
        framework.nearSourceLocation
          framework.distantObservationLocation situation ∧
      framework.sameKindLocalClocks
        framework.nearSourceLocation
          framework.distantObservationLocation situation ∧
      framework.signalTransferred
        framework.selectedLightSignal framework.nearSourceLocation
          framework.distantObservationLocation situation ∧
      framework.frequencyShiftRelativeToLocalClocks
        framework.selectedLightSignal framework.nearSourceLocation
          framework.distantObservationLocation situation ∧
      framework.localClockRatesDifferAt
        framework.nearSourceLocation
          framework.distantObservationLocation situation ∧
      framework.spectralShiftPredictedFor
        redshift framework.selectedLightSignal
          framework.nearSourceLocation
            framework.distantObservationLocation situation ∧
      framework.clockRunsSlowerNearSource metric situation ∧
      framework.stellarSpectralRedshiftPredicted redshift situation

def toGravitationalFrequencyShiftContext
    (framework : RelativityFramework T)
    (approximation : T.Approximation)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (redshift : T.Phenomenon) :
    GravitationalFrequencyShiftContext
      T.Approximation T.Situation T.Location T.Signal T.Phenomenon where
  selectedDescription := approximation
  selectedRegime := situation
  selectedEmitter := framework.nearSourceLocation
  selectedReceiver := framework.distantObservationLocation
  selectedSignal := framework.selectedLightSignal
  selectedPhenomenon := redshift
  validity :=
    { validAt := fun approximation situation =>
        framework.staticFirstOrderMetricSolution
          approximation metric source situation }
  staticGravitationalComparison :=
    framework.staticGravitationalComparison
  sameKindLocalClocks := framework.sameKindLocalClocks
  signalTransferred := framework.signalTransferred
  frequencyShiftRelativeToLocalClocks :=
    framework.frequencyShiftRelativeToLocalClocks
  localClockRatesDiffer := framework.localClockRatesDifferAt
  spectralShiftPredicted := framework.spectralShiftPredictedFor

def staticMetricFrequencyShiftModel
    (framework : RelativityFramework T)
    (approximation : T.Approximation)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (redshift : T.Phenomenon) :
    GravitationalFrequencyShiftModel
      T.Approximation T.Situation T.Location T.Signal T.Phenomenon :=
  framework.toGravitationalFrequencyShiftContext
      approximation metric source situation redshift
    |>.selectedModel

theorem static_metric_frequency_shift_model_retains_paper_semantics
    (framework : RelativityFramework T)
    (approximation : T.Approximation)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (redshift : T.Phenomenon) :
    framework.toGravitationalFrequencyShiftContext
        approximation metric source situation redshift
      |>.SelectedGravitationalFrequencyShiftSemanticsAt
        (framework.staticMetricFrequencyShiftModel
          approximation metric source situation redshift) :=
  rfl

/--
The selected static point-mass solution, distinct locations, stationary clock
comparison, and transferred signal supply exactly the shared pre-output setup.
-/
theorem static_point_mass_inputs_realize_shared_selected_frequency_setup
    (framework : RelativityFramework T)
    (approximation : T.Approximation)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (redshift : T.Phenomenon)
    (paperSetup :
      framework.StaticPointMassComparisonSetup
        approximation metric source situation)
    (staticComparison :
      framework.staticGravitationalComparison
        framework.nearSourceLocation
          framework.distantObservationLocation situation)
    (sameKindClocks :
      framework.sameKindLocalClocks
        framework.nearSourceLocation
          framework.distantObservationLocation situation)
    (signalTransfer :
      framework.signalTransferred
        framework.selectedLightSignal framework.nearSourceLocation
          framework.distantObservationLocation situation) :
    framework.toGravitationalFrequencyShiftContext
        approximation metric source situation redshift
      |>.SelectedFrequencyComparisonSetupAt
        (framework.staticMetricFrequencyShiftModel
          approximation metric source situation redshift) :=
  ⟨framework.static_metric_frequency_shift_model_retains_paper_semantics
      approximation metric source situation redshift,
    ⟨paperSetup.2.1, paperSetup.2.2, staticComparison,
      sameKindClocks, signalTransfer⟩⟩

/--
The shared frequency-shift model retains the selected approximation,
situation, near-source and distant locations, light signal, and redshift
phenomenon as six distinct physical indices.

Primary-source anchors: journal pp. 819-820, section 22.
-/
theorem static_metric_frequency_shift_model_retains_all_physical_indices
    (framework : RelativityFramework T)
    (approximation : T.Approximation)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (redshift : T.Phenomenon) :
    (framework.staticMetricFrequencyShiftModel
        approximation metric source situation redshift).description =
          approximation ∧
      (framework.staticMetricFrequencyShiftModel
          approximation metric source situation redshift).regime =
            situation ∧
        (framework.staticMetricFrequencyShiftModel
            approximation metric source situation redshift).emitter =
              framework.nearSourceLocation ∧
          (framework.staticMetricFrequencyShiftModel
              approximation metric source situation redshift).receiver =
                framework.distantObservationLocation ∧
            (framework.staticMetricFrequencyShiftModel
                approximation metric source situation redshift).signal =
                  framework.selectedLightSignal ∧
              (framework.staticMetricFrequencyShiftModel
                  approximation metric source situation redshift).phenomenon =
                    redshift := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def selectedGravitationalFrequencyShiftInterpretation
    (framework : RelativityFramework T)
    (approximation : T.Approximation)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (redshift : T.Phenomenon) :
    GravitationalFrequencyShiftInterpretation
      EinsteinVacuumTheory Einstein1916FrequencyWorld
        T.Approximation T.Situation T.Location T.Signal T.Phenomenon where
  theoryUsesFrequencyShiftModel := fun theory model =>
    theory = .generalRelativity ∧
      framework.staticFirstOrderMetricSolution
        model.description metric source model.regime
  frequencyShiftModelRepresentsWorld := fun model world =>
    world = .selectedStaticPointMassComparison ∧
      framework.pointMassSource source model.regime
  theoryClaim := fun _ model claim =>
    framework.toGravitationalFrequencyShiftContext
        approximation metric source situation redshift
      |>.ClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toGravitationalFrequencyShiftContext
        approximation metric source situation redshift
      |>.ClaimHoldsAt model claim

theorem static_metric_calculation_realizes_shared_frequency_bridge
    (framework : RelativityFramework T)
    (approximation : T.Approximation)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (redshift : T.Phenomenon)
    (paperSetup :
      framework.StaticPointMassComparisonSetup
        approximation metric source situation)
    (calculation :
      framework.StaticFrequencyShiftCalculation
        approximation metric source situation redshift) :
    framework.toGravitationalFrequencyShiftContext
        approximation metric source situation redshift
      |>.FrequencyShiftCalculationBridgeAt
        approximation framework.nearSourceLocation
          framework.distantObservationLocation
            framework.selectedLightSignal situation := by
  intro _
  exact (calculation paperSetup).2.2.2.1

theorem static_metric_calculation_realizes_shared_clock_bridge
    (framework : RelativityFramework T)
    (approximation : T.Approximation)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (redshift : T.Phenomenon)
    (paperSetup :
      framework.StaticPointMassComparisonSetup
        approximation metric source situation)
    (calculation :
      framework.StaticFrequencyShiftCalculation
        approximation metric source situation redshift) :
    framework.toGravitationalFrequencyShiftContext
        approximation metric source situation redshift
      |>.ClockRateInterpretationBridgeAt
        approximation framework.nearSourceLocation
          framework.distantObservationLocation
            framework.selectedLightSignal situation := by
  intro _ _
  exact (calculation paperSetup).2.2.2.2.1

theorem static_metric_calculation_realizes_shared_spectral_bridge
    (framework : RelativityFramework T)
    (approximation : T.Approximation)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (redshift : T.Phenomenon)
    (paperSetup :
      framework.StaticPointMassComparisonSetup
        approximation metric source situation)
    (calculation :
      framework.StaticFrequencyShiftCalculation
        approximation metric source situation redshift) :
    framework.toGravitationalFrequencyShiftContext
        approximation metric source situation redshift
      |>.SpectralShiftInterpretationBridgeAt
        approximation framework.nearSourceLocation
          framework.distantObservationLocation
            framework.selectedLightSignal redshift situation := by
  intro _ _
  exact (calculation paperSetup).2.2.2.2.2.1

theorem static_metric_inputs_make_shared_frequency_route_applicable
    (framework : RelativityFramework T)
    (approximation : T.Approximation)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (redshift : T.Phenomenon)
    (paperSetup :
      framework.StaticPointMassComparisonSetup
        approximation metric source situation)
    (calculation :
      framework.StaticFrequencyShiftCalculation
        approximation metric source situation redshift) :
    framework.toGravitationalFrequencyShiftContext
        approximation metric source situation redshift
      |>.FrequencyShiftRouteApplicableAt
        approximation framework.nearSourceLocation
          framework.distantObservationLocation
            framework.selectedLightSignal redshift situation := by
  have result := calculation paperSetup
  have selectedSetup :=
    framework.static_point_mass_inputs_realize_shared_selected_frequency_setup
      approximation metric source situation redshift paperSetup
        result.1 result.2.1 result.2.2.1
  exact
    framework.toGravitationalFrequencyShiftContext
        approximation metric source situation redshift
      |>.setup_and_bridges_make_frequency_shift_route_applicable
        selectedSetup.1 selectedSetup.2
        (framework.static_metric_calculation_realizes_shared_frequency_bridge
          approximation metric source situation redshift
            paperSetup calculation)
        (framework.static_metric_calculation_realizes_shared_clock_bridge
          approximation metric source situation redshift
            paperSetup calculation)
        (framework.static_metric_calculation_realizes_shared_spectral_bridge
          approximation metric source situation redshift
            paperSetup calculation)

/--
The 1916 source derivation retains the selected static point-mass comparison
and section 22's metric-to-clock calculation. It does not replay the 1911
accelerated-frame Doppler argument.
-/
def einstein1916FrequencyShiftDerivationObtains
    (framework : RelativityFramework T)
    (approximation : T.Approximation)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (redshift : T.Phenomenon) :
    Einstein1916FrequencyShiftDerivation → Prop
  | .staticMetricLocalClockComparison =>
      framework.StaticPointMassComparisonSetup
          approximation metric source situation ∧
        framework.StaticFrequencyShiftCalculation
          approximation metric source situation redshift

/--
Journal pp. 819-820, especially equation (72): the static metric fixes the
near-source clock rate, and the same calculation yields the local-clock
frequency relation and stellar spectral redshift. These source inputs
ordinarily realize the shared structural explanation without consuming the
established shared endpoint.
-/
theorem static_metric_source_inputs_realize_structural_gravitational_frequency_shift
    (framework : RelativityFramework T)
    (approximation : T.Approximation)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (redshift : T.Phenomenon)
    (paperSetup :
      framework.StaticPointMassComparisonSetup
        approximation metric source situation)
    (calculation :
      framework.StaticFrequencyShiftCalculation
        approximation metric source situation redshift) :
    framework.toGravitationalFrequencyShiftContext
        approximation metric source situation redshift
      |>.DirectStructuralGravitationalFrequencyShiftExplanationAt
        (framework.staticMetricFrequencyShiftModel
          approximation metric source situation redshift) := by
  exact
    GravitationalFrequencyShiftContext.applicable_route_realizes_structural_explanation
        (framework.toGravitationalFrequencyShiftContext
          approximation metric source situation redshift)
        (framework.staticMetricFrequencyShiftModel
          approximation metric source situation redshift)
        (framework.static_metric_frequency_shift_model_retains_paper_semantics
          approximation metric source situation redshift)
        (framework.static_metric_inputs_make_shared_frequency_route_applicable
          approximation metric source situation redshift
            paperSetup calculation)

/--
Journal pp. 819-820: the typed static-metric local-clock derivation retains
the point-mass setup and equation-(72) calculation while source-sensitively
explaining the same selected phenomenon.
-/
theorem
    static_metric_source_inputs_realize_source_structural_gravitational_frequency_shift
    (framework : RelativityFramework T)
    (approximation : T.Approximation)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (redshift : T.Phenomenon)
    (paperSetup :
      framework.StaticPointMassComparisonSetup
        approximation metric source situation)
    (calculation :
      framework.StaticFrequencyShiftCalculation
        approximation metric source situation redshift) :
    framework.toGravitationalFrequencyShiftContext
        approximation metric source situation redshift
      |>.DirectSourceStructuralGravitationalFrequencyShiftExplanationAt
        (framework.staticMetricFrequencyShiftModel
          approximation metric source situation redshift)
            .staticMetricLocalClockComparison
              (framework.einstein1916FrequencyShiftDerivationObtains
                approximation metric source situation redshift) := by
  exact
    GravitationalFrequencyShiftContext.source_derivation_and_applicable_route_realize_source_structural_explanation
        (framework.toGravitationalFrequencyShiftContext
          approximation metric source situation redshift)
        (framework.staticMetricFrequencyShiftModel
          approximation metric source situation redshift)
        Einstein1916FrequencyShiftDerivation.staticMetricLocalClockComparison
        (framework.einstein1916FrequencyShiftDerivationObtains
          approximation metric source situation redshift)
        (framework.static_metric_frequency_shift_model_retains_paper_semantics
          approximation metric source situation redshift)
        ⟨paperSetup, calculation⟩
        (framework.static_metric_inputs_make_shared_frequency_route_applicable
          approximation metric source situation redshift
            paperSetup calculation)

theorem static_metric_route_realizes_shared_gravitational_frequency_shift
    (framework : RelativityFramework T)
    (approximation : T.Approximation)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (redshift : T.Phenomenon)
    (paperSetup :
      framework.StaticPointMassComparisonSetup
        approximation metric source situation)
    (calculation :
      framework.StaticFrequencyShiftCalculation
        approximation metric source situation redshift) :
    framework.toGravitationalFrequencyShiftContext
        approximation metric source situation redshift
      |>.EstablishedGravitationalFrequencyShiftAt
        approximation framework.nearSourceLocation
          framework.distantObservationLocation
            framework.selectedLightSignal redshift situation := by
  exact
    framework.toGravitationalFrequencyShiftContext
        approximation metric source situation redshift
      |>.applicable_route_establishes_gravitational_frequency_shift
        (framework.static_metric_inputs_make_shared_frequency_route_applicable
          approximation metric source situation redshift
            paperSetup calculation)

/--
Einstein's section 22 route supplies one actual stationary local-clock
comparison at the selected static metric, rather than only implication-valued
calculation and interpretation bridges.

Primary-source anchors: journal pp. 819-820, especially equation (72), the
slower near-source clock, and the stellar spectral-redshift consequence.
-/
theorem static_metric_route_exhibits_nonvacuous_shared_gravitational_frequency_shift
    (framework : RelativityFramework T)
    (approximation : T.Approximation)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (redshift : T.Phenomenon)
    (paperSetup :
      framework.StaticPointMassComparisonSetup
        approximation metric source situation)
    (calculation :
      framework.StaticFrequencyShiftCalculation
        approximation metric source situation redshift) :
    framework.staticMetricFrequencyShiftModel
        approximation metric source situation redshift
      |>.NonvacuousGravitationalFrequencyShiftAt := by
  exact
    framework.toGravitationalFrequencyShiftContext
        approximation metric source situation redshift
      |>.established_shift_exhibits_nonvacuous_gravitational_frequency_shift
        (framework.static_metric_route_realizes_shared_gravitational_frequency_shift
          approximation metric source situation redshift
            paperSetup calculation)

theorem static_metric_frequency_shift_model_inputs_establish_theory_model_grounding
    (framework : RelativityFramework T)
    (approximation : T.Approximation)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (redshift : T.Phenomenon)
    (paperSetup :
      framework.StaticPointMassComparisonSetup
        approximation metric source situation)
    (staticComparison :
      framework.staticGravitationalComparison
        framework.nearSourceLocation
          framework.distantObservationLocation situation)
    (sameKindClocks :
      framework.sameKindLocalClocks
        framework.nearSourceLocation
          framework.distantObservationLocation situation)
    (signalTransfer :
      framework.signalTransferred
        framework.selectedLightSignal framework.nearSourceLocation
          framework.distantObservationLocation situation) :
    framework.toGravitationalFrequencyShiftContext
        approximation metric source situation redshift
      |>.TheoryModelGroundingAt
        (framework.selectedGravitationalFrequencyShiftInterpretation
          approximation metric source situation redshift)
        .generalRelativity .selectedStaticPointMassComparison
          (framework.staticMetricFrequencyShiftModel
            approximation metric source situation redshift) := by
  apply
    framework.toGravitationalFrequencyShiftContext
        approximation metric source situation redshift
      |>.theory_model_inputs_establish_grounding
        (framework.selectedGravitationalFrequencyShiftInterpretation
          approximation metric source situation redshift)
  · exact
      framework.static_point_mass_inputs_realize_shared_selected_frequency_setup
        approximation metric source situation redshift paperSetup
          staticComparison sameKindClocks signalTransfer
  · exact ⟨rfl, paperSetup.2.1⟩
  · exact ⟨rfl, paperSetup.1⟩
  · intro _claim modelClaim
    exact modelClaim
  · intro _claim modelClaim
    exact modelClaim

theorem static_metric_route_establishes_theory_model_grounded_frequency_shift
    (framework : RelativityFramework T)
    (approximation : T.Approximation)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (redshift : T.Phenomenon)
    (paperSetup :
      framework.StaticPointMassComparisonSetup
        approximation metric source situation)
    (calculation :
      framework.StaticFrequencyShiftCalculation
        approximation metric source situation redshift) :
    framework.toGravitationalFrequencyShiftContext
        approximation metric source situation redshift
      |>.TheoryModelGroundedGravitationalFrequencyShiftAt
        (framework.selectedGravitationalFrequencyShiftInterpretation
          approximation metric source situation redshift)
        .generalRelativity .selectedStaticPointMassComparison
          (framework.staticMetricFrequencyShiftModel
            approximation metric source situation redshift) := by
  let shared :=
    framework.toGravitationalFrequencyShiftContext
      approximation metric source situation redshift
  have established :=
    framework.static_metric_route_realizes_shared_gravitational_frequency_shift
      approximation metric source situation redshift
        paperSetup calculation
  have setupOutputs := calculation paperSetup
  exact
    shared
      |>.established_shift_and_grounding_establish_theory_model_grounded_frequency_shift
        (framework.selectedGravitationalFrequencyShiftInterpretation
          approximation metric source situation redshift)
        established
        (framework
          |>.static_metric_frequency_shift_model_inputs_establish_theory_model_grounding
            approximation metric source situation redshift
              paperSetup setupOutputs.1 setupOutputs.2.1
                setupOutputs.2.2.1)

theorem grounded_static_metric_frequency_shift_transfers_every_shared_claim
    (framework : RelativityFramework T)
    (approximation : T.Approximation)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (redshift : T.Phenomenon)
    (grounded :
      framework.toGravitationalFrequencyShiftContext
          approximation metric source situation redshift
        |>.TheoryModelGroundedGravitationalFrequencyShiftAt
          (framework.selectedGravitationalFrequencyShiftInterpretation
            approximation metric source situation redshift)
          .generalRelativity .selectedStaticPointMassComparison
          (framework.staticMetricFrequencyShiftModel
            approximation metric source situation redshift)) :
    ∀ claim,
      (framework.toGravitationalFrequencyShiftContext
          approximation metric source situation redshift
        |>.toTheoryModelContext
          (framework.selectedGravitationalFrequencyShiftInterpretation
            approximation metric source situation redshift)
        |>.theoryEntails
          (gravitationalFrequencyShiftTheoryAt
            EinsteinVacuumTheory.generalRelativity
            (framework.staticMetricFrequencyShiftModel
              approximation metric source situation redshift))
          claim ()) ∧
        (framework.toGravitationalFrequencyShiftContext
            approximation metric source situation redshift
          |>.toTheoryModelContext
            (framework.selectedGravitationalFrequencyShiftInterpretation
              approximation metric source situation redshift)
          |>.trueIn
            (gravitationalFrequencyShiftWorldAt
              Einstein1916FrequencyWorld.selectedStaticPointMassComparison
              (framework.staticMetricFrequencyShiftModel
                approximation metric source situation redshift))
            claim ()) :=
  framework.toGravitationalFrequencyShiftContext
      approximation metric source situation redshift
    |>.grounded_shift_transfers_all_selected_claims_to_theory_and_world
      grounded

def toGravitationalRayDeflectionContext
    (framework : RelativityFramework T)
    (approximation : T.Approximation)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (deflection : T.Phenomenon) :
    GravitationalRayDeflectionContext
      T.Approximation T.Situation T.LightRay ArcsecondMeasure where
  selectedDescription := approximation
  selectedRegime := situation
  selectedPropagationSetup := framework.selectedLightRay
  selectedDeflection := solarLimbDeflectionPaperValue
  validity :=
    { validAt := fun approximation situation =>
        framework.staticFirstOrderMetricSolution
          approximation metric source situation }
  gravitationalLightPropagationAt := fun ray situation =>
    framework.pointMassSource source situation ∧
      framework.lightRayPassesPointMassSource ray source situation
  deflectionCalculatedAt := fun description ray value situation =>
    description = approximation ∧
      framework.lightDeflectionPredictedAt
        deflection ray situation value
  deflectionMagnitudeNonzero := ArcsecondMeasure.Nonzero

def gravitationalRayDeflectionModel
    (framework : RelativityFramework T)
    (approximation : T.Approximation)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (deflection : T.Phenomenon) :
    GravitationalRayDeflectionModel
      T.Approximation T.Situation T.LightRay ArcsecondMeasure :=
  framework.toGravitationalRayDeflectionContext
      approximation metric source situation deflection
    |>.modelAt approximation situation framework.selectedLightRay
      solarLimbDeflectionPaperValue

theorem gravitational_ray_deflection_model_retains_paper_semantics
    (framework : RelativityFramework T)
    (approximation : T.Approximation)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (deflection : T.Phenomenon) :
    framework.toGravitationalRayDeflectionContext
        approximation metric source situation deflection
      |>.SelectedRayDeflectionSemanticsAt
        (framework.gravitationalRayDeflectionModel
          approximation metric source situation deflection) :=
  rfl

/--
The shared ray-deflection model retains the selected approximation,
point-mass situation, grazing light ray, and paper value of 1.7 arcseconds.

Primary-source anchors: journal pp. 819-822, section 22, especially equation
(74) on pp. 821-822.
-/
theorem gravitational_ray_deflection_model_retains_all_physical_indices
    (framework : RelativityFramework T)
    (approximation : T.Approximation)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (deflection : T.Phenomenon) :
    (framework.gravitationalRayDeflectionModel
        approximation metric source situation deflection).description =
          approximation ∧
      (framework.gravitationalRayDeflectionModel
          approximation metric source situation deflection).regime =
            situation ∧
        (framework.gravitationalRayDeflectionModel
            approximation metric source situation deflection).propagationSetup =
              framework.selectedLightRay ∧
          (framework.gravitationalRayDeflectionModel
              approximation metric source situation deflection).deflection =
                solarLimbDeflectionPaperValue := by
  exact ⟨rfl, rfl, rfl, rfl⟩

def selectedGravitationalRayDeflectionInterpretation
    (framework : RelativityFramework T)
    (approximation : T.Approximation)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (deflection : T.Phenomenon) :
    GravitationalRayDeflectionInterpretation
      EinsteinVacuumTheory Einstein1916DeflectionWorld
        T.Approximation T.Situation T.LightRay ArcsecondMeasure where
  theoryUsesRayDeflectionModel := fun theory model =>
    theory = .generalRelativity ∧
      model = framework.gravitationalRayDeflectionModel
        approximation metric source situation deflection
  rayDeflectionModelRepresentsWorld := fun model world =>
    world = .selectedStaticPointMassGrazingRay ∧
      model = framework.gravitationalRayDeflectionModel
        approximation metric source situation deflection
  theoryClaim := fun theory model claim =>
    theory = .generalRelativity ∧
      (framework.toGravitationalRayDeflectionContext
        approximation metric source situation deflection
        |>.ClaimHoldsAt model claim)
  physicalClaim := fun world model claim =>
    world = .selectedStaticPointMassGrazingRay ∧
      (framework.toGravitationalRayDeflectionContext
        approximation metric source situation deflection
        |>.ClaimHoldsAt model claim)

theorem static_metric_calculation_realizes_shared_deflection_bridge
    (framework : RelativityFramework T)
    (approximation : T.Approximation)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (deflection : T.Phenomenon)
    (calculation :
      framework.StaticLightDeflectionCalculation
        approximation metric source situation deflection) :
    framework.toGravitationalRayDeflectionContext
        approximation metric source situation deflection
      |>.DeflectionCalculationBridgeAt
        approximation framework.selectedLightRay
          solarLimbDeflectionPaperValue situation := by
  intro setup
  exact
    ⟨rfl, calculation setup.2.1 setup.2.2 setup.1⟩

theorem paper_value_realizes_shared_nonzero_ray_deflection_assessment
    (framework : RelativityFramework T)
    (metric : T.Metric) (source : T.Source)
    (deflection : T.Phenomenon)
    (approximation : T.Approximation)
    (situation : T.Situation) :
    framework.toGravitationalRayDeflectionContext
        approximation metric source situation deflection
      |>.NonzeroDeflectionAssessmentBridgeAt
        approximation framework.selectedLightRay
          solarLimbDeflectionPaperValue situation := by
  intro _
  exact solarLimbDeflectionPaperValue_is_nonzero

theorem static_metric_inputs_make_shared_ray_deflection_route_applicable
    (framework : RelativityFramework T)
    (approximation : T.Approximation)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (deflection : T.Phenomenon)
    (pointMass : framework.pointMassSource source situation)
    (rayPasses :
      framework.lightRayPassesPointMassSource
        framework.selectedLightRay source situation)
    (solution :
      framework.staticFirstOrderMetricSolution
        approximation metric source situation)
    (calculation :
      framework.StaticLightDeflectionCalculation
        approximation metric source situation deflection) :
    framework.toGravitationalRayDeflectionContext
        approximation metric source situation deflection
      |>.GravitationalRayDeflectionRouteApplicableAt
        (framework.gravitationalRayDeflectionModel
          approximation metric source situation deflection) :=
  framework.toGravitationalRayDeflectionContext
      approximation metric source situation deflection
    |>.setup_and_bridges_make_ray_deflection_route_applicable
      (framework.gravitational_ray_deflection_model_retains_paper_semantics
        approximation metric source situation deflection)
      ⟨solution, pointMass, rayPasses⟩
      (framework.static_metric_calculation_realizes_shared_deflection_bridge
        approximation metric source situation deflection calculation)
      (framework.paper_value_realizes_shared_nonzero_ray_deflection_assessment
        metric source deflection approximation situation)

/--
The 1916 source derivation retains the static point-mass solution, the selected
ray passing that source, and section 22's metric/null-ray calculation. It does
not replay the 1911 coordinate-light-speed/Huygens argument.
-/
def einstein1916RayDeflectionDerivationObtains
    (framework : RelativityFramework T)
    (approximation : T.Approximation)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (deflection : T.Phenomenon) :
    Einstein1916RayDeflectionDerivation → Prop
  | .staticMetricNullRaySolarDeflection =>
      framework.pointMassSource source situation ∧
        framework.lightRayPassesPointMassSource
            framework.selectedLightRay source situation ∧
          framework.staticFirstOrderMetricSolution
              approximation metric source situation ∧
            framework.StaticLightDeflectionCalculation
              approximation metric source situation deflection

/--
Journal pp. 819-822, equations (70), (73), and (74): the static point-mass
metric, null-ray propagation, and Huygens calculation yield the reported
nonzero solar bending. These raw inputs realize the ordinary shared structural
explanation without consuming the established deflection endpoint.
-/
theorem
    static_metric_ray_source_inputs_realize_structural_gravitational_ray_deflection
    (framework : RelativityFramework T)
    (approximation : T.Approximation)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (deflection : T.Phenomenon)
    (pointMass : framework.pointMassSource source situation)
    (rayPasses :
      framework.lightRayPassesPointMassSource
        framework.selectedLightRay source situation)
    (solution :
      framework.staticFirstOrderMetricSolution
        approximation metric source situation)
    (calculation :
      framework.StaticLightDeflectionCalculation
        approximation metric source situation deflection) :
    framework.toGravitationalRayDeflectionContext
        approximation metric source situation deflection
      |>.DirectStructuralGravitationalRayDeflectionExplanationAt
        (framework.gravitationalRayDeflectionModel
          approximation metric source situation deflection) := by
  exact
    GravitationalRayDeflectionContext.applicable_route_realizes_structural_gravitational_ray_deflection_explanation
        (framework.toGravitationalRayDeflectionContext
          approximation metric source situation deflection)
        (framework.gravitationalRayDeflectionModel
          approximation metric source situation deflection)
        (framework
          |>.static_metric_inputs_make_shared_ray_deflection_route_applicable
            approximation metric source situation deflection
              pointMass rayPasses solution calculation)

/-- Einstein 1916's typed static-metric derivation reconstructs the route. -/
theorem
    einstein_1916_ray_deflection_source_derivation_makes_shared_route_applicable
    (framework : RelativityFramework T)
    (approximation : T.Approximation)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (deflection : T.Phenomenon)
    (sourceDerivation :
      framework.einstein1916RayDeflectionDerivationObtains
        approximation metric source situation deflection
          .staticMetricNullRaySolarDeflection) :
    framework.toGravitationalRayDeflectionContext
        approximation metric source situation deflection
      |>.GravitationalRayDeflectionRouteApplicableAt
        (framework.gravitationalRayDeflectionModel
          approximation metric source situation deflection) := by
  rcases sourceDerivation with
    ⟨pointMass, rayPasses, solution, calculation⟩
  exact
    framework.static_metric_inputs_make_shared_ray_deflection_route_applicable
      approximation metric source situation deflection
        pointMass rayPasses solution calculation

/--
Journal pp. 819-822: the typed static-metric/null-ray derivation realizes the
stronger source-sensitive explanation without consuming the completed endpoint
or ordinary explanation.
-/
theorem
    static_metric_null_ray_solar_deflection_realizes_source_structural_gravitational_ray_deflection_explanation
    (framework : RelativityFramework T)
    (approximation : T.Approximation)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (deflection : T.Phenomenon)
    (pointMass : framework.pointMassSource source situation)
    (rayPasses :
      framework.lightRayPassesPointMassSource
        framework.selectedLightRay source situation)
    (solution :
      framework.staticFirstOrderMetricSolution
        approximation metric source situation)
    (calculation :
      framework.StaticLightDeflectionCalculation
        approximation metric source situation deflection) :
    framework.toGravitationalRayDeflectionContext
        approximation metric source situation deflection
      |>.DirectSourceStructuralGravitationalRayDeflectionExplanationAt
        (framework.gravitationalRayDeflectionModel
          approximation metric source situation deflection)
        .staticMetricNullRaySolarDeflection
        (framework.einstein1916RayDeflectionDerivationObtains
          approximation metric source situation deflection) := by
  have sourceDerivation :
      framework.einstein1916RayDeflectionDerivationObtains
        approximation metric source situation deflection
          .staticMetricNullRaySolarDeflection :=
    ⟨pointMass, rayPasses, solution, calculation⟩
  exact
    GravitationalRayDeflectionContext.source_derivation_and_applicable_route_realize_source_structural_gravitational_ray_deflection_explanation
        (framework.toGravitationalRayDeflectionContext
          approximation metric source situation deflection)
        (framework.gravitationalRayDeflectionModel
          approximation metric source situation deflection)
        Einstein1916RayDeflectionDerivation.staticMetricNullRaySolarDeflection
        (framework.einstein1916RayDeflectionDerivationObtains
          approximation metric source situation deflection)
        sourceDerivation
        (framework
          |>.einstein_1916_ray_deflection_source_derivation_makes_shared_route_applicable
            approximation metric source situation deflection
              sourceDerivation)

theorem static_metric_route_realizes_shared_gravitational_ray_deflection
    (framework : RelativityFramework T)
    (approximation : T.Approximation)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (deflection : T.Phenomenon)
    (pointMass : framework.pointMassSource source situation)
    (rayPasses :
      framework.lightRayPassesPointMassSource
        framework.selectedLightRay source situation)
    (solution :
      framework.staticFirstOrderMetricSolution
        approximation metric source situation)
    (calculation :
      framework.StaticLightDeflectionCalculation
        approximation metric source situation deflection) :
    framework.toGravitationalRayDeflectionContext
        approximation metric source situation deflection
      |>.EstablishedGravitationalRayDeflectionAt
        (framework.gravitationalRayDeflectionModel
          approximation metric source situation deflection) :=
  framework.toGravitationalRayDeflectionContext
      approximation metric source situation deflection
    |>.applicable_route_establishes_gravitational_ray_deflection
      (framework
        |>.static_metric_inputs_make_shared_ray_deflection_route_applicable
          approximation metric source situation deflection
            pointMass rayPasses solution calculation)

/--
The selected static-metric route directly realizes the shared ray-deflection
content at its named model: the valid first-order point-mass description,
passing light ray, calculated bending, and nonzero 1.7-arcsecond result hold
together.

Primary-source anchors: journal pp. 819-822, section 22, especially the
static solution (70), light-ray equation (73), deflection calculation (74),
and the stated 1.7-arcsecond solar bending.
-/
theorem
    static_metric_route_exhibits_nonvacuous_shared_gravitational_ray_deflection
    (framework : RelativityFramework T)
    (approximation : T.Approximation)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (deflection : T.Phenomenon)
    (pointMass : framework.pointMassSource source situation)
    (rayPasses :
      framework.lightRayPassesPointMassSource
        framework.selectedLightRay source situation)
    (solution :
      framework.staticFirstOrderMetricSolution
        approximation metric source situation)
    (calculation :
      framework.StaticLightDeflectionCalculation
        approximation metric source situation deflection) :
    framework.gravitationalRayDeflectionModel
        approximation metric source situation deflection
      |>.NonvacuousGravitationalRayDeflectionAt :=
  framework.toGravitationalRayDeflectionContext
      approximation metric source situation deflection
    |>.established_deflection_exhibits_nonvacuous_gravitational_ray_deflection
      (framework
        |>.static_metric_route_realizes_shared_gravitational_ray_deflection
          approximation metric source situation deflection
            pointMass rayPasses solution calculation)

/--
The section-22 comparison retains the static point-mass solution, actual
grazing ray, local-clock and null-ray calculations, separate spatial-rod
effects, slower near-source clock, and exact 1.7-arcsecond source value.
-/
def einstein1916OpticalHandoffDerivationObtains
    (framework : RelativityFramework T)
    (approximation : T.Approximation)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (redshift deflection : T.Phenomenon) :
    Einstein1916OpticalHandoffDerivation -> Prop
  | .staticMetricClockNullRaySpatialRodSolarOptics =>
      framework.pointMassSource source situation ∧
        framework.lightRayPassesPointMassSource
            framework.selectedLightRay source situation ∧
          framework.staticFirstOrderMetricSolution
              approximation metric source situation ∧
            framework.StaticPointMassComparisonSetup
                approximation metric source situation ∧
              framework.StaticFrequencyShiftCalculation
                  approximation metric source situation redshift ∧
                framework.StaticLightDeflectionCalculation
                    approximation metric source situation deflection ∧
                  framework.radialRodCoordinateContraction metric situation ∧
                    framework.tangentialRodCoordinateLengthUnchanged
                        metric situation ∧
                      framework.clockRunsSlowerNearSource metric situation ∧
                        (framework.gravitationalRayDeflectionModel
                          approximation metric source situation deflection).deflection.tenthsOfArcsecond = 17

/--
Section 22's clock/redshift and null-ray calculations share the same selected
static point-mass metric while retaining its distinct radial and tangential
spatial-rod effects. The printed `1.7` arcseconds is 170 hundredths.
-/
def staticMetricOpticalFrequencyRayHandoff
    (framework : RelativityFramework T)
    (approximation : T.Approximation)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (redshift deflection : T.Phenomenon) :
    GravitationalFrequencyRayHandoff
      T.Approximation T.Situation T.Location T.Signal T.Phenomenon
        T.LightRay ArcsecondMeasure where
  frequencyModel :=
    framework.staticMetricFrequencyShiftModel
      approximation metric source situation redshift
  rayModel :=
    framework.gravitationalRayDeflectionModel
      approximation metric source situation deflection
  derivationMode := .staticMetricNullRay
  signalAndRayRepresentCommonPropagationAt :=
    fun signal ray description regime =>
      signal = framework.selectedLightSignal /\
        ray = framework.selectedLightRay /\
          description = approximation /\
            regime = situation /\
              framework.pointMassSource source situation /\
                framework.lightRayPassesPointMassSource ray source situation
  deflectionHundredthsAt := fun value => value.tenthsOfArcsecond * 10
  reportedSolarDeflectionHundredths := 170
  paperLocalOpticalDerivationAt := fun frequency ray mode =>
    mode = .staticMetricNullRay /\
      frequency.signal = framework.selectedLightSignal /\
        ray.propagationSetup = framework.selectedLightRay /\
          framework.StaticPointMassComparisonSetup
              approximation metric source situation /\
            framework.StaticFrequencyShiftCalculation
                approximation metric source situation redshift /\
              framework.StaticLightDeflectionCalculation
                  approximation metric source situation deflection /\
                framework.radialRodCoordinateContraction metric situation /\
                  framework.tangentialRodCoordinateLengthUnchanged
                      metric situation /\
                    framework.clockRunsSlowerNearSource metric situation /\
                      ray.deflection.tenthsOfArcsecond = 17

/--
The static point-mass clock shift and null-ray calculation coexist with
Einstein's separate spatial-metric effects and the original `1.7`-arcsecond
prediction; they are not substituted by the 1911 Huygens derivation.
-/
theorem static_metric_clock_and_null_ray_realize_composed_solar_optics
    (framework : RelativityFramework T)
    (approximation : T.Approximation)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (redshift deflection : T.Phenomenon)
    (pointMass : framework.pointMassSource source situation)
    (rayPasses :
      framework.lightRayPassesPointMassSource
        framework.selectedLightRay source situation)
    (solution :
      framework.staticFirstOrderMetricSolution
        approximation metric source situation)
    (comparison :
      framework.StaticPointMassComparisonSetup
        approximation metric source situation)
    (frequencyCalculation :
      framework.StaticFrequencyShiftCalculation
        approximation metric source situation redshift)
    (deflectionCalculation :
      framework.StaticLightDeflectionCalculation
        approximation metric source situation deflection)
    (radialContraction :
      framework.radialRodCoordinateContraction metric situation)
    (tangentialUnchanged :
      framework.tangentialRodCoordinateLengthUnchanged metric situation) :
    (framework.staticMetricOpticalFrequencyRayHandoff
      approximation metric source situation redshift deflection)
        |>.NonvacuousGravitationalFrequencyAndRayDeflectionAt := by
  have clockSlower :=
    (frequencyCalculation comparison).2.2.2.2.2.2.1
  apply
    GravitationalFrequencyRayHandoff.frequency_handoff_and_ray_deflection_realize_composed_optical_prediction
      (framework.staticMetricOpticalFrequencyRayHandoff
        approximation metric source situation redshift deflection)
  · exact
      framework.static_metric_route_exhibits_nonvacuous_shared_gravitational_frequency_shift
        approximation metric source situation redshift
          comparison frequencyCalculation
  · refine ⟨⟨rfl, rfl, ?_, rfl, by change 0 < (170 : Nat); decide⟩, ?_⟩
    · exact ⟨rfl, rfl, rfl, rfl, pointMass, rayPasses⟩
    · exact ⟨rfl, rfl, rfl, comparison, frequencyCalculation,
        deflectionCalculation, radialContraction, tangentialUnchanged,
        clockSlower, rfl⟩
  · exact
      framework.static_metric_route_exhibits_nonvacuous_shared_gravitational_ray_deflection
        approximation metric source situation deflection
          pointMass rayPasses solution deflectionCalculation

/--
Einstein's 1916 source-sensitive optical composition retains separate
static-metric clock and null-ray derivations, their independent spatial-rod
comparison, and the original 1.7-arcsecond prediction.
-/
theorem
    static_metric_clock_and_null_ray_realize_source_sensitive_composed_solar_optics
    (framework : RelativityFramework T)
    (approximation : T.Approximation)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (redshift deflection : T.Phenomenon)
    (pointMass : framework.pointMassSource source situation)
    (rayPasses :
      framework.lightRayPassesPointMassSource
        framework.selectedLightRay source situation)
    (solution :
      framework.staticFirstOrderMetricSolution
        approximation metric source situation)
    (comparison :
      framework.StaticPointMassComparisonSetup
        approximation metric source situation)
    (frequencyCalculation :
      framework.StaticFrequencyShiftCalculation
        approximation metric source situation redshift)
    (deflectionCalculation :
      framework.StaticLightDeflectionCalculation
        approximation metric source situation deflection)
    (radialContraction :
      framework.radialRodCoordinateContraction metric situation)
    (tangentialUnchanged :
      framework.tangentialRodCoordinateLengthUnchanged metric situation) :
    (framework.staticMetricOpticalFrequencyRayHandoff
      approximation metric source situation redshift deflection)
        |>.SourceSensitiveGravitationalFrequencyAndRayDeflectionAt
          (framework.toGravitationalFrequencyShiftContext
            approximation metric source situation redshift)
            (framework.toGravitationalRayDeflectionContext
              approximation metric source situation deflection)
              .staticMetricLocalClockComparison
                (framework.einstein1916FrequencyShiftDerivationObtains
                  approximation metric source situation redshift)
                .staticMetricNullRaySolarDeflection
                  (framework.einstein1916RayDeflectionDerivationObtains
                    approximation metric source situation deflection)
                  .staticMetricClockNullRaySpatialRodSolarOptics
                    (framework.einstein1916OpticalHandoffDerivationObtains
                      approximation metric source situation
                        redshift deflection) := by
  have clockSlower :=
    (frequencyCalculation comparison).2.2.2.2.2.2.1
  apply
    (framework.staticMetricOpticalFrequencyRayHandoff
      approximation metric source situation redshift deflection)
        |>.source_explanations_and_handoff_derivation_realize_source_sensitive_optical_composition
          (framework.toGravitationalFrequencyShiftContext
            approximation metric source situation redshift)
            (framework.toGravitationalRayDeflectionContext
              approximation metric source situation deflection)
  · exact
      framework.static_metric_clock_and_null_ray_realize_composed_solar_optics
        approximation metric source situation redshift deflection
          pointMass rayPasses solution comparison frequencyCalculation
            deflectionCalculation radialContraction tangentialUnchanged
  · exact
      framework.static_metric_frequency_shift_model_retains_paper_semantics
        approximation metric source situation redshift
  · exact
      framework.gravitational_ray_deflection_model_retains_paper_semantics
        approximation metric source situation deflection
  · exact
      framework
        |>.static_metric_source_inputs_realize_source_structural_gravitational_frequency_shift
          approximation metric source situation redshift
            comparison frequencyCalculation
  · exact
      framework
        |>.static_metric_null_ray_solar_deflection_realizes_source_structural_gravitational_ray_deflection_explanation
          approximation metric source situation deflection
            pointMass rayPasses solution deflectionCalculation
  · exact
      ⟨pointMass, rayPasses, solution, comparison, frequencyCalculation,
        deflectionCalculation, radialContraction, tangentialUnchanged,
          clockSlower, rfl⟩

theorem gravitational_ray_deflection_model_inputs_establish_theory_model_grounding
    (framework : RelativityFramework T)
    (approximation : T.Approximation)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (deflection : T.Phenomenon)
    (pointMass : framework.pointMassSource source situation)
    (rayPasses :
      framework.lightRayPassesPointMassSource
        framework.selectedLightRay source situation)
    (solution :
      framework.staticFirstOrderMetricSolution
        approximation metric source situation) :
    framework.toGravitationalRayDeflectionContext
        approximation metric source situation deflection
      |>.TheoryModelGroundingAt
        (framework.selectedGravitationalRayDeflectionInterpretation
          approximation metric source situation deflection)
        .generalRelativity .selectedStaticPointMassGrazingRay
          (framework.gravitationalRayDeflectionModel
            approximation metric source situation deflection) :=
  framework.toGravitationalRayDeflectionContext
      approximation metric source situation deflection
    |>.theory_model_inputs_establish_grounding
      (framework.selectedGravitationalRayDeflectionInterpretation
        approximation metric source situation deflection)
      ⟨framework.gravitational_ray_deflection_model_retains_paper_semantics
          approximation metric source situation deflection,
        solution, pointMass, rayPasses⟩
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      (fun _ modelClaim => ⟨rfl, modelClaim⟩)
      (fun _ modelClaim => ⟨rfl, modelClaim⟩)

theorem static_metric_route_establishes_theory_model_grounded_ray_deflection
    (framework : RelativityFramework T)
    (approximation : T.Approximation)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (deflection : T.Phenomenon)
    (pointMass : framework.pointMassSource source situation)
    (rayPasses :
      framework.lightRayPassesPointMassSource
        framework.selectedLightRay source situation)
    (solution :
      framework.staticFirstOrderMetricSolution
        approximation metric source situation)
    (calculation :
      framework.StaticLightDeflectionCalculation
        approximation metric source situation deflection) :
    framework.toGravitationalRayDeflectionContext
        approximation metric source situation deflection
      |>.TheoryModelGroundedGravitationalRayDeflectionAt
        (framework.selectedGravitationalRayDeflectionInterpretation
          approximation metric source situation deflection)
        .generalRelativity .selectedStaticPointMassGrazingRay
          (framework.gravitationalRayDeflectionModel
            approximation metric source situation deflection) := by
  let shared :=
    framework.toGravitationalRayDeflectionContext
      approximation metric source situation deflection
  have established :=
    framework.static_metric_route_realizes_shared_gravitational_ray_deflection
      approximation metric source situation deflection
        pointMass rayPasses solution calculation
  exact
    shared
      |>.established_deflection_and_grounding_establish_grounded_deflection
        (framework.selectedGravitationalRayDeflectionInterpretation
          approximation metric source situation deflection)
        established
        (framework.gravitational_ray_deflection_model_inputs_establish_theory_model_grounding
          approximation metric source situation deflection
            pointMass rayPasses solution)

theorem grounded_static_metric_ray_deflection_transfers_every_shared_claim
    (framework : RelativityFramework T)
    (approximation : T.Approximation)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (deflection : T.Phenomenon)
    (grounded :
      framework.toGravitationalRayDeflectionContext
          approximation metric source situation deflection
        |>.TheoryModelGroundedGravitationalRayDeflectionAt
          (framework.selectedGravitationalRayDeflectionInterpretation
            approximation metric source situation deflection)
          .generalRelativity .selectedStaticPointMassGrazingRay
          (framework.gravitationalRayDeflectionModel
            approximation metric source situation deflection)) :
    ∀ claim,
      (framework.toGravitationalRayDeflectionContext
          approximation metric source situation deflection
        |>.toTheoryModelContext
          (framework.selectedGravitationalRayDeflectionInterpretation
            approximation metric source situation deflection)
        |>.theoryEntails
          (gravitationalRayDeflectionTheoryAt
            EinsteinVacuumTheory.generalRelativity
            (framework.gravitationalRayDeflectionModel
              approximation metric source situation deflection))
          claim ()) ∧
        (framework.toGravitationalRayDeflectionContext
            approximation metric source situation deflection
          |>.toTheoryModelContext
            (framework.selectedGravitationalRayDeflectionInterpretation
              approximation metric source situation deflection)
          |>.trueIn
            (gravitationalRayDeflectionWorldAt
              Einstein1916DeflectionWorld.selectedStaticPointMassGrazingRay
              (framework.gravitationalRayDeflectionModel
                approximation metric source situation deflection))
            claim ()) :=
  framework.toGravitationalRayDeflectionContext
      approximation metric source situation deflection
    |>.grounded_deflection_transfers_all_selected_claims_to_theory_and_world
      grounded

theorem observable_causes_and_accelerated_frames_motivate_extended_relativity
    (framework : RelativityFramework T)
    (situation : T.Situation)
    (inertial accelerated : T.CoordinateSystem)
    (trial : T.Trial) (region : T.Region)
    (shapeDifference :
      framework.rotatingBodiesShowDifferentShapes situation)
    (observableCause : framework.observableCauseRequired situation)
    (noObservableAbsoluteSpace :
      ¬framework.absoluteGalileanSpaceObservable situation)
    (distantMatter :
      framework.distantMatterCanSupplyObservableCause situation)
    (inertialCoordinates :
      framework.inertialCoordinateSystem inertial)
    (acceleratedCoordinates :
      framework.acceleratedRelativeTo accelerated inertial)
    (universalFall : framework.universalFreeFallIn trial region)
    (machianAssessment :
      framework.MachianReferenceAssessment situation)
    (acceleratedAssessment :
      framework.AcceleratedFrameGravityAssessment
        inertial accelerated trial region)
    (extension :
      framework.RelativityExtensionCalculation
        situation inertial accelerated region) :
    framework.extendedRelativityPostulate situation ∧
      framework.gravityTheoryRequired situation := by
  have noPreferred :=
    machianAssessment shapeDifference observableCause
      noObservableAbsoluteSpace distantMatter
  have acceleratedResult :=
    acceleratedAssessment inertialCoordinates acceleratedCoordinates
      universalFall
  exact
    extension noPreferred acceleratedResult.1 acceleratedResult.2

/--
The Section 2 accelerated-coordinate argument viewed through the narrow
shared accelerated-frame gravity semantics. Its regime is `Unit` because the
paper-local experiment already carries the selected trial and region.
-/
def toAcceleratedFrameGravityContext
    (framework : RelativityFramework T)
    (inertial accelerated : T.CoordinateSystem)
    (trial : T.Trial) (region : T.Region) :
    AcceleratedFrameGravityContext
      T.CoordinateSystem (T.Trial × T.Region) Unit where
  selectedReferenceFrame := inertial
  selectedAcceleratedFrame := accelerated
  selectedExperiment := (trial, region)
  selectedRegime := ()
  acceleratedComparisonSetupAt := fun inertial accelerated _experiment _ =>
    framework.inertialCoordinateSystem inertial ∧
      framework.acceleratedRelativeTo accelerated inertial
  universalFreeFallAt := fun _inertial experiment _ =>
    framework.universalFreeFallIn experiment.1 experiment.2
  acceleratedDescriptionReproducesGravitationalMotionAt :=
    fun _inertial accelerated experiment _ =>
      framework.acceleratedDescriptionMatchesGravity
        accelerated experiment.2
  descriptionsEquivalentAt := fun inertial accelerated experiment _ =>
    framework.acceleratedAndGravitationalDescriptionsEquivalent
      inertial accelerated experiment.2

def selectedAcceleratedFrameGravityModel
    (framework : RelativityFramework T)
    (inertial accelerated : T.CoordinateSystem)
    (trial : T.Trial) (region : T.Region) :
    AcceleratedFrameGravityModel
      T.CoordinateSystem (T.Trial × T.Region) Unit :=
  framework.toAcceleratedFrameGravityContext
      inertial accelerated trial region
    |>.modelAt inertial accelerated (trial, region) ()

/--
Interpret the technical model's selected universal-free-fall premise as the
selected-trial weak-equivalence proposition, using the explicit body-content
bridge above.
-/
theorem accelerated_frame_universal_free_fall_realizes_weak_equivalence
    (framework : RelativityFramework T)
    (inertial accelerated : T.CoordinateSystem)
    (trial : T.Trial) (region : T.Region)
    (realization :
      framework.UniversalFreeFallBodyContentRealizationAt trial region) :
    framework.selectedAcceleratedFrameGravityModel
        inertial accelerated trial region
      |>.WeakEquivalenceRealization
        (framework.selectedWeakEquivalenceContextAt trial region) := by
  intro _setup universal
  exact
    framework
      |>.universal_free_fall_body_content_realizes_nonvacuous_weak_equivalence
        trial region realization universal

/--
The named Einstein 1916 model has exactly the paper-local accelerated-frame
relations selected above.
-/
theorem accelerated_frame_gravity_model_retains_paper_semantics
    (framework : RelativityFramework T)
    (inertial accelerated : T.CoordinateSystem)
    (trial : T.Trial) (region : T.Region) :
    framework.toAcceleratedFrameGravityContext
        inertial accelerated trial region
      |>.SelectedAcceleratedFrameGravitySemanticsAt
        (framework.selectedAcceleratedFrameGravityModel
          inertial accelerated trial region) :=
  rfl

/--
Raw source relation for journal pp. 772-773. In addition to the selected
coordinate comparison and assessment, it retains the body-level content of
composition-independent free fall instead of relying on the name of the
paper-local universal-free-fall predicate.
-/
def einstein1916AcceleratedFrameDerivationObtains
    (framework : RelativityFramework T)
    (inertial accelerated : T.CoordinateSystem)
    (trial : T.Trial) (region : T.Region) :
    Einstein1916AcceleratedFrameDerivation → Prop
  | .compositionIndependentFreeFallAndAcceleratedCoordinateAssessment =>
      framework.inertialCoordinateSystem inertial ∧
        framework.acceleratedRelativeTo accelerated inertial ∧
          framework.universalFreeFallIn trial region ∧
            framework.UniversalFreeFallBodyContentAt trial region ∧
              framework.AcceleratedFrameGravityAssessment
                inertial accelerated trial region

def selectedAcceleratedFrameGravityWorld
    (inertial accelerated : T.CoordinateSystem)
    (trial : T.Trial) (region : T.Region) :
    Einstein1916AcceleratedFrameWorld T where
  inertialFrame := inertial
  acceleratedFrame := accelerated
  trial := trial
  region := region

def toAcceleratedFrameGravityInterpretation
    (framework : RelativityFramework T)
    (inertial accelerated : T.CoordinateSystem)
    (trial : T.Trial) (region : T.Region) :
    AcceleratedFrameGravityInterpretation
      Einstein1916AcceleratedFrameTheory
      (Einstein1916AcceleratedFrameWorld T)
      T.CoordinateSystem (T.Trial × T.Region) Unit where
  theoryUsesAcceleratedFrameModel := fun theory model =>
    theory = .extendedRelativityMotivation ∧
      model =
        framework.selectedAcceleratedFrameGravityModel
          inertial accelerated trial region
  acceleratedFrameModelRepresentsWorld := fun model world =>
    world =
        selectedAcceleratedFrameGravityWorld
          inertial accelerated trial region ∧
      model =
          framework.selectedAcceleratedFrameGravityModel
            inertial accelerated trial region
  theoryClaim := fun theory model claim =>
    theory = .extendedRelativityMotivation ∧
      (framework.toAcceleratedFrameGravityContext
          inertial accelerated trial region
        |>.ClaimHoldsAt model claim)
  physicalClaim := fun world model claim =>
    world =
        selectedAcceleratedFrameGravityWorld
          inertial accelerated trial region ∧
      (framework.toAcceleratedFrameGravityContext
          inertial accelerated trial region
        |>.ClaimHoldsAt model claim)

theorem accelerated_frame_inputs_realize_shared_comparison_setup
    (framework : RelativityFramework T)
    (inertial accelerated : T.CoordinateSystem)
    (trial : T.Trial) (region : T.Region)
    (inertialCoordinates :
      framework.inertialCoordinateSystem inertial)
    (acceleratedCoordinates :
      framework.acceleratedRelativeTo accelerated inertial) :
    (framework.selectedAcceleratedFrameGravityModel
      inertial accelerated trial region).ComparisonSetup :=
  ⟨inertialCoordinates, acceleratedCoordinates⟩

/-- The assessment first reads the selected motion as gravitational motion. -/
theorem accelerated_frame_assessment_realizes_shared_motion_bridge
    (framework : RelativityFramework T)
    (inertial accelerated : T.CoordinateSystem)
    (trial : T.Trial) (region : T.Region)
    (assessment :
      framework.AcceleratedFrameGravityAssessment
        inertial accelerated trial region) :
    (framework.selectedAcceleratedFrameGravityModel
      inertial accelerated trial region)
        |>.GravitationalMotionReproductionBridge := by
  intro setup universal
  exact (assessment setup.1 setup.2 universal).1

/-- Equal descriptive standing is a distinct conclusion of the assessment. -/
theorem accelerated_frame_assessment_realizes_shared_equivalence_bridge
    (framework : RelativityFramework T)
    (inertial accelerated : T.CoordinateSystem)
    (trial : T.Trial) (region : T.Region)
    (assessment :
      framework.AcceleratedFrameGravityAssessment
        inertial accelerated trial region) :
    (framework.selectedAcceleratedFrameGravityModel
      inertial accelerated trial region)
        |>.DescriptionEquivalenceBridge := by
  intro setup universal _reproducedMotion
  exact (assessment setup.1 setup.2 universal).2

theorem einstein_1916_inputs_make_shared_accelerated_frame_gravity_route_applicable
    (framework : RelativityFramework T)
    (inertial accelerated : T.CoordinateSystem)
    (trial : T.Trial) (region : T.Region)
    (inertialCoordinates :
      framework.inertialCoordinateSystem inertial)
    (acceleratedCoordinates :
      framework.acceleratedRelativeTo accelerated inertial)
    (universalFall : framework.universalFreeFallIn trial region)
    (assessment :
      framework.AcceleratedFrameGravityAssessment
        inertial accelerated trial region) :
    framework.toAcceleratedFrameGravityContext
        inertial accelerated trial region
      |>.AcceleratedFrameGravityRouteApplicableAt
        (framework.selectedAcceleratedFrameGravityModel
          inertial accelerated trial region) :=
  framework.toAcceleratedFrameGravityContext
      inertial accelerated trial region
    |>.setup_free_fall_and_bridges_make_route_applicable
      (framework.accelerated_frame_gravity_model_retains_paper_semantics
        inertial accelerated trial region)
      (framework.accelerated_frame_inputs_realize_shared_comparison_setup
        inertial accelerated trial region
          inertialCoordinates acceleratedCoordinates)
      universalFall
      (framework.accelerated_frame_assessment_realizes_shared_motion_bridge
        inertial accelerated trial region assessment)
      (framework.accelerated_frame_assessment_realizes_shared_equivalence_bridge
        inertial accelerated trial region assessment)

theorem einstein_1916_source_inputs_make_shared_accelerated_frame_gravity_route_applicable
    (framework : RelativityFramework T)
    (inertial accelerated : T.CoordinateSystem)
    (trial : T.Trial) (region : T.Region)
    (source : framework.einstein1916AcceleratedFrameDerivationObtains
      inertial accelerated trial region
        .compositionIndependentFreeFallAndAcceleratedCoordinateAssessment) :
    framework.toAcceleratedFrameGravityContext
        inertial accelerated trial region
      |>.AcceleratedFrameGravityRouteApplicableAt
        (framework.selectedAcceleratedFrameGravityModel
          inertial accelerated trial region) :=
  framework.einstein_1916_inputs_make_shared_accelerated_frame_gravity_route_applicable
    inertial accelerated trial region source.1 source.2.1 source.2.2.1
      source.2.2.2.2

theorem einstein_1916_source_inputs_realize_structural_accelerated_frame_gravity_explanation
    (framework : RelativityFramework T)
    (inertial accelerated : T.CoordinateSystem)
    (trial : T.Trial) (region : T.Region)
    (source : framework.einstein1916AcceleratedFrameDerivationObtains
      inertial accelerated trial region
        .compositionIndependentFreeFallAndAcceleratedCoordinateAssessment) :
    framework.toAcceleratedFrameGravityContext
        inertial accelerated trial region
      |>.DirectStructuralAcceleratedFrameGravityExplanationAt
        (framework.selectedAcceleratedFrameGravityModel
          inertial accelerated trial region) :=
  framework.toAcceleratedFrameGravityContext
      inertial accelerated trial region
    |>.applicable_route_realizes_structural_accelerated_frame_gravity_explanation
      (framework
        |>.einstein_1916_source_inputs_make_shared_accelerated_frame_gravity_route_applicable
          inertial accelerated trial region source)

theorem einstein_1916_source_inputs_realize_source_structural_accelerated_frame_gravity_explanation
    (framework : RelativityFramework T)
    (inertial accelerated : T.CoordinateSystem)
    (trial : T.Trial) (region : T.Region)
    (source : framework.einstein1916AcceleratedFrameDerivationObtains
      inertial accelerated trial region
        .compositionIndependentFreeFallAndAcceleratedCoordinateAssessment) :
    framework.toAcceleratedFrameGravityContext
        inertial accelerated trial region
      |>.DirectSourceStructuralAcceleratedFrameGravityExplanationAt
        (framework.selectedAcceleratedFrameGravityModel
          inertial accelerated trial region)
        .compositionIndependentFreeFallAndAcceleratedCoordinateAssessment
        (framework.einstein1916AcceleratedFrameDerivationObtains
          inertial accelerated trial region) :=
  framework.toAcceleratedFrameGravityContext
      inertial accelerated trial region
    |>.source_derivation_and_applicable_route_realize_source_structural_accelerated_frame_gravity_explanation
      .compositionIndependentFreeFallAndAcceleratedCoordinateAssessment
      (framework.einstein1916AcceleratedFrameDerivationObtains
        inertial accelerated trial region)
      source
      (framework
        |>.einstein_1916_source_inputs_make_shared_accelerated_frame_gravity_route_applicable
          inertial accelerated trial region source)

theorem einstein_1916_route_realizes_shared_accelerated_frame_gravity
    (framework : RelativityFramework T)
    (inertial accelerated : T.CoordinateSystem)
    (trial : T.Trial) (region : T.Region)
    (inertialCoordinates :
      framework.inertialCoordinateSystem inertial)
    (acceleratedCoordinates :
      framework.acceleratedRelativeTo accelerated inertial)
    (universalFall : framework.universalFreeFallIn trial region)
    (assessment :
      framework.AcceleratedFrameGravityAssessment
        inertial accelerated trial region) :
    framework.toAcceleratedFrameGravityContext
        inertial accelerated trial region
      |>.EstablishedAcceleratedFrameGravityAt
        (framework.selectedAcceleratedFrameGravityModel
          inertial accelerated trial region) :=
  framework.toAcceleratedFrameGravityContext
      inertial accelerated trial region
    |>.applicable_route_establishes_accelerated_frame_gravity
      (framework
        |>.einstein_1916_inputs_make_shared_accelerated_frame_gravity_route_applicable
          inertial accelerated trial region
            inertialCoordinates acceleratedCoordinates
              universalFall assessment)

/--
The Section 2 argument on journal pp. 772-773 reaches the model-native
stopping point: the inertial/accelerated comparison and selected free-fall
trial are present, and the paper-local assessment supplies both direct
outputs.
-/
theorem einstein_1916_route_exhibits_nonvacuous_shared_accelerated_frame_gravity
    (framework : RelativityFramework T)
    (inertial accelerated : T.CoordinateSystem)
    (trial : T.Trial) (region : T.Region)
    (inertialCoordinates :
      framework.inertialCoordinateSystem inertial)
    (acceleratedCoordinates :
      framework.acceleratedRelativeTo accelerated inertial)
    (universalFall : framework.universalFreeFallIn trial region)
    (assessment :
      framework.AcceleratedFrameGravityAssessment
        inertial accelerated trial region) :
    (framework.selectedAcceleratedFrameGravityModel
      inertial accelerated trial region)
      |>.NonvacuousAcceleratedFrameGravityAt :=
  framework.toAcceleratedFrameGravityContext
      inertial accelerated trial region
    |>.established_accelerated_frame_gravity_exhibits_nonvacuous_accelerated_frame_gravity
      (framework
        |>.einstein_1916_route_realizes_shared_accelerated_frame_gravity
          inertial accelerated trial region
            inertialCoordinates acceleratedCoordinates
              universalFall assessment)

/--
With the body-content realization supplied, the completed technical route
exports nonvacuous weak equivalence for exactly its selected trial and region.
No local Lorentz, local position, self-gravity, or strong-equivalence clause
is inferred.
-/
theorem einstein_1916_accelerated_frame_route_exports_nonvacuous_weak_equivalence
    (framework : RelativityFramework T)
    (inertial accelerated : T.CoordinateSystem)
    (trial : T.Trial) (region : T.Region)
    (inertialCoordinates :
      framework.inertialCoordinateSystem inertial)
    (acceleratedCoordinates :
      framework.acceleratedRelativeTo accelerated inertial)
    (universalFall : framework.universalFreeFallIn trial region)
    (assessment :
      framework.AcceleratedFrameGravityAssessment
        inertial accelerated trial region)
    (realization :
      framework.UniversalFreeFallBodyContentRealizationAt trial region) :
    framework.selectedWeakEquivalenceContextAt trial region
      |>.NonvacuousWeakEquivalencePrinciple :=
  framework.toAcceleratedFrameGravityContext
      inertial accelerated trial region
    |>.established_accelerated_frame_gravity_and_weak_equivalence_realization_establish_nonvacuous_weak_equivalence
      (framework.selectedWeakEquivalenceContextAt trial region)
      (framework.einstein_1916_route_realizes_shared_accelerated_frame_gravity
        inertial accelerated trial region
          inertialCoordinates acceleratedCoordinates universalFall assessment)
      (framework.accelerated_frame_universal_free_fall_realizes_weak_equivalence
        inertial accelerated trial region realization)

/--
The exact selected frame/trial/region model identifies the theory role and
represented comparison. Grounding also requires the source-declared inertial
and accelerated coordinate setup and universal free fall, but imports neither
assessment bridge nor either output.

Primary-source anchors: journal pp. 772-773 for the accelerated-coordinate
setup, composition-independent free fall, and its physical interpretation.
-/
theorem einstein_1916_model_inputs_establish_theory_model_grounding
    (framework : RelativityFramework T)
    (inertial accelerated : T.CoordinateSystem)
    (trial : T.Trial) (region : T.Region)
    (inertialCoordinates :
      framework.inertialCoordinateSystem inertial)
    (acceleratedCoordinates :
      framework.acceleratedRelativeTo accelerated inertial)
    (universalFall : framework.universalFreeFallIn trial region) :
    framework.toAcceleratedFrameGravityContext
        inertial accelerated trial region
      |>.TheoryModelGroundingAt
        (framework.toAcceleratedFrameGravityInterpretation
          inertial accelerated trial region)
        .extendedRelativityMotivation
        (selectedAcceleratedFrameGravityWorld
          inertial accelerated trial region)
        (framework.selectedAcceleratedFrameGravityModel
          inertial accelerated trial region) := by
  let model :=
    framework.selectedAcceleratedFrameGravityModel
      inertial accelerated trial region
  have selected :=
    framework.accelerated_frame_gravity_model_retains_paper_semantics
      inertial accelerated trial region
  have theoryUse :
      framework.toAcceleratedFrameGravityInterpretation
          inertial accelerated trial region
        |>.theoryUsesAcceleratedFrameModel
          .extendedRelativityMotivation model :=
    ⟨rfl, rfl⟩
  have representation :
      framework.toAcceleratedFrameGravityInterpretation
          inertial accelerated trial region
        |>.acceleratedFrameModelRepresentsWorld
          model
            (selectedAcceleratedFrameGravityWorld
              inertial accelerated trial region) :=
    ⟨rfl, rfl⟩
  apply
    framework.toAcceleratedFrameGravityContext
        inertial accelerated trial region
      |>.theory_model_inputs_establish_grounding
        (framework.toAcceleratedFrameGravityInterpretation
          inertial accelerated trial region)
  · exact selected
  · exact
      framework.accelerated_frame_inputs_realize_shared_comparison_setup
        inertial accelerated trial region
          inertialCoordinates acceleratedCoordinates
  · exact universalFall
  · exact theoryUse
  · exact representation
  · intro _claim modelConclusion
    exact ⟨rfl, modelConclusion⟩
  · intro _claim modelConclusion
    exact ⟨rfl, modelConclusion⟩

theorem einstein_1916_route_establishes_theory_model_grounded_accelerated_frame_gravity
    (framework : RelativityFramework T)
    (inertial accelerated : T.CoordinateSystem)
    (trial : T.Trial) (region : T.Region)
    (inertialCoordinates :
      framework.inertialCoordinateSystem inertial)
    (acceleratedCoordinates :
      framework.acceleratedRelativeTo accelerated inertial)
    (universalFall : framework.universalFreeFallIn trial region)
    (assessment :
      framework.AcceleratedFrameGravityAssessment
        inertial accelerated trial region) :
    framework.toAcceleratedFrameGravityContext
        inertial accelerated trial region
      |>.TheoryModelGroundedAcceleratedFrameGravityAt
        (framework.toAcceleratedFrameGravityInterpretation
          inertial accelerated trial region)
        .extendedRelativityMotivation
        (selectedAcceleratedFrameGravityWorld
          inertial accelerated trial region)
        (framework.selectedAcceleratedFrameGravityModel
          inertial accelerated trial region) := by
  have established :=
    framework.einstein_1916_route_realizes_shared_accelerated_frame_gravity
      inertial accelerated trial region
        inertialCoordinates acceleratedCoordinates universalFall assessment
  exact
    framework.toAcceleratedFrameGravityContext
        inertial accelerated trial region
      |>.established_accelerated_frame_gravity_and_grounding_establish_grounded_result
        established
        (framework
          |>.einstein_1916_model_inputs_establish_theory_model_grounding
            inertial accelerated trial region
              inertialCoordinates acceleratedCoordinates universalFall)

theorem grounded_einstein_1916_accelerated_frame_gravity_transfers_every_shared_claim
    (framework : RelativityFramework T)
    (inertial accelerated : T.CoordinateSystem)
    (trial : T.Trial) (region : T.Region)
    (grounded :
      framework.toAcceleratedFrameGravityContext
          inertial accelerated trial region
        |>.TheoryModelGroundedAcceleratedFrameGravityAt
          (framework.toAcceleratedFrameGravityInterpretation
            inertial accelerated trial region)
          .extendedRelativityMotivation
          (selectedAcceleratedFrameGravityWorld
            inertial accelerated trial region)
          (framework.selectedAcceleratedFrameGravityModel
            inertial accelerated trial region)) :
    ∀ claim : AcceleratedFrameGravityClaim,
      ((framework.toAcceleratedFrameGravityContext
          inertial accelerated trial region).toTheoryModelContext
        (framework.toAcceleratedFrameGravityInterpretation
          inertial accelerated trial region)
        |>.theoryEntails
          (AcceleratedFrameGravityContext.acceleratedFrameGravityTheoryAt
            Einstein1916AcceleratedFrameTheory.extendedRelativityMotivation
            (framework.selectedAcceleratedFrameGravityModel
              inertial accelerated trial region))
          claim ()) ∧
        ((framework.toAcceleratedFrameGravityContext
          inertial accelerated trial region).toTheoryModelContext
          (framework.toAcceleratedFrameGravityInterpretation
            inertial accelerated trial region)
          |>.trueIn
            (AcceleratedFrameGravityContext.acceleratedFrameGravityWorldAt
              (selectedAcceleratedFrameGravityWorld
                inertial accelerated trial region)
              (framework.selectedAcceleratedFrameGravityModel
                inertial accelerated trial region))
            claim ()) :=
  framework.toAcceleratedFrameGravityContext
      inertial accelerated trial region
    |>.grounded_accelerated_frame_gravity_transfers_all_claims grounded

theorem composition_independent_free_fall_realizes_weak_equivalence
    (framework : RelativityFramework T)
    (weak :
      ∀ first second trial region,
        framework.testBody first →
          framework.testBody second →
            framework.trialAt trial region →
              framework.freeFallAcceleration first trial =
                framework.freeFallAcceleration second trial) :
    framework.selectedWeakEquivalenceContext.WeakEquivalencePrinciple :=
  weak

/--
One actual composition-independence comparison: two distinct test bodies take
part in the same selected trial and region.

Primary-source anchor: journal pp. 772-773, where acceleration is stated to be
independent of material composition and physical state, all bodies receive the
same gravitational acceleration, and the Eötvös experiment is cited.
-/
def CompositionIndependentFreeFallComparison
    (framework : RelativityFramework T)
    (first second : T.Body) (trial : T.Trial) (region : T.Region) : Prop :=
  first ≠ second ∧
    framework.testBody first ∧
      framework.testBody second ∧
        framework.trialAt trial region

theorem composition_independent_free_fall_realizes_nonvacuous_weak_equivalence
    (framework : RelativityFramework T)
    (first second : T.Body) (trial : T.Trial) (region : T.Region)
    (comparison :
      framework.CompositionIndependentFreeFallComparison
        first second trial region)
    (weak :
      ∀ first second trial region,
        framework.testBody first →
          framework.testBody second →
            framework.trialAt trial region →
              framework.freeFallAcceleration first trial =
                framework.freeFallAcceleration second trial) :
    framework.selectedWeakEquivalenceContext
      |>.NonvacuousWeakEquivalencePrinciple := by
  refine
    EquivalencePrinciples.weak_equivalence_and_inhabited_scope_form_nonvacuous_weak_equivalence
      framework.selectedWeakEquivalenceContext
        (framework.composition_independent_free_fall_realizes_weak_equivalence
          weak) ?_
  exact
    ⟨first, second, trial, region, comparison.1, comparison.2.1,
      comparison.2.2.1, comparison.2.2.2⟩

theorem coincidence_argument_yields_general_covariance
    (framework : RelativityFramework T)
    (law : T.Law) (situation : T.Situation)
    (coordinates : T.CoordinateSystem)
    (scope : framework.AdmissibleCoordinateReexpressionScope)
    (labels : framework.coordinatesServeAsEventLabels coordinates)
    (coincidences :
      framework.experienceReducibleToCoincidences situation)
    (preserved :
      ∀ transformation,
        framework.admissibleTransformation transformation →
          framework.coincidencesPreservedBy transformation)
    (calculation :
      framework.GeneralCovarianceCalculation
        law situation coordinates) :
    framework.selectedLawCovarianceContext.LawCovariant law :=
  calculation scope labels coincidences preserved

theorem coincidence_covariance_transfers_law_satisfaction
    (framework : RelativityFramework T)
    (law : T.Law) (situation : T.Situation)
    (coordinates : T.CoordinateSystem)
    (transformation : T.Transformation)
    (first second : T.CoordinateSystem)
    (scope : framework.AdmissibleCoordinateReexpressionScope)
    (labels : framework.coordinatesServeAsEventLabels coordinates)
    (coincidences :
      framework.experienceReducibleToCoincidences situation)
    (preserved :
      ∀ candidate,
        framework.admissibleTransformation candidate →
          framework.coincidencesPreservedBy candidate)
    (calculation :
      framework.GeneralCovarianceCalculation
        law situation coordinates)
    (admissible :
      framework.admissibleTransformation transformation)
    (reexpression :
      framework.reexpresses transformation first second)
    (satisfied : framework.lawSatisfied law first) :
    framework.lawSatisfied law second :=
  Covariance.covariant_reexpression_preserves_law_satisfaction
    framework.selectedLawCovarianceContext law transformation first second
      (framework.coincidence_argument_yields_general_covariance
        law situation coordinates scope labels coincidences preserved
          calculation)
      admissible reexpression satisfied

theorem detected_curvature_excludes_global_flatness
    (framework : RelativityFramework T)
    (situation : T.Situation) (region : T.Region)
    (inSituation : framework.regionIn region situation)
    (curvature : framework.curvatureDetected region situation) :
    ¬framework.selectedLocalGeometryContext.GloballyFlat situation := by
  intro flat
  exact
    (SpacetimeAndBackground.global_flatness_excludes_detected_curvature
      framework.selectedLocalGeometryContext situation flat)
        ⟨region, inSituation, curvature⟩

theorem local_special_relativity_identifies_metric_as_gravity_and_geometry
    (framework : RelativityFramework T)
    (metric : T.Metric) (situation : T.Situation)
    (region : T.Region)
    (localSR : framework.localSpecialRelativityValid region)
    (lineElement : framework.invariantLineElementIn region)
    (calculation :
      framework.MetricIdentificationCalculation
        metric situation region) :
    framework.metricRepresentsLineElement metric region ∧
      framework.metricDeterminesRodClockMeasurements metric region ∧
      framework.metricDescribesGravitationalField metric situation ∧
      framework.metricDeterminesSpacetimeGeometry metric situation :=
  calculation localSR lineElement

theorem local_straight_motion_yields_metric_geodesic_equation
    (framework : RelativityFramework T)
    (metric : T.Metric) (body : T.Body)
    (worldline : T.Worldline) (situation : T.Situation)
    (localCoordinates : T.CoordinateSystem)
    (region : T.Region)
    (metricMeaning :
      framework.MetricMeaningResult metric situation region)
    (localSR : framework.localSpecialRelativityValid region)
    (free : framework.freeBodyWorldline body worldline situation)
    (straight :
      framework.straightUniformIn worldline localCoordinates)
    (calculation :
      framework.LocalGeodesicCalculation
        metric body worldline situation localCoordinates region) :
    framework.geodesicIn worldline metric situation ∧
      framework.worldlineSatisfiesMotionEquation worldline
        (framework.geodesicEquationOf metric
          (framework.connectionOfMetric metric)) situation ∧
      framework.connectionRepresentsGravitationalField
        (framework.connectionOfMetric metric) situation ∧
      framework.motionIndependentOfBodyComposition
        worldline situation :=
  let result := calculation metricMeaning localSR free straight
  ⟨result.1, result.2.1, result.2.2.1, result.2.2.2.1⟩

/--
The local coordinate calculation retains Einstein's displayed equations
(45)-(46), including his sign convention for Gamma, before any general
extension of geodesic motion is assumed.
-/
theorem local_straight_motion_retains_equations_forty_five_through_forty_six
    (framework : RelativityFramework T)
    (metric : T.Metric) (body : T.Body)
    (worldline : T.Worldline) (situation : T.Situation)
    (localCoordinates : T.CoordinateSystem)
    (region : T.Region)
    (metricMeaning :
      framework.MetricMeaningResult metric situation region)
    (localSR : framework.localSpecialRelativityValid region)
    (free : framework.freeBodyWorldline body worldline situation)
    (straight :
      framework.straightUniformIn worldline localCoordinates)
    (calculation :
      framework.LocalGeodesicCalculation
        metric body worldline situation localCoordinates region) :
    framework.EquationFortyFiveThroughFortySixGeodesicFormulaBundleAt
      metric worldline :=
  (calculation metricMeaning localSR free straight).2.2.2.2

/-!
## Metric unification adapter

The adapter uses only the paper's local calculations. The same selected
metric determines line-element and rod-clock geometry in one domain and the
local geodesic law of a free body in another. Einstein's subsequent extension
to gravitational fields without a finite local inertial chart remains a
separate author-qualified premise.
-/

def toMetricUnificationContext
    (framework : RelativityFramework T)
    (metric : T.Metric) (body : T.Body)
    (worldline : T.Worldline) (situation : T.Situation)
    (localCoordinates : T.CoordinateSystem) (region : T.Region) :
    ExplanationModes.UnificationContext
      T.Metric EinsteinMetricDomain T.Situation T.Region where
  appliesTo := fun candidate domain candidateRegion =>
    candidate = metric ∧
      candidateRegion = region ∧
        match domain with
        | .rodClockGeometry =>
            framework.localSpecialRelativityValid candidateRegion ∧
              framework.invariantLineElementIn candidateRegion
        | .localFreeMotion =>
            framework.localSpecialRelativityValid candidateRegion ∧
              framework.freeBodyWorldline body worldline situation ∧
                framework.straightUniformIn worldline localCoordinates
  derives := fun candidate domain candidateSituation candidateRegion =>
    candidate = metric ∧
      candidateSituation = situation ∧
        candidateRegion = region ∧
          match domain with
          | .rodClockGeometry =>
              framework.metricRepresentsLineElement
                  candidate candidateRegion ∧
                framework.metricDeterminesRodClockMeasurements
                    candidate candidateRegion ∧
                  framework.metricDescribesGravitationalField
                      candidate candidateSituation ∧
                    framework.metricDeterminesSpacetimeGeometry
                      candidate candidateSituation
          | .localFreeMotion =>
              framework.geodesicIn
                  worldline candidate candidateSituation ∧
                framework.satisfiesMetricGeodesicEquation
                    worldline candidate candidateSituation ∧
                  framework.connectionRepresentsGravitationalField
                      (framework.connectionOfMetric candidate)
                        candidateSituation ∧
                    framework.motionIndependentOfBodyComposition
                      worldline candidateSituation

theorem metric_measurement_and_local_free_motion_realize_unification
    (framework : RelativityFramework T)
    (metric : T.Metric) (body : T.Body)
    (worldline : T.Worldline) (situation : T.Situation)
    (localCoordinates : T.CoordinateSystem) (region : T.Region)
    (localSR : framework.localSpecialRelativityValid region)
    (lineElement : framework.invariantLineElementIn region)
    (free : framework.freeBodyWorldline body worldline situation)
    (straight :
      framework.straightUniformIn worldline localCoordinates)
    (metricCalculation :
      framework.MetricIdentificationCalculation
        metric situation region)
    (motionCalculation :
      framework.LocalGeodesicCalculation
        metric body worldline situation localCoordinates region) :
    framework.toMetricUnificationContext
        metric body worldline situation localCoordinates region
      |>.UnifiesAcrossDomains metric situation region := by
  have metricMeaning :=
    framework.local_special_relativity_identifies_metric_as_gravity_and_geometry
      metric situation region localSR lineElement metricCalculation
  have motion :=
    framework.local_straight_motion_yields_metric_geodesic_equation
      metric body worldline situation localCoordinates region
        metricMeaning localSR free straight motionCalculation
  apply
    ExplanationModes.one_scheme_deriving_two_domains_realizes_unification
      (framework.toMetricUnificationContext
        metric body worldline situation localCoordinates region)
      metric situation region .rodClockGeometry .localFreeMotion
  · decide
  · exact ⟨rfl, rfl, localSR, lineElement⟩
  · exact ⟨rfl, rfl, localSR, free, straight⟩
  · exact ⟨rfl, rfl, rfl, metricMeaning⟩
  · exact ⟨rfl, rfl, rfl, motion⟩

theorem natural_geodesic_extension_yields_general_free_motion
    (framework : RelativityFramework T)
    (metric : T.Metric) (body : T.Body)
    (worldline : T.Worldline) (situation : T.Situation)
    (localMotion :
      framework.LocalMotionResult metric worldline situation)
    (free : framework.freeBodyWorldline body worldline situation)
    (extension :
      framework.GeneralGeodesicExtension
        metric body worldline situation) :
    framework.geodesicIn worldline metric situation ∧
      framework.satisfiesMetricGeodesicEquation
        worldline metric situation ∧
      framework.motionIndependentOfBodyComposition worldline situation :=
  extension localMotion free

theorem vacuum_selection_realizes_shared_vacuum_equation_bridge
    (framework : RelativityFramework T)
    (metric : T.Metric) (body : T.Body)
    (worldline : T.Worldline) (situation : T.Situation)
    (coordinates : T.CoordinateSystem)
    (geometry :
      framework.metricDeterminesSpacetimeGeometry metric situation)
    (covariance :
      framework.selectedLawCovarianceContext.LawCovariant
        framework.gravitationalLaw)
    (physical : framework.physicalMetric metric)
    (unimodular :
      framework.unimodularCoordinateCondition coordinates)
    (secondOrder :
      framework.secondOrderLinearHighestDerivatives
        framework.gravitationalLaw)
    (minimal :
      framework.minimalArbitrarinessAmongCandidates
        framework.gravitationalLaw)
    (tensorCalculation :
      framework.CurvatureTensorCalculation metric situation)
    (contractionCalculation :
      framework.CurvatureContractionCalculation metric situation)
    (selection :
      framework.VacuumEquationSelection
        metric situation coordinates) :
    (framework.selectedVacuumMetricDynamicsContext
      body metric worldline situation)
      |>.VacuumEquationBridgeAt
        (framework.selectedVacuumMetricDynamicsModel
          metric body worldline situation) := by
  intro vacuum _governed
  have curvature := (tensorCalculation geometry physical).1
  have contracted := contractionCalculation curvature
  exact
    (selection covariance vacuum contracted.1 contracted.2
      unimodular secondOrder minimal).1

theorem general_geodesic_extension_realizes_shared_motion_bridge
    (framework : RelativityFramework T)
    (metric : T.Metric) (body : T.Body)
    (worldline : T.Worldline) (situation : T.Situation)
    (localMotion :
      framework.LocalMotionResult metric worldline situation)
    (extension :
      framework.GeneralGeodesicExtension
        metric body worldline situation) :
    (framework.selectedVacuumMetricDynamicsContext
      body metric worldline situation)
      |>.FreeMotionBridgeAt
        (framework.selectedVacuumMetricDynamicsModel
          metric body worldline situation) := by
  intro free
  exact (extension localMotion free).2.1

theorem vacuum_and_geodesic_bridges_make_shared_metric_route_applicable
    (framework : RelativityFramework T)
    (metric : T.Metric) (body : T.Body)
    (worldline : T.Worldline) (situation : T.Situation)
    (coordinates : T.CoordinateSystem)
    (geometry :
      framework.metricDeterminesSpacetimeGeometry metric situation)
    (covariance :
      framework.selectedLawCovarianceContext.LawCovariant
        framework.gravitationalLaw)
    (localMotion :
      framework.LocalMotionResult metric worldline situation)
    (physical : framework.physicalMetric metric)
    (unimodular :
      framework.unimodularCoordinateCondition coordinates)
    (relevant : framework.metricDynamicallyRelevant metric)
    (notFixed :
      ¬framework.metricFixedIndependentlyOfSource metric)
    (vacuum : framework.matterAbsent situation)
    (free : framework.freeBodyWorldline body worldline situation)
    (governed :
      framework.metricGovernedByFieldEquation metric situation)
    (secondOrder :
      framework.secondOrderLinearHighestDerivatives
        framework.gravitationalLaw)
    (minimal :
      framework.minimalArbitrarinessAmongCandidates
        framework.gravitationalLaw)
    (tensorCalculation :
      framework.CurvatureTensorCalculation metric situation)
    (contractionCalculation :
      framework.CurvatureContractionCalculation metric situation)
    (selection :
      framework.VacuumEquationSelection
        metric situation coordinates)
    (extension :
      framework.GeneralGeodesicExtension
        metric body worldline situation) :
    (framework.selectedVacuumMetricDynamicsContext
      body metric worldline situation)
      |>.VacuumMetricDynamicsRouteApplicableAt
        (framework.selectedVacuumMetricDynamicsModel
          metric body worldline situation) := by
  apply
    VacuumMetricDynamicsContext.setup_and_bridges_make_vacuum_metric_route_applicable
      (framework.selectedVacuumMetricDynamicsContext
        body metric worldline situation)
  · exact
      framework.vacuum_metric_model_retains_paper_semantics
        metric body worldline situation
  · exact ⟨physical, relevant, notFixed, vacuum, free⟩
  · exact governed
  · exact
      framework.vacuum_selection_realizes_shared_vacuum_equation_bridge
        metric body worldline situation coordinates geometry covariance
          physical unimodular secondOrder minimal
          tensorCalculation contractionCalculation selection
  · exact
      framework.general_geodesic_extension_realizes_shared_motion_bridge
        metric body worldline situation localMotion extension

/-!
Einstein's source-sensitive relation preserves the route on journal
pp. 778-779 and 802-804: the metric describes the gravitational field and
spacetime geometry, the matter-free equation is selected from the curvature
construction under covariance and minimal-arbitrariness requirements, and the
local straight-motion argument is extended to general geodesic motion.
-/
def einstein1916VacuumMetricDynamicsDerivationObtains
    (framework : RelativityFramework T)
    (metric : T.Metric) (body : T.Body)
    (worldline : T.Worldline) (situation : T.Situation)
    (coordinates : T.CoordinateSystem) :
    Einstein1916VacuumMetricDynamicsDerivation → Prop
  | .metricGravitationalFieldVacuumSelectionAndGeneralGeodesicExtension =>
      framework.metricDescribesGravitationalField metric situation ∧
        framework.metricDeterminesSpacetimeGeometry metric situation ∧
          framework.selectedLawCovarianceContext.LawCovariant
              framework.gravitationalLaw ∧
            framework.LocalMotionResult metric worldline situation ∧
              framework.physicalMetric metric ∧
                framework.metricDynamicallyRelevant metric ∧
                  ¬framework.metricFixedIndependentlyOfSource metric ∧
                    framework.matterAbsent situation ∧
                      framework.unimodularCoordinateCondition coordinates ∧
                        framework.freeBodyWorldline body worldline situation ∧
                          framework.metricGovernedByFieldEquation
                              metric situation ∧
                            framework.secondOrderLinearHighestDerivatives
                                framework.gravitationalLaw ∧
                              framework.minimalArbitrarinessAmongCandidates
                                  framework.gravitationalLaw ∧
                                framework.CurvatureTensorCalculation
                                    metric situation ∧
                                  framework.CurvatureContractionCalculation
                                      metric situation ∧
                                    framework.VacuumEquationSelection
                                        metric situation coordinates ∧
                                      framework.GeneralGeodesicExtension
                                        metric body worldline situation

/--
Einstein's typed source derivation reconstructs the raw shared route rather
than storing an established vacuum-metric endpoint.
-/
theorem
    einstein1916_vacuum_metric_source_derivation_makes_shared_route_applicable
    (framework : RelativityFramework T)
    (metric : T.Metric) (body : T.Body)
    (worldline : T.Worldline) (situation : T.Situation)
    (coordinates : T.CoordinateSystem)
    (source :
      framework.einstein1916VacuumMetricDynamicsDerivationObtains
        metric body worldline situation coordinates
          .metricGravitationalFieldVacuumSelectionAndGeneralGeodesicExtension) :
    (framework.selectedVacuumMetricDynamicsContext
      body metric worldline situation)
      |>.VacuumMetricDynamicsRouteApplicableAt
        (framework.selectedVacuumMetricDynamicsModel
          metric body worldline situation) := by
  rcases source with
    ⟨_describes, geometry, covariance, localMotion, physical, relevant,
      notFixed, vacuum, unimodular, free, governed, secondOrder, minimal,
      tensorCalculation, contractionCalculation, selection, extension⟩
  exact
    framework.vacuum_and_geodesic_bridges_make_shared_metric_route_applicable
      metric body worldline situation coordinates geometry covariance
        localMotion physical unimodular relevant notFixed vacuum free governed
          secondOrder minimal tensorCalculation contractionCalculation
            selection extension

/--
The original metric-field, matter-free-equation, and qualified geodesic route
realizes the source-sensitive shared explanation without consuming an
established shared endpoint or the ordinary explanation.
-/
theorem
    metric_field_vacuum_selection_and_general_geodesic_extension_realize_source_structural_vacuum_metric_dynamics_explanation
    (framework : RelativityFramework T)
    (metric : T.Metric) (body : T.Body)
    (worldline : T.Worldline) (situation : T.Situation)
    (coordinates : T.CoordinateSystem)
    (source :
      framework.einstein1916VacuumMetricDynamicsDerivationObtains
        metric body worldline situation coordinates
          .metricGravitationalFieldVacuumSelectionAndGeneralGeodesicExtension) :
    (framework.selectedVacuumMetricDynamicsContext
      body metric worldline situation)
      |>.DirectSourceStructuralVacuumMetricDynamicsExplanationAt
        (framework.selectedVacuumMetricDynamicsModel
          metric body worldline situation)
        Einstein1916VacuumMetricDynamicsDerivation.metricGravitationalFieldVacuumSelectionAndGeneralGeodesicExtension
        (framework.einstein1916VacuumMetricDynamicsDerivationObtains
          metric body worldline situation coordinates) := by
  rcases source with
    ⟨describes, geometry, covariance, localMotion, physical, relevant,
      notFixed, vacuum, unimodular, free, governed, secondOrder, minimal,
      tensorCalculation, contractionCalculation, selection, extension⟩
  have sourceRealized :
      framework.einstein1916VacuumMetricDynamicsDerivationObtains
        metric body worldline situation coordinates
          .metricGravitationalFieldVacuumSelectionAndGeneralGeodesicExtension :=
    ⟨describes, geometry, covariance, localMotion, physical, relevant,
      notFixed, vacuum, unimodular, free, governed, secondOrder, minimal,
      tensorCalculation, contractionCalculation, selection, extension⟩
  have route :=
    framework.vacuum_and_geodesic_bridges_make_shared_metric_route_applicable
      metric body worldline situation coordinates geometry covariance
        localMotion physical unimodular relevant notFixed vacuum free governed
          secondOrder minimal tensorCalculation contractionCalculation
            selection extension
  exact
    framework.selectedVacuumMetricDynamicsContext
        body metric worldline situation
      |>.source_derivation_and_applicable_route_realize_source_structural_vacuum_metric_dynamics_explanation
        .metricGravitationalFieldVacuumSelectionAndGeneralGeodesicExtension
        (framework.einstein1916VacuumMetricDynamicsDerivationObtains
          metric body worldline situation coordinates)
        sourceRealized route

theorem vacuum_and_geodesic_routes_realize_shared_metric_dynamics
    (framework : RelativityFramework T)
    (metric : T.Metric) (body : T.Body)
    (worldline : T.Worldline) (situation : T.Situation)
    (coordinates : T.CoordinateSystem)
    (geometry :
      framework.metricDeterminesSpacetimeGeometry metric situation)
    (covariance :
      framework.selectedLawCovarianceContext.LawCovariant
        framework.gravitationalLaw)
    (localMotion :
      framework.LocalMotionResult metric worldline situation)
    (physical : framework.physicalMetric metric)
    (unimodular :
      framework.unimodularCoordinateCondition coordinates)
    (relevant : framework.metricDynamicallyRelevant metric)
    (notFixed :
      ¬framework.metricFixedIndependentlyOfSource metric)
    (vacuum : framework.matterAbsent situation)
    (free : framework.freeBodyWorldline body worldline situation)
    (governed :
      framework.metricGovernedByFieldEquation metric situation)
    (secondOrder :
      framework.secondOrderLinearHighestDerivatives
        framework.gravitationalLaw)
    (minimal :
      framework.minimalArbitrarinessAmongCandidates
        framework.gravitationalLaw)
    (tensorCalculation :
      framework.CurvatureTensorCalculation metric situation)
    (contractionCalculation :
      framework.CurvatureContractionCalculation metric situation)
    (selection :
      framework.VacuumEquationSelection
        metric situation coordinates)
    (extension :
      framework.GeneralGeodesicExtension
        metric body worldline situation) :
    (framework.selectedVacuumMetricDynamicsContext
      body metric worldline situation)
      |>.EstablishedVacuumMetricDynamicsAt
        (framework.selectedVacuumMetricDynamicsModel
          metric body worldline situation) := by
  exact
    VacuumMetricDynamicsContext.applicable_route_establishes_vacuum_metric_dynamics
      (framework.selectedVacuumMetricDynamicsContext
        body metric worldline situation)
      (framework.vacuum_and_geodesic_bridges_make_shared_metric_route_applicable
        metric body worldline situation coordinates geometry covariance
          localMotion physical unimodular relevant notFixed vacuum free governed
            secondOrder minimal tensorCalculation contractionCalculation
              selection extension)

/--
The combined Einstein route realizes the model-native shared GR result, not
merely the two conditional bridge contracts.

Primary-source anchors: journal pp. 778-779 for the metric's physical and
dynamical role, p. 802 for free-body motion, and pp. 803-804 for the
matter-free field equation.
-/
theorem vacuum_and_geodesic_routes_exhibit_nonvacuous_shared_metric_dynamics
    (framework : RelativityFramework T)
    (metric : T.Metric) (body : T.Body)
    (worldline : T.Worldline) (situation : T.Situation)
    (coordinates : T.CoordinateSystem)
    (geometry :
      framework.metricDeterminesSpacetimeGeometry metric situation)
    (covariance :
      framework.selectedLawCovarianceContext.LawCovariant
        framework.gravitationalLaw)
    (localMotion :
      framework.LocalMotionResult metric worldline situation)
    (physical : framework.physicalMetric metric)
    (unimodular :
      framework.unimodularCoordinateCondition coordinates)
    (relevant : framework.metricDynamicallyRelevant metric)
    (notFixed :
      ¬framework.metricFixedIndependentlyOfSource metric)
    (vacuum : framework.matterAbsent situation)
    (free : framework.freeBodyWorldline body worldline situation)
    (governed :
      framework.metricGovernedByFieldEquation metric situation)
    (secondOrder :
      framework.secondOrderLinearHighestDerivatives
        framework.gravitationalLaw)
    (minimal :
      framework.minimalArbitrarinessAmongCandidates
        framework.gravitationalLaw)
    (tensorCalculation :
      framework.CurvatureTensorCalculation metric situation)
    (contractionCalculation :
      framework.CurvatureContractionCalculation metric situation)
    (selection :
      framework.VacuumEquationSelection
        metric situation coordinates)
    (extension :
      framework.GeneralGeodesicExtension
        metric body worldline situation) :
    (framework.selectedVacuumMetricDynamicsModel
      metric body worldline situation)
      |>.NonvacuousVacuumMetricDynamicsAt := by
  exact
    VacuumMetricDynamicsContext.established_dynamics_exhibits_nonvacuous_vacuum_metric_dynamics
      (framework.selectedVacuumMetricDynamicsContext
        body metric worldline situation)
      (framework.vacuum_and_geodesic_routes_realize_shared_metric_dynamics
        metric body worldline situation coordinates geometry covariance
          localMotion physical unimodular relevant notFixed vacuum free governed
            secondOrder minimal tensorCalculation contractionCalculation
              selection extension)

/--
Einstein's source-local physical inputs realize the exact shared setup used by
theory/model grounding, without consuming either calculation bridge or the
established dynamics result.
-/
theorem metric_inputs_realize_shared_selected_vacuum_metric_setup
    (framework : RelativityFramework T)
    (metric : T.Metric) (body : T.Body)
    (worldline : T.Worldline) (situation : T.Situation)
    (physical : framework.physicalMetric metric)
    (relevant : framework.metricDynamicallyRelevant metric)
    (notFixed :
      ¬framework.metricFixedIndependentlyOfSource metric)
    (vacuum : framework.matterAbsent situation)
    (free : framework.freeBodyWorldline body worldline situation) :
    (framework.selectedVacuumMetricDynamicsContext
      body metric worldline situation)
      |>.SelectedVacuumMetricSetupAt
        (framework.selectedVacuumMetricDynamicsModel
          metric body worldline situation) :=
  ⟨framework.vacuum_metric_model_retains_paper_semantics
      metric body worldline situation,
    physical, relevant, notFixed, vacuum, free⟩

/--
Einstein's selected metric, situation, and free worldline supply the
theory/model and model/world bridges independently of the vacuum-equation and
free-motion calculations.

Primary-source anchors: journal pp. 778-779 and 803-804 for the metric as the
gravitational field and spacetime geometry, and p. 802 for free-body motion.
-/
theorem metric_model_inputs_establish_theory_model_grounding
    (framework : RelativityFramework T)
    (metric : T.Metric) (body : T.Body)
    (worldline : T.Worldline) (situation : T.Situation)
    (physical : framework.physicalMetric metric)
    (relevant : framework.metricDynamicallyRelevant metric)
    (notFixed :
      ¬framework.metricFixedIndependentlyOfSource metric)
    (vacuum : framework.matterAbsent situation)
    (governed :
      framework.metricGovernedByFieldEquation metric situation)
    (free : framework.freeBodyWorldline body worldline situation)
    (describes :
      framework.metricDescribesGravitationalField metric situation)
    (geometry :
      framework.metricDeterminesSpacetimeGeometry metric situation) :
    (framework.selectedVacuumMetricDynamicsContext
      body metric worldline situation)
      |>.TheoryModelGroundingAt
        (framework.selectedVacuumMetricDynamicsInterpretation
          body metric worldline situation)
        .generalRelativity situation
          (framework.selectedVacuumMetricDynamicsModel
            metric body worldline situation) := by
  let model :=
    framework.selectedVacuumMetricDynamicsModel
      metric body worldline situation
  have theoryUse :
      (framework.selectedVacuumMetricDynamicsInterpretation
        body metric worldline situation)
        |>.theoryUsesMetricModel
          .generalRelativity model :=
    ⟨rfl, physical, governed, free⟩
  have represents :
      (framework.selectedVacuumMetricDynamicsInterpretation
        body metric worldline situation)
        |>.metricModelRepresentsWorld
          model situation :=
    ⟨rfl, describes, geometry, free⟩
  apply
    (framework.selectedVacuumMetricDynamicsContext
      body metric worldline situation)
      |>.theory_model_inputs_establish_grounding
        (framework.selectedVacuumMetricDynamicsInterpretation
          body metric worldline situation)
  · exact
      (framework.metric_inputs_realize_shared_selected_vacuum_metric_setup
        metric body worldline situation physical relevant notFixed vacuum
          free).1
  · exact
      (framework.metric_inputs_realize_shared_selected_vacuum_metric_setup
        metric body worldline situation physical relevant notFixed vacuum
          free).2
  · exact theoryUse
  · exact represents
  · intro _claim modelConclusion
    exact ⟨rfl, modelConclusion⟩
  · intro _claim modelConclusion
    exact ⟨rfl, modelConclusion⟩

/--
The complete Einstein vacuum/geodesic route, together with the paper's
metric-as-gravity-and-geometry interpretation, is grounded in the selected
theory and physical situation.
-/
theorem vacuum_and_geodesic_routes_establish_theory_model_grounded_metric_dynamics
    (framework : RelativityFramework T)
    (metric : T.Metric) (body : T.Body)
    (worldline : T.Worldline) (situation : T.Situation)
    (coordinates : T.CoordinateSystem)
    (physical : framework.physicalMetric metric)
    (unimodular :
      framework.unimodularCoordinateCondition coordinates)
    (relevant : framework.metricDynamicallyRelevant metric)
    (notFixed :
      ¬framework.metricFixedIndependentlyOfSource metric)
    (vacuum : framework.matterAbsent situation)
    (free : framework.freeBodyWorldline body worldline situation)
    (governed :
      framework.metricGovernedByFieldEquation metric situation)
    (describes :
      framework.metricDescribesGravitationalField metric situation)
    (geometry :
      framework.metricDeterminesSpacetimeGeometry metric situation)
    (covariance :
      framework.selectedLawCovarianceContext.LawCovariant
        framework.gravitationalLaw)
    (localMotion :
      framework.LocalMotionResult metric worldline situation)
    (secondOrder :
      framework.secondOrderLinearHighestDerivatives
        framework.gravitationalLaw)
    (minimal :
      framework.minimalArbitrarinessAmongCandidates
        framework.gravitationalLaw)
    (tensorCalculation :
      framework.CurvatureTensorCalculation metric situation)
    (contractionCalculation :
      framework.CurvatureContractionCalculation metric situation)
    (selection :
      framework.VacuumEquationSelection
        metric situation coordinates)
    (extension :
      framework.GeneralGeodesicExtension
        metric body worldline situation) :
    (framework.selectedVacuumMetricDynamicsContext
      body metric worldline situation)
      |>.TheoryModelGroundedVacuumMetricDynamicsAt
        (framework.selectedVacuumMetricDynamicsInterpretation
          body metric worldline situation)
        .generalRelativity situation
          (framework.selectedVacuumMetricDynamicsModel
            metric body worldline situation) := by
  have established :=
    framework.vacuum_and_geodesic_routes_realize_shared_metric_dynamics
      metric body worldline situation coordinates geometry covariance
        localMotion physical unimodular relevant notFixed vacuum free governed
          secondOrder minimal tensorCalculation contractionCalculation
            selection extension
  exact
    (framework.selectedVacuumMetricDynamicsContext
      body metric worldline situation)
      |>.established_dynamics_and_grounding_establish_theory_model_grounded_dynamics
        (framework.selectedVacuumMetricDynamicsInterpretation
          body metric worldline situation)
        established
        (framework
          |>.metric_model_inputs_establish_theory_model_grounding
            metric body worldline situation physical relevant notFixed vacuum
              governed free describes geometry)

theorem grounded_metric_dynamics_transfers_every_shared_claim
    (framework : RelativityFramework T)
    (metric : T.Metric) (body : T.Body)
    (worldline : T.Worldline) (situation : T.Situation)
    (grounded :
      (framework.selectedVacuumMetricDynamicsContext
        body metric worldline situation)
        |>.TheoryModelGroundedVacuumMetricDynamicsAt
          (framework.selectedVacuumMetricDynamicsInterpretation
            body metric worldline situation)
          .generalRelativity situation
            (framework.selectedVacuumMetricDynamicsModel
              metric body worldline situation)) :
    ∀ claim : VacuumMetricDynamicsClaim,
      ((framework.selectedVacuumMetricDynamicsContext
          body metric worldline situation
          |>.toTheoryModelContext
            (framework.selectedVacuumMetricDynamicsInterpretation
              body metric worldline situation))
          |>.theoryEntails
            (vacuumMetricTheoryAt
              EinsteinVacuumTheory.generalRelativity
              (framework.selectedVacuumMetricDynamicsModel
                metric body worldline situation))
            claim ()) ∧
        ((framework.selectedVacuumMetricDynamicsContext
          body metric worldline situation
          |>.toTheoryModelContext
            (framework.selectedVacuumMetricDynamicsInterpretation
              body metric worldline situation))
          |>.trueIn
            (vacuumMetricWorldAt
              situation
                (framework.selectedVacuumMetricDynamicsModel
                  metric body worldline situation))
            claim ()) :=
  (framework.selectedVacuumMetricDynamicsContext
    body metric worldline situation)
    |>.grounded_dynamics_transfers_all_metric_claims_to_theory_and_world
      grounded

theorem physical_metric_yields_curvature_tensor
    (framework : RelativityFramework T)
    (metric : T.Metric) (situation : T.Situation)
    (geometry :
      framework.metricDeterminesSpacetimeGeometry metric situation)
    (physical : framework.physicalMetric metric)
    (tensorCalculation :
      framework.CurvatureTensorCalculation metric situation) :
    framework.metricCurvatureConstructed metric situation :=
  (tensorCalculation geometry physical).1

/-- The tensor calculation retains Einstein's complete equation (43), not
just a curvature-construction label or its later contracted formula. -/
theorem constructed_curvature_retains_equation_forty_three
    (framework : RelativityFramework T)
    (metric : T.Metric) (situation : T.Situation)
    (geometry :
      framework.metricDeterminesSpacetimeGeometry metric situation)
    (physical : framework.physicalMetric metric)
    (tensorCalculation :
      framework.CurvatureTensorCalculation metric situation) :
    framework.EquationFortyThreeRiemannChristoffelFormulaAt metric :=
  (tensorCalculation geometry physical).2

theorem constructed_curvature_yields_contracted_curvature
    (framework : RelativityFramework T)
    (metric : T.Metric) (situation : T.Situation)
    (curvature :
      framework.metricCurvatureConstructed metric situation)
    (contractionCalculation :
      framework.CurvatureContractionCalculation metric situation) :
    framework.metricContractedCurvatureConstructed metric situation :=
  (contractionCalculation curvature).1

/--
The contraction calculation retains Einstein's displayed equation (44)
instead of collapsing the contracted tensor to a name.
-/
theorem constructed_curvature_retains_equation_forty_four
    (framework : RelativityFramework T)
    (metric : T.Metric) (situation : T.Situation)
    (curvature :
      framework.metricCurvatureConstructed metric situation)
    (contractionCalculation :
      framework.CurvatureContractionCalculation metric situation) :
    framework.EquationFortyFourContractedCurvatureFormulaAt metric :=
  (contractionCalculation curvature).2

theorem constructed_curvature_retains_original_index_contraction
    (framework : RelativityFramework T)
    (metric : T.Metric) (situation : T.Situation)
    (curvature : framework.metricCurvatureConstructed metric situation)
    (contractionCalculation :
      framework.CurvatureContractionCalculation metric situation) :
    framework.EquationFortyFourIndexContractionAt metric :=
  (contractionCalculation curvature).2.1

/-- Einstein's source-specific metric-curvature context retains the selected
coordinate point, original Gamma sign, full Riemann formula, separate
contraction, and actual equation-(44) component identity. -/
def toMetricConnectionCurvatureContext
    (framework : RelativityFramework T)
    (metric : T.Metric)
    (situation : T.Situation)
    (coordinates : T.CoordinateSystem)
    (point : CoordinatePoint)
    (mu nu : Fin 4) :
    PhysicsLogic.Framework.MetricConnectionCurvatureContext
      T.Metric T.Connection T.ContractedCurvature
        (T.Situation × CoordinatePoint) where
  selectedMetric := metric
  selectedConnection := framework.connectionOfMetric metric
  selectedCurvature :=
    framework.contractedCurvatureOf
      (framework.curvatureTensorOf (framework.connectionOfMetric metric))
  selectedRegime := (situation, point)
  selectedBranch := .directChristoffelRiemannContraction
  selectedBackground := .singlePhysicalSpacetimeMetric
  selectedMetricNondegeneracyValue :=
    framework.squareRootNegativeDeterminantValueAt metric point
  validity.validAt := fun candidate regime =>
    framework.metricDeterminesSpacetimeGeometry candidate regime.1 ∧
      framework.physicalMetric candidate ∧
        framework.coordinatePointAdmissibleIn regime.2 coordinates
  metricConnectionRepresentsAt := fun candidate connection _ =>
    connection = framework.connectionOfMetric candidate ∧
      framework.EquationFortyFiveConnectionSignFormulaAt candidate
  contractedCurvatureRepresentsAt := fun curvature candidate regime =>
    curvature =
        framework.contractedCurvatureOf
          (framework.curvatureTensorOf
            (framework.connectionOfMetric candidate)) ∧
      framework.metricContractedCurvatureConstructed candidate regime.1
  sourceBranchSupportsRepresentationAt :=
    fun branch background candidate connection curvature regime =>
      branch = .directChristoffelRiemannContraction ∧
        background = .singlePhysicalSpacetimeMetric ∧
          connection = framework.connectionOfMetric candidate ∧
            curvature = framework.contractedCurvatureOf
                (framework.curvatureTensorOf connection) ∧
              framework.metricDeterminesSpacetimeGeometry candidate regime.1
  reportedContractedCurvatureValueAt := fun curvature regime =>
    framework.contractedCurvatureComponentValueAt curvature regime.2 mu nu
  calculatedContractedCurvatureValueAt := fun candidate _ regime =>
    framework.EquationFortyFourRComponentValueAt
        candidate regime.2 mu nu +
      framework.EquationFortyFourSComponentValueAt
        candidate regime.2 mu nu
  sourceMetricConnectionCalculatedAt := fun branch candidate connection regime =>
    branch = .directChristoffelRiemannContraction ∧
      connection = framework.connectionOfMetric candidate ∧
        framework.metricCurvatureConstructed candidate regime.1 ∧
          framework.EquationFortyThreeRiemannChristoffelFormulaAt candidate ∧
            framework.EquationFortyFiveConnectionSignFormulaAt candidate
  sourceContractedCurvatureCalculatedAt :=
    fun branch candidate connection curvature regime =>
      branch = .directChristoffelRiemannContraction ∧
        connection = framework.connectionOfMetric candidate ∧
          curvature = framework.contractedCurvatureOf
              (framework.curvatureTensorOf connection) ∧
            framework.metricContractedCurvatureConstructed
                candidate regime.1 ∧
              framework.EquationFortyFourContractedCurvatureFormulaAt
                candidate

theorem
    direct_metric_calculations_realize_nonvacuous_metric_connection_curvature
    (framework : RelativityFramework T)
    (metric : T.Metric)
    (situation : T.Situation)
    (coordinates : T.CoordinateSystem)
    (point : CoordinatePoint)
    (mu nu : Fin 4)
    (geometry : framework.metricDeterminesSpacetimeGeometry metric situation)
    (physical : framework.physicalMetric metric)
    (admissible : framework.coordinatePointAdmissibleIn point coordinates)
    (nondegenerate :
      framework.squareRootNegativeDeterminantValueAt metric point ≠ 0)
    (connection : framework.EquationFortyFiveConnectionSignFormulaAt metric)
    (tensorCalculation :
      framework.CurvatureTensorCalculation metric situation)
    (contractionCalculation :
      framework.CurvatureContractionCalculation metric situation) :
    (framework.toMetricConnectionCurvatureContext
      metric situation coordinates point mu nu)
      |>.NonvacuousMetricConnectionCurvatureAt := by
  have tensor := tensorCalculation geometry physical
  have contraction := contractionCalculation tensor.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨⟨geometry, physical, admissible⟩,
      nondegenerate, ⟨rfl, connection⟩,
      ⟨rfl, contraction.1⟩,
      ⟨rfl, rfl, rfl, rfl, geometry⟩⟩
  · exact contraction.2.2 point mu nu
  · exact ⟨rfl, rfl, tensor.1, tensor.2, connection⟩
  · exact ⟨rfl, rfl, rfl, contraction.1, contraction.2⟩

def einsteinMetricCurvatureDerivationObtains
    (framework : RelativityFramework T)
    (metric : T.Metric)
    (_connection : framework.EquationFortyFiveConnectionSignFormulaAt metric)
    (_tensor : framework.EquationFortyThreeRiemannChristoffelFormulaAt metric)
    (_contraction : framework.EquationFortyFourContractedCurvatureFormulaAt metric)
    (_ : Einstein1916MetricCurvatureDerivation) : Prop :=
  framework.EquationFortyFiveConnectionSignFormulaAt metric ∧
    framework.EquationFortyThreeRiemannChristoffelFormulaAt metric ∧
      framework.EquationFortyFourContractedCurvatureFormulaAt metric

theorem direct_metric_source_realizes_source_curvature_explanation
    (framework : RelativityFramework T)
    (metric : T.Metric)
    (situation : T.Situation)
    (coordinates : T.CoordinateSystem)
    (point : CoordinatePoint)
    (mu nu : Fin 4)
    (geometry : framework.metricDeterminesSpacetimeGeometry metric situation)
    (physical : framework.physicalMetric metric)
    (admissible : framework.coordinatePointAdmissibleIn point coordinates)
    (nondegenerate :
      framework.squareRootNegativeDeterminantValueAt metric point ≠ 0)
    (connection : framework.EquationFortyFiveConnectionSignFormulaAt metric)
    (tensorCalculation :
      framework.CurvatureTensorCalculation metric situation)
    (contractionCalculation :
      framework.CurvatureContractionCalculation metric situation) :
    (framework.toMetricConnectionCurvatureContext
      metric situation coordinates point mu nu)
      |>.SourceStructuralMetricConnectionCurvatureExplanationAt
        .directChristoffelRiemannAndSeparateContraction
          (framework.einsteinMetricCurvatureDerivationObtains metric
            connection
            (tensorCalculation geometry physical).2
            (contractionCalculation
              (tensorCalculation geometry physical).1).2) := by
  have tensor := tensorCalculation geometry physical
  have contraction := contractionCalculation tensor.1
  exact (framework.toMetricConnectionCurvatureContext
      metric situation coordinates point mu nu)
    |>.source_derivation_and_metric_curvature_realize_source_explanation
      .directChristoffelRiemannAndSeparateContraction
      (framework.einsteinMetricCurvatureDerivationObtains metric
        connection tensor.2 contraction.2)
      ⟨connection, tensor.2, contraction.2⟩
      (framework.direct_metric_calculations_realize_nonvacuous_metric_connection_curvature
        metric situation coordinates point mu nu geometry physical admissible
          nondegenerate connection tensorCalculation contractionCalculation)

theorem shared_einstein_metric_curvature_retains_original_equations_and_contraction
    (framework : RelativityFramework T)
    (metric : T.Metric)
    (situation : T.Situation)
    (coordinates : T.CoordinateSystem)
    (point : CoordinatePoint)
    (mu nu : Fin 4)
    (geometry : framework.metricDeterminesSpacetimeGeometry metric situation)
    (physical : framework.physicalMetric metric)
    (admissible : framework.coordinatePointAdmissibleIn point coordinates)
    (nondegenerate :
      framework.squareRootNegativeDeterminantValueAt metric point ≠ 0)
    (connection : framework.EquationFortyFiveConnectionSignFormulaAt metric)
    (tensorCalculation :
      framework.CurvatureTensorCalculation metric situation)
    (contractionCalculation :
      framework.CurvatureContractionCalculation metric situation) :
    framework.EquationFortyFiveConnectionSignFormulaAt metric ∧
      framework.EquationFortyThreeRiemannChristoffelFormulaAt metric ∧
        framework.EquationFortyFourContractedCurvatureFormulaAt metric ∧
          ((framework.toMetricConnectionCurvatureContext
              metric situation coordinates point mu nu)
            |>.NonvacuousMetricConnectionCurvatureAt) := by
  have tensor := tensorCalculation geometry physical
  have contraction := contractionCalculation tensor.1
  exact ⟨connection, tensor.2, contraction.2,
    framework.direct_metric_calculations_realize_nonvacuous_metric_connection_curvature
      metric situation coordinates point mu nu geometry physical admissible
        nondegenerate connection tensorCalculation contractionCalculation⟩

theorem physical_metric_yields_connection_curvature_chain
    (framework : RelativityFramework T)
    (metric : T.Metric) (situation : T.Situation)
    (geometry :
      framework.metricDeterminesSpacetimeGeometry metric situation)
    (physical : framework.physicalMetric metric)
    (tensorCalculation :
      framework.CurvatureTensorCalculation metric situation)
    (contractionCalculation :
      framework.CurvatureContractionCalculation metric situation) :
    framework.curvatureComputedFromConnection
        (framework.curvatureTensorOf
          (framework.connectionOfMetric metric))
        (framework.connectionOfMetric metric) situation ∧
      framework.contractedCurvatureComputedFrom
        (framework.contractedCurvatureOf
          (framework.curvatureTensorOf
            (framework.connectionOfMetric metric)))
        (framework.curvatureTensorOf
          (framework.connectionOfMetric metric)) situation :=
  by
    have curvature :=
      framework.physical_metric_yields_curvature_tensor
        metric situation geometry physical tensorCalculation
    exact
      ⟨curvature,
        framework.constructed_curvature_yields_contracted_curvature
          metric situation curvature contractionCalculation⟩

theorem vacuum_equation_allows_nonflat_gravitational_fields
    (framework : RelativityFramework T)
    (metric : T.Metric) (situation : T.Situation)
    (coordinates : T.CoordinateSystem)
    (geometry :
      framework.metricDeterminesSpacetimeGeometry metric situation)
    (covariance :
      framework.selectedLawCovarianceContext.LawCovariant
        framework.gravitationalLaw)
    (physical : framework.physicalMetric metric)
    (vacuum : framework.matterAbsent situation)
    (unimodular :
      framework.unimodularCoordinateCondition coordinates)
    (secondOrder :
      framework.secondOrderLinearHighestDerivatives
        framework.gravitationalLaw)
    (minimal :
      framework.minimalArbitrarinessAmongCandidates
        framework.gravitationalLaw)
    (tensorCalculation :
      framework.CurvatureTensorCalculation metric situation)
    (contractionCalculation :
      framework.CurvatureContractionCalculation metric situation)
    (selection :
      framework.VacuumEquationSelection
        metric situation coordinates) :
    framework.vacuumFieldEquationSatisfied metric situation ∧
      framework.nonflatVacuumFieldAllowed metric situation := by
  have curvature :=
    framework.physical_metric_yields_connection_curvature_chain
      metric situation geometry physical tensorCalculation
        contractionCalculation
  let result :=
    selection covariance vacuum curvature.2
      (contractionCalculation curvature.1).2 unimodular secondOrder minimal
  exact ⟨result.1, result.2.1⟩

/--
The vacuum-selection calculation retains Einstein's displayed equation (47)
and the unimodular coordinate condition used to state it.
-/
theorem vacuum_selection_retains_equation_forty_seven
    (framework : RelativityFramework T)
    (metric : T.Metric) (situation : T.Situation)
    (coordinates : T.CoordinateSystem)
    (geometry :
      framework.metricDeterminesSpacetimeGeometry metric situation)
    (covariance :
      framework.selectedLawCovarianceContext.LawCovariant
        framework.gravitationalLaw)
    (physical : framework.physicalMetric metric)
    (vacuum : framework.matterAbsent situation)
    (unimodular :
      framework.unimodularCoordinateCondition coordinates)
    (secondOrder :
      framework.secondOrderLinearHighestDerivatives
        framework.gravitationalLaw)
    (minimal :
      framework.minimalArbitrarinessAmongCandidates
        framework.gravitationalLaw)
    (tensorCalculation :
      framework.CurvatureTensorCalculation metric situation)
    (contractionCalculation :
      framework.CurvatureContractionCalculation metric situation)
    (selection :
      framework.VacuumEquationSelection
        metric situation coordinates) :
    framework.EquationFortySevenVacuumFormulaBundleAt
      metric coordinates := by
  have curvature :=
    framework.physical_metric_yields_connection_curvature_chain
      metric situation geometry physical tensorCalculation
        contractionCalculation
  exact
    (selection covariance vacuum curvature.2
      (contractionCalculation curvature.1).2 unimodular secondOrder minimal).2.2

theorem energy_gravitation_proposes_sourced_equation
    (framework : RelativityFramework T)
    (metric : T.Metric) (source : T.Source)
    (energy : T.EnergyTensor) (situation : T.Situation)
    (coordinates : T.CoordinateSystem)
    (vacuumEquation : framework.VacuumEquationResult metric situation)
    (covariance :
      framework.selectedLawCovarianceContext.LawCovariant
        framework.gravitationalLaw)
    (energyTensor :
      framework.matterEnergyTensorDefined source energy situation)
    (massEnergy : framework.inertialMassIsEnergy situation)
    (universalEnergyGravity : framework.allEnergyGravitates situation)
    (coordinateCondition :
      framework.unimodularCoordinateCondition coordinates)
    (calculation :
      framework.SourcedFieldEquationCalculation
        metric source energy situation coordinates)
    (notRelativityAlone :
      ¬framework.sourceInsertionFollowsFromRelativityPostulate
        situation) :
    framework.selectedEquationUsesTraceAdjustedMatterSource
        metric energy ∧
      framework.selectedSourcedFieldEquationSatisfied
          metric source energy situation ∧
        ¬framework.sourceInsertionFollowsFromRelativityPostulate
          situation := by
  have equation :=
    calculation vacuumEquation covariance energyTensor massEnergy
      universalEnergyGravity coordinateCondition
  exact
    ⟨equation.1, equation.2.2 equation.1 equation.2.1,
      notRelativityAlone⟩

/--
The sourced-equation calculation retains both displayed component forms on
pp. 807-808 instead of only a trace-adjusted-source predicate.
-/
theorem sourced_equation_calculation_retains_equations_fifty_two_through_fifty_three
    (framework : RelativityFramework T)
    (metric : T.Metric) (source : T.Source)
    (energy : T.EnergyTensor) (situation : T.Situation)
    (coordinates : T.CoordinateSystem)
    (vacuumEquation : framework.VacuumEquationResult metric situation)
    (covariance :
      framework.selectedLawCovarianceContext.LawCovariant
        framework.gravitationalLaw)
    (energyTensor :
      framework.matterEnergyTensorDefined source energy situation)
    (massEnergy : framework.inertialMassIsEnergy situation)
    (universalEnergyGravity : framework.allEnergyGravitates situation)
    (coordinateCondition :
      framework.unimodularCoordinateCondition coordinates)
    (calculation :
      framework.SourcedFieldEquationCalculation
        metric source energy situation coordinates) :
    framework.EquationFiftyTwoThroughFiftyThreeSourcedFormulaBundleAt
      metric energy coordinates :=
  (calculation vacuumEquation covariance energyTensor massEnergy
    universalEnergyGravity coordinateCondition).2.1

theorem sourced_field_equation_yields_conservation_and_matter_exchange
    (framework : RelativityFramework T)
    (metric : T.Metric) (source : T.Source)
    (energy : T.EnergyTensor) (situation : T.Situation)
    (coordinates : T.CoordinateSystem)
    (fieldEquation :
      framework.selectedSourcedFieldEquationSatisfied
        metric source energy situation)
    (coordinateCondition :
      framework.unimodularCoordinateCondition coordinates)
    (calculation :
      framework.ConservationAndMatterCalculation
        metric source energy situation coordinates) :
    framework.selectedTotalEnergyComplexCombinesMatterAndGravity
        energy coordinates situation ∧
      framework.selectedTotalEnergyComplexOrdinaryDivergenceFree
          metric energy coordinates situation ∧
        framework.matterEnergyMomentumCovariantlyDivergenceFree
          energy situation ∧
        framework.gravitationalFieldTransfersEnergyMomentum
          energy situation ∧
        framework.matterEquationsConstrainedByFieldEquations
          source situation ∧
        (framework.materialProcessCharacterizedByFourIndependentDifferentialEquations
            source situation →
          framework.fieldEquationsDetermineMaterialProcess
            source situation) := by
  have result := calculation fieldEquation coordinateCondition
  exact ⟨result.1,
    framework.differentiated_field_equation_and_metric_identity_establish_total_balance
      metric energy coordinates situation (result.2.1 result.1), result.2.2⟩

/--
Journal p. 810: Einstein adds a conditional strengthening after the
matter-balance discussion. The field equations determine the material process
completely only when that process is characterizable by four independent
differential equations.
-/
theorem four_equation_material_process_is_conditionally_determined_by_field_equations
    (framework : RelativityFramework T)
    (metric : T.Metric) (source : T.Source)
    (energy : T.EnergyTensor) (situation : T.Situation)
    (coordinates : T.CoordinateSystem)
    (fieldEquation :
      framework.selectedSourcedFieldEquationSatisfied
        metric source energy situation)
    (coordinateCondition :
      framework.unimodularCoordinateCondition coordinates)
    (calculation :
      framework.ConservationAndMatterCalculation
        metric source energy situation coordinates)
    (fourEquations :
      framework.materialProcessCharacterizedByFourIndependentDifferentialEquations
        source situation) :
    framework.fieldEquationsDetermineMaterialProcess
      source situation := by
  have result :=
    framework.sourced_field_equation_yields_conservation_and_matter_exchange
      metric source energy situation coordinates fieldEquation
        coordinateCondition calculation
  exact result.2.2.2.2.2 fourEquations

theorem sourced_equation_and_conservation_validate_selection
    (framework : RelativityFramework T)
    (metric : T.Metric) (source : T.Source)
    (energy : T.EnergyTensor) (situation : T.Situation)
    (coordinates : T.CoordinateSystem)
    (fieldEquation :
      framework.selectedSourcedFieldEquationSatisfied
        metric source energy situation)
    (coordinateCondition :
      framework.unimodularCoordinateCondition coordinates)
    (notRelativityAlone :
      ¬framework.sourceInsertionFollowsFromRelativityPostulate situation)
    (calculation :
      framework.ConservationAndMatterCalculation
        metric source energy situation coordinates) :
    framework.selectedSourcedFieldEquationSatisfied
        metric source energy situation ∧
      framework.selectedTotalEnergyComplexOrdinaryDivergenceFree
          metric energy coordinates situation ∧
        ¬framework.sourceInsertionFollowsFromRelativityPostulate
          situation := by
  have conservation :=
    framework.sourced_field_equation_yields_conservation_and_matter_exchange
      metric source energy situation coordinates fieldEquation
        coordinateCondition calculation
  exact ⟨fieldEquation, conservation.2.1, notRelativityAlone⟩

theorem ordinary_matter_conservation_requires_absent_gravitational_exchange
    (framework : RelativityFramework T)
    (energy : T.EnergyTensor) (situation : T.Situation)
    (absence : framework.gravitationalFieldAbsent situation)
    (reduction :
      framework.gravitationalFieldAbsent situation →
        framework.matterEnergyMomentumCovariantlyDivergenceFree
            energy situation →
          framework.ordinaryMatterEnergyMomentumConserved
            energy situation)
    (covariant :
      framework.matterEnergyMomentumCovariantlyDivergenceFree
        energy situation) :
    framework.ordinaryMatterEnergyMomentumConserved energy situation := by
  have selected :=
    ConservationContext.conservation_conclusion_from_established_route
      (framework.selectedMatterConservationContext energy situation)
      (framework.absent_exchange_balance_realizes_shared_conservation
        energy situation absence covariant reduction)
  exact selected.2.2

theorem weak_quasistatic_slow_motion_limit_recovers_newtonian_gravity
    (framework : RelativityFramework T)
    (approximation : T.Approximation)
    (metric : T.Metric) (source : T.Source)
    (energy : T.EnergyTensor) (worldline : T.Worldline)
    (situation : T.Situation)
    (generalMotion :
      framework.GeneralMotionResult metric worldline situation)
    (sourced :
      framework.selectedSourcedFieldEquationSatisfied
        metric source energy situation)
    (weak : framework.weakMetricDeviation approximation situation)
    (isolated : framework.isolatedFiniteSource source situation)
    (slow : framework.slowTestBodyMotion approximation worldline)
    (quasiStatic : framework.quasiStaticSource approximation source)
    (density :
      framework.matterDensityDominatesEnergyTensor
        approximation energy)
    (truncation :
      framework.neglectsSecondAndHigherOrders approximation)
    (calculation :
      framework.NewtonianLimitCalculation
        approximation metric source energy worldline situation) :
    framework.newtonianMotionEquationRecovered
        approximation worldline situation ∧
      framework.poissonEquationRecovered
        approximation metric source situation ∧
      framework.couplingMatchesNewtonConstant approximation ∧
      framework.newtonianGravityRecovered approximation situation :=
  calculation generalMotion sourced weak isolated slow quasiStatic density
    truncation

theorem static_point_mass_solution_yields_scoped_observable_predictions
    (framework : RelativityFramework T)
    (approximation : T.Approximation)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (redshift deflection perihelion : T.Phenomenon)
    (newtonian :
      framework.NewtonianLimitResult approximation situation)
    (pointMass : framework.pointMassSource source situation)
    (rayPasses :
      framework.lightRayPassesPointMassSource
        framework.selectedLightRay source situation)
    (solution :
      framework.staticFirstOrderMetricSolution
        approximation metric source situation)
    (calculation :
      framework.StaticFieldPredictionCalculation
        approximation metric source situation
          redshift deflection perihelion) :
    framework.radialRodCoordinateContraction metric situation ∧
      framework.tangentialRodCoordinateLengthUnchanged
        metric situation ∧
      framework.clockRunsSlowerNearSource metric situation ∧
      framework.stellarSpectralRedshiftPredicted
        redshift situation ∧
      framework.lightDeflectionPredictedAt
        deflection framework.selectedLightRay
          situation solarLimbDeflectionPaperValue ∧
      framework.perihelionAdvancePredictedAt
        perihelion situation mercuryPerihelionPaperValue ∧
      framework.mercuryObservedResidualAt
        mercuryPerihelionPaperValue :=
  calculation newtonian pointMass rayPasses solution

theorem selected_metric_realizes_dynamical_background_semantics
    (framework : RelativityFramework T)
    (metric : T.Metric) (situation : T.Situation)
    (physical : framework.physicalMetric metric)
    (relevant : framework.metricDynamicallyRelevant metric)
    (governed :
      framework.metricGovernedByFieldEquation metric situation)
    (notFixed :
      ¬framework.metricFixedIndependentlyOfSource metric) :
    framework.selectedSourceResponseContext.DynamicalStructureIn
      metric situation :=
  ⟨physical, relevant, governed, notFixed⟩

theorem sourced_metric_responds_through_background_bridge
    (framework : RelativityFramework T)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (physical : framework.physicalMetric metric)
    (relevant : framework.metricDynamicallyRelevant metric)
    (governed :
      framework.metricGovernedByFieldEquation metric situation)
    (notFixed :
      ¬framework.metricFixedIndependentlyOfSource metric)
    (sourcePresent : framework.sourcePresent source situation)
    (bridge :
      framework.selectedSourceResponseContext.SourceResponseBridge) :
    ∃ changedSituation,
      framework.sourceChangesMetric
        source metric situation changedSituation :=
  SpacetimeAndBackground.sourced_dynamical_structure_responds_through_field_bridge
    framework.selectedSourceResponseContext source metric situation
      (framework.selected_metric_realizes_dynamical_background_semantics
        metric situation physical relevant governed notFixed)
      sourcePresent bridge

namespace Countermodels

structure ReducedSourcedEquationCandidate where
  sourceCouplingValue : Int
  traceCoefficientValue : Int
  curvatureResponseValue : Int
deriving DecidableEq

def firstSourcedEquationCandidate : ReducedSourcedEquationCandidate where
  sourceCouplingValue := 1
  traceCoefficientValue := 0
  curvatureResponseValue := 1

def secondSourcedEquationCandidate : ReducedSourcedEquationCandidate where
  sourceCouplingValue := 1
  traceCoefficientValue := 1
  curvatureResponseValue := 1

def couplesUniversalEnergy
    (candidate : ReducedSourcedEquationCandidate) : Prop :=
  candidate.sourceCouplingValue ≠ 0

theorem universal_energy_coupling_does_not_uniquely_select_sourced_equation :
    couplesUniversalEnergy firstSourcedEquationCandidate ∧
      couplesUniversalEnergy secondSourcedEquationCandidate ∧
        firstSourcedEquationCandidate ≠ secondSourcedEquationCandidate := by
  norm_num [couplesUniversalEnergy, firstSourcedEquationCandidate,
    secondSourcedEquationCandidate]

def couplesSelectedEnergy
    (candidate : ReducedSourcedEquationCandidate) : Prop :=
  candidate.sourceCouplingValue ≠ 0

def usesSelectedTrace
    (candidate : ReducedSourcedEquationCandidate) : Prop :=
  candidate.traceCoefficientValue ≠ 0

theorem energy_coupling_does_not_supply_trace_adjustment :
    couplesSelectedEnergy firstSourcedEquationCandidate ∧
      ¬usesSelectedTrace firstSourcedEquationCandidate := by
  norm_num [couplesSelectedEnergy, usesSelectedTrace,
    firstSourcedEquationCandidate]

structure ReducedSourcedEquationFormulaModel where
  sourceMagnitudeValue : Nat
  namedSourcedEquationValue : Nat
  equationFiftyTwoThroughFiftyThreeValue : Nat

def hasNamedSourcedFieldEquation
    (model : ReducedSourcedEquationFormulaModel) : Prop :=
  0 < model.sourceMagnitudeValue

def retainsEquationsFiftyTwoThroughFiftyThree
    (model : ReducedSourcedEquationFormulaModel) : Prop :=
  model.namedSourcedEquationValue =
    model.equationFiftyTwoThroughFiftyThreeValue

def wrongSourcedEquationFormulaModel :
    ReducedSourcedEquationFormulaModel :=
  { sourceMagnitudeValue := 1
    namedSourcedEquationValue := 0
    equationFiftyTwoThroughFiftyThreeValue := 1 }

theorem named_sourced_equation_does_not_supply_equations_fifty_two_through_fifty_three :
    hasNamedSourcedFieldEquation wrongSourcedEquationFormulaModel ∧
      ¬retainsEquationsFiftyTwoThroughFiftyThree
        wrongSourcedEquationFormulaModel := by
  norm_num [hasNamedSourcedFieldEquation,
    retainsEquationsFiftyTwoThroughFiftyThree,
    wrongSourcedEquationFormulaModel]

/--
A named electromagnetic calculation does not supply the covariant component
equalities in equations (59), (62), (65), (66), and (66a). The finite model
keeps the label while already falsifying the equation-(59) potential curl.
-/
structure ReducedCovariantElectromagneticFormulaModel where
  fieldStrengthValue : Nat
  potentialCurlValue : Nat
  raisedFieldValue : Nat
  metricRaisedValue : Nat
  forceDensityValue : Nat
  fieldCurrentValue : Nat
  energyTensorValue : Nat
  fieldEnergyExpressionValue : Nat
  balanceForceValue : Nat
  divergenceBalanceValue : Nat

def hasNamedElectromagneticCalculation
    (model : ReducedCovariantElectromagneticFormulaModel) : Prop :=
  0 < model.potentialCurlValue

def retainsCovariantElectromagneticFormulaBundle
    (model : ReducedCovariantElectromagneticFormulaModel) : Prop :=
  model.fieldStrengthValue = model.potentialCurlValue ∧
    model.raisedFieldValue = model.metricRaisedValue ∧
      model.forceDensityValue = model.fieldCurrentValue ∧
        model.energyTensorValue = model.fieldEnergyExpressionValue ∧
          model.balanceForceValue = model.divergenceBalanceValue

def wrongCovariantElectromagneticFormulaModel :
    ReducedCovariantElectromagneticFormulaModel :=
  { fieldStrengthValue := 0
    potentialCurlValue := 1
    raisedFieldValue := 0
    metricRaisedValue := 0
    forceDensityValue := 0
    fieldCurrentValue := 0
    energyTensorValue := 0
    fieldEnergyExpressionValue := 0
    balanceForceValue := 0
    divergenceBalanceValue := 0 }

theorem named_electromagnetic_calculation_does_not_supply_covariant_formula_bundle :
    hasNamedElectromagneticCalculation
        wrongCovariantElectromagneticFormulaModel ∧
      ¬retainsCovariantElectromagneticFormulaBundle
        wrongCovariantElectromagneticFormulaModel := by
  norm_num [hasNamedElectromagneticCalculation,
    retainsCovariantElectromagneticFormulaBundle,
    wrongCovariantElectromagneticFormulaModel]

/--
Covariant component formulas do not by themselves supply the separate
three-dimensional h/e dictionary or its Lorentz-force rewriting.
-/
structure ReducedThreeDimensionalElectromagneticDictionaryModel where
  covariantFieldValue : Nat
  magneticDictionaryValue : Nat
  raisedFieldValue : Nat
  raisedElectricDictionaryValue : Nat
  forceDensityValue : Nat
  threeDimensionalForceValue : Nat

def hasCovariantElectromagneticFormula
    (model : ReducedThreeDimensionalElectromagneticDictionaryModel) : Prop :=
  0 < model.covariantFieldValue

def retainsThreeDimensionalElectromagneticDictionary
    (model : ReducedThreeDimensionalElectromagneticDictionaryModel) : Prop :=
  model.covariantFieldValue = model.magneticDictionaryValue ∧
    model.raisedFieldValue = model.raisedElectricDictionaryValue ∧
      model.forceDensityValue = model.threeDimensionalForceValue

def wrongThreeDimensionalElectromagneticDictionaryModel :
    ReducedThreeDimensionalElectromagneticDictionaryModel :=
  { covariantFieldValue := 1
    magneticDictionaryValue := 0
    raisedFieldValue := 0
    raisedElectricDictionaryValue := 0
    forceDensityValue := 0
    threeDimensionalForceValue := 0 }

theorem covariant_electromagnetic_formula_does_not_supply_three_dimensional_dictionary :
    hasCovariantElectromagneticFormula
        wrongThreeDimensionalElectromagneticDictionaryModel ∧
      ¬retainsThreeDimensionalElectromagneticDictionary
        wrongThreeDimensionalElectromagneticDictionaryModel := by
  norm_num [hasCovariantElectromagneticFormula,
    retainsThreeDimensionalElectromagneticDictionary,
    wrongThreeDimensionalElectromagneticDictionaryModel]

structure ReducedCoordinateConservationModel where
  firstChartJacobianMagnitudeValue : Nat
  secondChartJacobianMagnitudeValue : Nat
  firstCoordinateDivergenceValue : Int
  secondCoordinateDivergenceValue : Int

def hasFirstCoordinateConservation
    (model : ReducedCoordinateConservationModel) : Prop :=
  0 < model.firstChartJacobianMagnitudeValue ∧
    model.firstCoordinateDivergenceValue = 0

def hasSecondCoordinateConservation
    (model : ReducedCoordinateConservationModel) : Prop :=
  0 < model.secondChartJacobianMagnitudeValue ∧
    model.secondCoordinateDivergenceValue = 0

def coordinateScopedTotalComplex :
    ReducedCoordinateConservationModel where
  firstChartJacobianMagnitudeValue := 1
  secondChartJacobianMagnitudeValue := 1
  firstCoordinateDivergenceValue := 0
  secondCoordinateDivergenceValue := 1

theorem coordinate_scoped_total_conservation_is_not_coordinate_free :
    hasFirstCoordinateConservation coordinateScopedTotalComplex ∧
      ¬hasSecondCoordinateConservation coordinateScopedTotalComplex := by
  norm_num [hasFirstCoordinateConservation, hasSecondCoordinateConservation,
    coordinateScopedTotalComplex]

structure ReducedMetricMotionModel where
  metricDeterminantMagnitudeValue : Nat
  worldlineTangentMagnitudeValue : Nat
  metricConnectionComponentValue : Int
  reportedMotionConnectionValue : Int

def geodesicRelativeTo
    (model : ReducedMetricMotionModel) : Prop :=
  0 < model.metricDeterminantMagnitudeValue ∧
    0 < model.worldlineTangentMagnitudeValue

def satisfiesSelectedMetricEquation
    (model : ReducedMetricMotionModel) : Prop :=
  model.reportedMotionConnectionValue =
    model.metricConnectionComponentValue

def geodesicDataWithoutMetricEquation : ReducedMetricMotionModel where
  metricDeterminantMagnitudeValue := 1
  worldlineTangentMagnitudeValue := 1
  metricConnectionComponentValue := 1
  reportedMotionConnectionValue := 0

theorem geodesic_label_does_not_supply_metric_equation :
    geodesicRelativeTo geodesicDataWithoutMetricEquation ∧
      ¬satisfiesSelectedMetricEquation
        geodesicDataWithoutMetricEquation := by
  norm_num [geodesicRelativeTo, satisfiesSelectedMetricEquation,
    geodesicDataWithoutMetricEquation]

/--
A named geodesic relation does not supply Einstein's component formulas. This
finite real model violates both the equation-(45) sign and equation-(46)
acceleration equality.
-/
structure ReducedGeodesicFormulaModel where
  connectionComponent : Real
  christoffelBracket : Real
  coordinateAcceleration : Real
  summedVelocityProduct : Real

def hasNamedGeodesicRelation
    (model : ReducedGeodesicFormulaModel) : Prop :=
  model.summedVelocityProduct ≠ 0

def retainsEquationFortyFiveSign
    (model : ReducedGeodesicFormulaModel) : Prop :=
  model.connectionComponent = -model.christoffelBracket

def retainsEquationFortySixAcceleration
    (model : ReducedGeodesicFormulaModel) : Prop :=
  model.coordinateAcceleration =
    model.connectionComponent * model.summedVelocityProduct

def wrongGeodesicFormulaModel : ReducedGeodesicFormulaModel :=
  { connectionComponent := 1
    christoffelBracket := 1
    coordinateAcceleration := 0
    summedVelocityProduct := 1 }

theorem geodesic_label_does_not_supply_equations_forty_five_and_forty_six :
    hasNamedGeodesicRelation wrongGeodesicFormulaModel ∧
      ¬retainsEquationFortyFiveSign wrongGeodesicFormulaModel ∧
      ¬retainsEquationFortySixAcceleration wrongGeodesicFormulaModel := by
  constructor
  · norm_num [hasNamedGeodesicRelation, wrongGeodesicFormulaModel]
  · constructor
    · intro equality
      change (1 : Real) = -1 at equality
      exact (ne_of_gt ((neg_lt_self_iff).2 Real.zero_lt_one)) equality
    · intro equality
      change (0 : Real) = 1 * 1 at equality
      rw [one_mul] at equality
      exact zero_ne_one equality

/-- Keep the upper Christoffel index distinct from its two symmetric lower
indices; a nonzero off-diagonal component detects an index permutation. -/
structure ReducedIndexedChristoffelReadout where
  christoffelBracketValueAt : Fin 4 → Fin 4 → Fin 4 → Real
  gravitationalConnectionValueAt : Fin 4 → Fin 4 → Fin 4 → Real

def HasSymmetricLowerChristoffelIndices
    (readout : ReducedIndexedChristoffelReadout) : Prop :=
  ∀ mu nu tau : Fin 4,
    readout.christoffelBracketValueAt mu nu tau =
      readout.christoffelBracketValueAt nu mu tau

def RetainsEquationFortyFiveOriginalIndexOrder
    (readout : ReducedIndexedChristoffelReadout) : Prop :=
  ∀ tau mu nu : Fin 4,
    readout.gravitationalConnectionValueAt tau mu nu =
      -readout.christoffelBracketValueAt mu nu tau

def RetainsUnpermutedChristoffelIndexOrder
    (readout : ReducedIndexedChristoffelReadout) : Prop :=
  ∀ tau mu nu : Fin 4,
    readout.gravitationalConnectionValueAt tau mu nu =
      -readout.christoffelBracketValueAt tau mu nu

def originalIndexedChristoffelReadout :
    ReducedIndexedChristoffelReadout where
  christoffelBracketValueAt := fun mu nu tau =>
    if tau = 2 ∧
        ((mu = 0 ∧ nu = 1) ∨ (mu = 1 ∧ nu = 0)) then
      1
    else
      0
  gravitationalConnectionValueAt := fun tau mu nu =>
    -(if tau = 2 ∧
        ((mu = 0 ∧ nu = 1) ∨ (mu = 1 ∧ nu = 0)) then
        (1 : Real)
      else
        0)

/-- Lower-index symmetry does not permit moving Einstein's upper Christoffel
index into the first lower slot of the original equation (45). -/
theorem symmetric_christoffel_bracket_rejects_equation_forty_five_index_permutation :
    HasSymmetricLowerChristoffelIndices
        originalIndexedChristoffelReadout ∧
      RetainsEquationFortyFiveOriginalIndexOrder
          originalIndexedChristoffelReadout ∧
        ¬RetainsUnpermutedChristoffelIndexOrder
          originalIndexedChristoffelReadout := by
  constructor
  · intro mu nu tau
    by_cases upper : tau = 2
    · simp [originalIndexedChristoffelReadout, upper, and_comm, or_comm]
    · simp [originalIndexedChristoffelReadout, upper]
  constructor
  · intro tau mu nu
    rfl
  · intro unpermuted
    have mismatch := unpermuted 2 0 1
    have oneNeTwo : (1 : Fin 4) ≠ 2 := by decide
    have twoNeOne : (2 : Fin 4) ≠ 1 := by decide
    simp [originalIndexedChristoffelReadout, oneNeTwo, twoNeOne] at mismatch

/-- The four independent contributions in Einstein's equation (43) must
remain signed and ordered; a curvature name does not supply their equality. -/
structure ReducedRiemannChristoffelFormulaModel where
  tauDerivativeValue : Real
  sigmaDerivativeValue : Real
  firstQuadraticValue : Real
  secondQuadraticValue : Real
  reportedCurvatureValue : Real

def HasNamedRiemannChristoffelTensor
    (model : ReducedRiemannChristoffelFormulaModel) : Prop :=
  model.tauDerivativeValue ≠ 0

def RetainsEquationFortyThreeRiemannComponent
    (model : ReducedRiemannChristoffelFormulaModel) : Prop :=
  model.reportedCurvatureValue =
    -model.tauDerivativeValue + model.sigmaDerivativeValue -
      model.firstQuadraticValue + model.secondQuadraticValue

def wrongRiemannChristoffelFormulaModel :
    ReducedRiemannChristoffelFormulaModel where
  tauDerivativeValue := 3
  sigmaDerivativeValue := 1
  firstQuadraticValue := 2
  secondQuadraticValue := 5
  reportedCurvatureValue := 7

theorem curvature_label_does_not_supply_equation_forty_three :
    HasNamedRiemannChristoffelTensor
        wrongRiemannChristoffelFormulaModel ∧
      ¬RetainsEquationFortyThreeRiemannComponent
        wrongRiemannChristoffelFormulaModel := by
  constructor
  · norm_num [HasNamedRiemannChristoffelTensor,
      wrongRiemannChristoffelFormulaModel]
  · intro identity
    change (7 : Real) = -3 + 1 - 2 + 5 at identity
    norm_num at identity
    exact (by norm_num : (7 : Real) ≠ 1) identity

structure ReducedMetricCurvatureModel where
  metricDeterminantMagnitudeValue : Nat
  connectionComponentValue : Int
  reportedCurvatureValue : Int
  calculatedCurvatureValue : Int
  reportedContractionValue : Int
  calculatedContractionValue : Int

def physicalMetric (model : ReducedMetricCurvatureModel) : Prop :=
  0 < model.metricDeterminantMagnitudeValue

def curvatureConstructionValid
    (model : ReducedMetricCurvatureModel) : Prop :=
  model.reportedCurvatureValue = model.calculatedCurvatureValue

def physicalMetricWithoutCurvature : ReducedMetricCurvatureModel where
  metricDeterminantMagnitudeValue := 1
  connectionComponentValue := 1
  reportedCurvatureValue := 0
  calculatedCurvatureValue := 1
  reportedContractionValue := 0
  calculatedContractionValue := 1

theorem physical_metric_does_not_perform_curvature_calculation :
    physicalMetric physicalMetricWithoutCurvature ∧
      ¬curvatureConstructionValid physicalMetricWithoutCurvature := by
  norm_num [physicalMetric, curvatureConstructionValid,
    physicalMetricWithoutCurvature]

def curvatureAvailable
    (model : ReducedMetricCurvatureModel) : Prop :=
  model.reportedCurvatureValue = model.calculatedCurvatureValue

def contractionConstructionValid
    (model : ReducedMetricCurvatureModel) : Prop :=
  model.reportedContractionValue = model.calculatedContractionValue

def curvatureWithoutContraction : ReducedMetricCurvatureModel where
  metricDeterminantMagnitudeValue := 1
  connectionComponentValue := 1
  reportedCurvatureValue := 1
  calculatedCurvatureValue := 1
  reportedContractionValue := 0
  calculatedContractionValue := 1

theorem constructed_curvature_does_not_perform_contraction :
    curvatureAvailable curvatureWithoutContraction ∧
      ¬contractionConstructionValid curvatureWithoutContraction := by
  norm_num [curvatureAvailable, contractionConstructionValid,
    curvatureWithoutContraction]

/--
A named contraction does not supply the component identity in equation (44).
This finite model keeps a contraction label while setting B to zero and both
displayed pieces to one.
-/
structure ReducedEquationFortyFourModel where
  contractedValue : Nat
  rComponentValue : Nat
  sComponentValue : Nat

def hasNamedContractedCurvature
    (model : ReducedEquationFortyFourModel) : Prop :=
  0 < model.rComponentValue + model.sComponentValue

def retainsEquationFortyFourComponentIdentity
    (model : ReducedEquationFortyFourModel) : Prop :=
  model.contractedValue =
    model.rComponentValue + model.sComponentValue

def wrongEquationFortyFourModel : ReducedEquationFortyFourModel :=
  { contractedValue := 0
    rComponentValue := 1
    sComponentValue := 1 }

theorem contraction_label_does_not_supply_equation_forty_four :
    hasNamedContractedCurvature wrongEquationFortyFourModel ∧
      ¬retainsEquationFortyFourComponentIdentity
        wrongEquationFortyFourModel := by
  norm_num [hasNamedContractedCurvature,
    retainsEquationFortyFourComponentIdentity,
    wrongEquationFortyFourModel]

/--
A named vacuum equation does not supply the coordinate-scoped component
formula in equation (47). This finite model keeps the label while violating
both the displayed Gamma equation and the sqrt(-g) = 1 condition.
-/
structure ReducedEquationFortySevenModel where
  selectedComponentCount : Nat
  derivativeSum : Nat
  quadraticSum : Nat
  volumeFactor : Nat

def hasNamedVacuumEquation
    (model : ReducedEquationFortySevenModel) : Prop :=
  0 < model.selectedComponentCount

def retainsEquationFortySeven
    (model : ReducedEquationFortySevenModel) : Prop :=
  model.derivativeSum + model.quadraticSum = 0 ∧
    model.volumeFactor = 1

def wrongEquationFortySevenModel : ReducedEquationFortySevenModel :=
  { selectedComponentCount := 1
    derivativeSum := 1
    quadraticSum := 0
    volumeFactor := 0 }

theorem vacuum_label_does_not_supply_equation_forty_seven :
    hasNamedVacuumEquation wrongEquationFortySevenModel ∧
      ¬retainsEquationFortySeven wrongEquationFortySevenModel := by
  norm_num [hasNamedVacuumEquation, retainsEquationFortySeven,
    wrongEquationFortySevenModel]

theorem general_covariance_does_not_select_the_sourced_field_equation :
    SpacetimeAndBackground.Countermodels.covariantLaw.LawCovariant .selected ∧
      ¬∃ candidate model,
        SpacetimeAndBackground.Countermodels.fixedBackground.governedByFieldEquation
            candidate model := by
  exact
    SpacetimeAndBackground.Countermodels.law_covariance_does_not_supply_a_field_equation

structure ReducedCoordinateReexpressionModel where
  sourcePointCount : Nat
  imagePointCount : Nat
  collisionCount : Nat
  continuityDefectCount : Nat
  coincidenceMismatchCount : Nat

def testAdmissibleReexpression
    (model : ReducedCoordinateReexpressionModel) : Prop :=
  0 < model.sourcePointCount ∧
    model.coincidenceMismatchCount = 0

def testOneToOneReexpression
    (model : ReducedCoordinateReexpressionModel) : Prop :=
  model.sourcePointCount = model.imagePointCount ∧
    model.collisionCount = 0

def testContinuousReexpression
    (model : ReducedCoordinateReexpressionModel) : Prop :=
  model.continuityDefectCount = 0

def testCoincidencePreserved
    (model : ReducedCoordinateReexpressionModel) : Prop :=
  model.coincidenceMismatchCount = 0

def discontinuousCoordinateReexpression :
    ReducedCoordinateReexpressionModel where
  sourcePointCount := 1
  imagePointCount := 1
  collisionCount := 0
  continuityDefectCount := 1
  coincidenceMismatchCount := 0

/--
Preserving coincidences does not itself supply the one-to-one and continuity
scope that Einstein names for admissible coordinate substitutions.
-/
theorem coincidence_preservation_does_not_supply_one_to_one_continuous_scope :
    (∀ transformation,
        testAdmissibleReexpression transformation →
          testCoincidencePreserved transformation) ∧
      ¬CoordinateReexpressionScope
        testAdmissibleReexpression testOneToOneReexpression
          testContinuousReexpression := by
  constructor
  · intro _ admissible
    exact admissible.2
  · intro scope
    have discontinuous :=
      scope discontinuousCoordinateReexpression
        (by
          norm_num [testAdmissibleReexpression,
            discontinuousCoordinateReexpression])
    norm_num [testContinuousReexpression,
      discontinuousCoordinateReexpression] at discontinuous

theorem local_inertial_structure_does_not_imply_global_flatness :
    SpacetimeAndBackground.LocalGeometryContext.LocallyInertialEverywhere
        SpacetimeAndBackground.Countermodels.locallyInertialCurvedSpacetime
          .selected ∧
      SpacetimeAndBackground.LocalGeometryContext.HasGlobalCurvature
        SpacetimeAndBackground.Countermodels.locallyInertialCurvedSpacetime
          .selected :=
  SpacetimeAndBackground.Countermodels.locally_inertial_behavior_does_not_imply_global_flatness

structure ReducedFluidMaterialBalanceModel where
  densityValue : Nat
  pressureValue : Nat
  fourVelocityNormalizationResidualValue : Int
  covariantDivergenceResidualValue : Int

def fluidTensorSetupAvailable
    (model : ReducedFluidMaterialBalanceModel) : Prop :=
  0 < model.densityValue ∧
    model.fourVelocityNormalizationResidualValue = 0

def covariantMatterBalanceAvailable
    (model : ReducedFluidMaterialBalanceModel) : Prop :=
  model.covariantDivergenceResidualValue = 0

def fluidTensorWithoutMatterBalance :
    ReducedFluidMaterialBalanceModel where
  densityValue := 1
  pressureValue := 1
  fourVelocityNormalizationResidualValue := 0
  covariantDivergenceResidualValue := 1

theorem fluid_tensor_setup_does_not_supply_covariant_matter_balance :
    fluidTensorSetupAvailable fluidTensorWithoutMatterBalance ∧
      ¬covariantMatterBalanceAvailable
        fluidTensorWithoutMatterBalance := by
  norm_num [fluidTensorSetupAvailable, covariantMatterBalanceAvailable,
    fluidTensorWithoutMatterBalance]

structure ReducedMaterialDeterminationModel where
  independentMaterialEquationCount : Nat
  constraintResidualValue : Int
  undeterminedMaterialModeCount : Nat

def materialEquationsConstrained
    (model : ReducedMaterialDeterminationModel) : Prop :=
  model.constraintResidualValue = 0

def completelyDeterminedByFieldEquations
    (model : ReducedMaterialDeterminationModel) : Prop :=
  model.independentMaterialEquationCount = 4 ∧
    model.undeterminedMaterialModeCount = 0

def constrainedMaterialWithoutCompleteDetermination :
    ReducedMaterialDeterminationModel where
  independentMaterialEquationCount := 3
  constraintResidualValue := 0
  undeterminedMaterialModeCount := 1

/--
Einstein's unconditional statement that the field equations contain material
conditions does not by itself supply his later, four-equation conditional
claim of complete determination.
-/
theorem matter_constraints_do_not_supply_complete_material_determination :
    materialEquationsConstrained
        constrainedMaterialWithoutCompleteDetermination ∧
      ¬completelyDeterminedByFieldEquations
        constrainedMaterialWithoutCompleteDetermination := by
  norm_num [materialEquationsConstrained,
    completelyDeterminedByFieldEquations,
    constrainedMaterialWithoutCompleteDetermination]

structure ReducedElectromagneticForceScopeModel where
  chargeDensityValue : Int
  forceDensityBalanceResidualValue : Int

def forceDensityBalanceAvailable
    (model : ReducedElectromagneticForceScopeModel) : Prop :=
  model.forceDensityBalanceResidualValue = 0

def freeChargeReductionAvailable
    (model : ReducedElectromagneticForceScopeModel) : Prop :=
  model.chargeDensityValue = 0

def chargedForceBalanceWithoutFreeChargeReduction :
    ReducedElectromagneticForceScopeModel where
  chargeDensityValue := 1
  forceDensityBalanceResidualValue := 0

theorem electromagnetic_force_balance_does_not_supply_free_charge_reduction :
    forceDensityBalanceAvailable
        chargedForceBalanceWithoutFreeChargeReduction ∧
      ¬freeChargeReductionAvailable
        chargedForceBalanceWithoutFreeChargeReduction := by
  norm_num [forceDensityBalanceAvailable, freeChargeReductionAvailable,
    chargedForceBalanceWithoutFreeChargeReduction]

structure ReducedNewtonianPredictionModel where
  slowMotionResidualValue : Int
  relativisticDeflectionResidualValue : Int
  perihelionAdvanceResidualValue : Int

def hasNewtonianSlowMotionAgreement
    (model : ReducedNewtonianPredictionModel) : Prop :=
  model.slowMotionResidualValue = 0

def hasRelativisticLightDeflection
    (model : ReducedNewtonianPredictionModel) : Prop :=
  model.relativisticDeflectionResidualValue = 0

def hasRelativisticPerihelionAdvance
    (model : ReducedNewtonianPredictionModel) : Prop :=
  model.perihelionAdvanceResidualValue = 0

def newtonianAgreementWithoutRelativisticPredictions :
    ReducedNewtonianPredictionModel where
  slowMotionResidualValue := 0
  relativisticDeflectionResidualValue := 1
  perihelionAdvanceResidualValue := 1

theorem newtonian_limit_agreement_does_not_supply_relativistic_predictions :
    hasNewtonianSlowMotionAgreement
        newtonianAgreementWithoutRelativisticPredictions ∧
      ¬hasRelativisticLightDeflection
          newtonianAgreementWithoutRelativisticPredictions ∧
        ¬hasRelativisticPerihelionAdvance
          newtonianAgreementWithoutRelativisticPredictions := by
  norm_num [hasNewtonianSlowMotionAgreement,
    hasRelativisticLightDeflection, hasRelativisticPerihelionAdvance,
    newtonianAgreementWithoutRelativisticPredictions]

end Countermodels

end RelativityFramework

namespace PointwiseGeometry

open PhysicsLogic.Framework.FiniteMetricGeometry

theorem invertible_euclidean_metric_is_not_a_lorentzian_spacetime :
    euclideanFlatJet.Coherent ∧ euclideanFlatJet.FullCurvatureZero ∧
      ¬euclideanFlatJet.LorentzianAtPoint :=
  ⟨euclidean_metric_is_coherent_and_flat.1,
    euclidean_metric_is_coherent_and_flat.2, euclidean_metric_is_not_lorentzian⟩

/-- The gravitational Gamma in the original equation (45) has a minus sign. -/
def originalGamma (jet : MetricTwoJet) (rho mu nu : CoordinateIndex) : ℚ :=
  -jet.christoffel rho mu nu

def originalGammaDerivative (jet : MetricTwoJet)
    (d rho mu nu : CoordinateIndex) : ℚ :=
  -jet.christoffelDerivative d rho mu nu

def equationFortySevenLeftSide (jet : MetricTwoJet)
    (mu nu : CoordinateIndex) : ℚ :=
  coordinateSum (fun a => originalGammaDerivative jet a a mu nu) +
    coordinateSum (fun a => coordinateSum (fun b =>
      originalGamma jet a mu b * originalGamma jet b nu a))

theorem original_signed_gamma_gives_equation_forty_seven_R_part
    (jet : MetricTwoJet) (mu nu : CoordinateIndex) :
    equationFortySevenLeftSide jet mu nu = jet.sourceRPart mu nu := by
  unfold equationFortySevenLeftSide originalGammaDerivative originalGamma
    MetricTwoJet.sourceRPart coordinateSum
  ring

/-- This is an algebraic vacuum two-jet, not a claimed global solution. -/
theorem pointwise_vacuum_realizes_original_shared_geometry
    (mu nu : CoordinateIndex) :
    (vacuumTidalJet.toDirectContext mu nu).NonvacuousMetricConnectionCurvatureAt ∧
      vacuumTidalJet.ContractedVacuum ∧ ¬vacuumTidalJet.FullCurvatureZero := by
  have nondegenerate : vacuumTidalJet.metric.det ≠ 0 := by
    change minkowskiMetric.det ≠ 0
    rw [minkowski_metric_determinant]
    norm_num
  exact ⟨vacuumTidalJet.computed_direct_geometry_realizes_shared_contract mu nu
      vacuum_tidal_metric_jet_is_coherent
      (vacuumTidalJet.minkowski_normalization_has_lorentzian_signature rfl) nondegenerate
      vacuum_tidal_metric_retains_contraction_and_normal_connection.1,
    contracted_vacuum_does_not_erase_tidal_curvature.1,
    contracted_vacuum_does_not_erase_tidal_curvature.2.2.2.2⟩

theorem normal_coordinates_do_not_erase_tidal_curvature :
    vacuumTidalJet.Coherent ∧ vacuumTidalJet.ConnectionZero ∧
      ¬vacuumTidalJet.FullCurvatureZero :=
  ⟨vacuum_tidal_metric_jet_is_coherent,
    vacuum_tidal_metric_retains_contraction_and_normal_connection.2,
    contracted_vacuum_does_not_erase_tidal_curvature.2.2.2.2⟩

theorem flat_curvilinear_metric_need_not_have_zero_gamma :
    sphericalFlatJet.Coherent ∧ sphericalFlatJet.FullCurvatureZero ∧
      ¬sphericalFlatJet.ConnectionZero :=
  ⟨spherical_flat_metric_jet_is_coherent,
    spherical_flat_metric_has_zero_full_curvature,
    spherical_flat_metric_has_nonzero_connection.2⟩

theorem unit_determinant_at_a_point_does_not_remove_S_term :
    sphericalFlatJet.UnitVolumeAtPoint ∧
      sphericalFlatJet.SourceContractionFormula ∧
        sphericalFlatJet.sourceSPart 0 0 ≠ 0 ∧
          ¬sphericalFlatJet.UnimodularThroughSecondOrder := by
  refine ⟨unit_volume_at_one_point_does_not_fix_unimodular_coordinates.1,
    spherical_flat_metric_retains_R_and_S_contraction.1, ?_,
    unit_volume_at_one_point_does_not_fix_unimodular_coordinates.2⟩
  rw [spherical_flat_metric_retains_R_and_S_contraction.2.2]
  norm_num

theorem computed_original_contraction_is_not_the_modern_sign :
    nonvacuumCurvatureJet.Coherent ∧
      nonvacuumCurvatureJet.SourceContractionFormula ∧
        nonvacuumCurvatureJet.sourceRicci 3 3 ≠
          nonvacuumCurvatureJet.modernRicci 3 3 := by
  refine ⟨coherent_metric_curvature_construction_does_not_impose_vacuum.1,
    coherent_metric_curvature_construction_does_not_impose_vacuum.2.1, ?_⟩
  decide +kernel

theorem computed_geometry_does_not_select_the_vacuum_equation :
    nonvacuumCurvatureJet.Coherent ∧
      nonvacuumCurvatureJet.SourceContractionFormula ∧
        ¬nonvacuumCurvatureJet.ContractedVacuum :=
  ⟨coherent_metric_curvature_construction_does_not_impose_vacuum.1,
    coherent_metric_curvature_construction_does_not_impose_vacuum.2.1,
    coherent_metric_curvature_construction_does_not_impose_vacuum.2.2.2⟩

theorem computed_christoffel_upper_index_cannot_be_permuted :
    sphericalFlatJet.Coherent ∧
      originalGamma sphericalFlatJet 0 1 1 = 1 ∧
        originalGamma sphericalFlatJet 0 1 1 ≠
          originalGamma sphericalFlatJet 1 0 1 := by
  exact ⟨spherical_flat_metric_jet_is_coherent,
    by decide +kernel, by decide +kernel⟩

end PointwiseGeometry

end PhysicsLogic.Papers.Einstein1916
