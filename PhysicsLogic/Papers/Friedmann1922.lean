import PhysicsLogic.Philosophy.Determination
import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Framework.HomogeneousCosmicExpansion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Friedmann 1922

This module parses Alexander Friedmann's original paper
*Uber die Krummung des Raumes*, Zeitschrift fur Physik 10, 377-386 (1922).

The Einstein equations, component reductions, integrations, root analysis,
and numerical period estimate remain explicit proposition-valued inputs.
Lean checks their logical composition while retaining distinctions made by
the paper:

* spatial curvature is homogeneous but its radius may depend on time;
* orthogonality of time and space is a calculational simplification without a
  claimed physical or philosophical foundation;
* the mixed equations first split the stationary and nonstationary branches;
* the stationary branch distinguishes the matter-filled Einstein world from
  the matter-free de Sitter world;
* the nonstationary reduction retains the density and total-mass relations;
* the root analysis distinguishes negative, subcritical-positive, and
  supercritical parameter regimes, including forbidden radius intervals;
* the nonstationary branch then has sibling monotone and periodic assessments:
  the two monotone kinds have different creation origins and durations, while
  the periodic kind retains its amplitude and critical-period behavior;
* a periodic world has two distinct temporal readings: period-identification
  gives finite world-existence time, while unbounded time gives genuine
  recurring spatial curvature;
* the paper does not determine which world describes actuality or determine
  the cosmological constant, and presents possible future physical guidance
  only tentatively;
* the ten-billion-year period is an illustration, not a measurement.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Friedmann1922

open PhysicsLogic.Framework
open PhysicsLogic.Philosophy.Determination
open PhysicsLogic.Philosophy.EpistemicStatus

universe u

structure FriedmannTypes where
  Description : Type u
  Cosmos : Type u
  Geometry : Type u
  Matter : Type u
  Time : Type u
  Radius : Type u
  EquationSystem : Type u
  Parameter : Type u
  Mass : Type u
  Duration : Type u
  WorldKind : Type u
  Regime : Type u

inductive FriedmannTheory where
  | relativisticVariableCurvature
deriving DecidableEq, Repr

inductive FriedmannWorld where
  | selectedCosmos
deriving DecidableEq, Repr

/--
Friedmann's nonstationary curvature-radius derivation together with the
explicitly marked modern reconstruction that interprets increasing radius as
homogeneous expansion.
-/
inductive FriedmannHomogeneousExpansionDerivation where
  | nonstationaryRootAndMonotoneWorldWithReconstructedExpansion
deriving DecidableEq, Repr

/--
Paper-local physical data and proposition-valued relations. No field contains
a proof of a reduction, solution, classification, or interpretation.
-/
structure CurvatureWorldFramework (T : FriedmannTypes) where
  description : T.Description
  cosmos : T.Cosmos
  geometry : T.Geometry
  matter : T.Matter
  fieldEquationSystem : T.EquationSystem
  cosmologicalParameter : T.Parameter
  massIntegrationParameter : T.Parameter
  criticalCosmologicalParameter : T.Parameter
  zeroCosmologicalParameter : T.Parameter
  totalMass : T.Mass
  illustrativeMass : T.Mass
  earlierTime : T.Time
  laterTime : T.Time
  earlierRadius : T.Radius
  laterRadius : T.Radius
  zeroRadius : T.Radius
  lowerPositiveTurningRadius : T.Radius
  upperPositiveTurningRadius : T.Radius
  firstKindCreationDuration : T.Duration
  secondKindCreationDuration : T.Duration
  selectedWorldPeriod : T.Duration
  illustrativeWorldPeriod : T.Duration
  einsteinWorld : T.WorldKind
  deSitterWorld : T.WorldKind
  monotoneFirstKindWorld : T.WorldKind
  monotoneSecondKindWorld : T.WorldKind
  periodicWorld : T.WorldKind
  regime : T.Regime

  radiusValueAt : T.Radius → Real
  properTimeValueAt : T.Time → Real
  radiusHistoryValue : Real → Real
  densityHistoryValue : Real → Real
  evolutionTimeDomain : Set Real
  densityValueAt : T.Matter → T.Radius → Real
  parameterValueAt : T.Parameter → Real
  massValueAt : T.Mass → Real
  lightSpeedValue : Real
  gravitationalCouplingValue : Real

  descriptionValidAt : T.Description → T.Regime → Prop
  fieldEquationsWithCosmologicalTermAt :
    T.EquationSystem → T.Parameter → T.Geometry → T.Matter →
      T.Cosmos → T.Regime → Prop
  incoherentMatterAt : T.Matter → T.Cosmos → T.Regime → Prop
  matterAtRelativeRestAt : T.Matter → T.Cosmos → T.Regime → Prop
  spatialCurvatureUniformAt :
    T.Geometry → T.Cosmos → T.Regime → Prop
  radiusRepresentsCurvatureScaleAt :
    T.Radius → T.Geometry → T.Cosmos → T.Time → T.Regime → Prop
  radiusMayDependOnTimeAt :
    T.Geometry → T.Cosmos → T.Regime → Prop
  timeEarlierThan : T.Time → T.Time → Prop
  timeOrthogonalToSpaceAt :
    T.Geometry → T.Cosmos → T.Regime → Prop
  orthogonalityChosenForCalculationAt :
    T.Geometry → T.Cosmos → T.Regime → Prop
  orthogonalityPhysicallyOrPhilosophicallyJustifiedAt :
    T.Geometry → T.Cosmos → T.Regime → Prop

  mixedFieldEquationsSplitStationaryAndNonstationaryAt :
    T.EquationSystem → T.Cosmos → T.Regime → Prop
  stationaryBranchIdentifiedAt : T.Cosmos → T.Regime → Prop
  nonstationaryBranchIdentifiedAt : T.Cosmos → T.Regime → Prop
  stationaryWorldClassifiedAsAt :
    T.WorldKind → T.Cosmos → T.Regime → Prop
  stationaryClassificationExhaustedBySelectedCasesAt :
    T.Cosmos → T.Regime → Prop
  einsteinMatterRadiusRelationRecoveredAt :
    T.WorldKind → T.Matter → T.Cosmos → T.Regime → Prop
  deSitterMatterVanishingRecoveredAt :
    T.WorldKind → T.Matter → T.Cosmos → T.Regime → Prop

  lapseNormalizedOnNonstationaryBranchAt :
    T.Cosmos → T.Regime → Prop
  radiusDensityEquationsReducedAt :
    T.EquationSystem → T.Geometry → T.Matter →
      T.Cosmos → T.Regime → Prop
  radiusEvolutionIntegralObtainedAt :
    T.Geometry → T.Matter → T.Cosmos → T.Regime → Prop

  rootStructureClassifiedAt :
    T.EquationSystem → T.Cosmos → T.Regime → Prop
  criticalParameterCalculatedFromMassAt :
    T.Parameter → T.Parameter → T.Cosmos → T.Regime → Prop
  negativeParameterOnePositiveRootClassifiedAt :
    T.Parameter → T.Radius → T.Cosmos → T.Regime → Prop
  subcriticalPositiveParameterTwoRootsClassifiedAt :
    T.Parameter → T.Radius → T.Radius → T.Cosmos → T.Regime → Prop
  supercriticalParameterNoPositiveRootsClassifiedAt :
    T.Parameter → T.Cosmos → T.Regime → Prop
  lowerTurningRootIncreasesWithParameterAndMassAt :
    T.Radius → T.Parameter → T.Cosmos → T.Regime → Prop
  upperTurningRootDecreasesWithParameterAndMassAt :
    T.Radius → T.Parameter → T.Cosmos → T.Regime → Prop
  initialRadiusBetweenRootsForbiddenAt :
    T.Radius → T.Radius → T.Cosmos → T.Regime → Prop
  initialRadiusAboveNegativeRootForbiddenAt :
    T.Radius → T.Cosmos → T.Regime → Prop
  timeOrientationChosenForIncreasingRadiusAt :
    T.Cosmos → T.Regime → Prop
  selectedRadiusHistoryRealizesNonstationarySolutionAt :
    T.Geometry → T.Matter → T.Cosmos →
      T.Radius → T.Time → T.Radius → T.Time → T.Regime → Prop
  monotoneFirstKindWorldObtainedAt :
    T.WorldKind → T.Cosmos → T.Regime → Prop
  monotoneSecondKindWorldObtainedAt :
    T.WorldKind → T.Cosmos → T.Regime → Prop
  periodicWorldObtainedAt :
    T.WorldKind → T.Cosmos → T.Regime → Prop
  firstKindBeginsAtZeroRadiusAt :
    T.WorldKind → T.Radius → T.Cosmos → T.Regime → Prop
  firstKindCreationDurationCalculatedAt :
    T.WorldKind → T.Duration → T.Cosmos → T.Regime → Prop
  firstKindCreationDurationTrendCalculatedAt :
    T.WorldKind → T.Cosmos → T.Regime → Prop
  firstKindCreationDurationCanDivergeNearCriticalAt :
    T.WorldKind → T.Parameter → T.Cosmos → T.Regime → Prop
  secondKindBeginsAtUpperTurningRadiusAt :
    T.WorldKind → T.Radius → T.Cosmos → T.Regime → Prop
  secondKindCreationDurationCalculatedAt :
    T.WorldKind → T.Duration → T.Cosmos → T.Regime → Prop
  periodicBranchBelowLowerTurningRadiusAt :
    T.WorldKind → T.Radius → T.Cosmos → T.Regime → Prop
  periodicRadiusVariesBetweenAt :
    T.WorldKind → T.Radius → T.Radius → T.Cosmos → T.Regime → Prop
  worldPeriodCalculatedAt :
    T.WorldKind → T.Duration → T.Cosmos → T.Regime → Prop
  worldPeriodIncreasesWithCosmologicalParameterAt :
    T.WorldKind → T.Cosmos → T.Regime → Prop
  worldPeriodDivergesAtCriticalParameterAt :
    T.WorldKind → T.Parameter → T.Cosmos → T.Regime → Prop
  smallParameterWorldPeriodApproximationCalculatedAt :
    T.WorldKind → T.Duration → T.Parameter → T.Cosmos → T.Regime → Prop
  sameSpaceIntegerPeriodSeparatedEventsIdentifiedAt :
    T.WorldKind → T.Cosmos → T.Regime → Prop
  finiteWorldExistenceTimeAt :
    T.WorldKind → T.Cosmos → T.Regime → Prop
  timeCoordinateUnboundedAt :
    T.WorldKind → T.Cosmos → T.Regime → Prop
  eventsCoincideOnlyAtEqualWorldCoordinatesAt :
    T.WorldKind → T.Cosmos → T.Regime → Prop
  genuinelyPeriodicSpatialCurvatureAt :
    T.WorldKind → T.Cosmos → T.Regime → Prop
  homogeneousCosmicExpansionAt :
    T.Cosmos → T.Radius → T.Time → T.Radius → T.Time →
      T.Regime → Prop

  actualWorldKindAt : T.WorldKind → T.Cosmos → T.Regime → Prop
  cosmologicalParameterDeterminedAt :
    T.Parameter → T.Cosmos → T.Regime → Prop
  causalityAndCentrifugalQuestionsMayInformWorldChoiceAt :
    T.Cosmos → T.Regime → Prop
  electrodynamicConsiderationsMayDetermineParameterAt :
    T.Parameter → T.Cosmos → T.Regime → Prop
  illustrativeParameterChoiceAt :
    T.Parameter → T.Mass → T.Cosmos → T.Regime → Prop
  illustrativeWorldPeriodEstimateAt : T.Cosmos → T.Regime → Prop
  worldPeriodEmpiricallyEstablishedAt : T.Cosmos → T.Regime → Prop

  theoryUsesSelectedExpansionModelAt :
    FriedmannTheory →
      HomogeneousCosmicExpansionModel
        T.Cosmos T.Geometry T.Matter T.Time T.Radius T.Regime →
      Prop
  selectedExpansionModelRepresentsWorldAt :
    HomogeneousCosmicExpansionModel
        T.Cosmos T.Geometry T.Matter T.Time T.Radius T.Regime →
      FriedmannWorld → Prop
  theoryAcceptsSharedClaimAt :
    FriedmannTheory →
      HomogeneousCosmicExpansionModel
        T.Cosmos T.Geometry T.Matter T.Time T.Radius T.Regime →
      HomogeneousCosmicExpansionClaim → Prop
  worldRealizesSharedClaimAt :
    FriedmannWorld →
      HomogeneousCosmicExpansionModel
        T.Cosmos T.Geometry T.Matter T.Time T.Radius T.Regime →
      HomogeneousCosmicExpansionClaim → Prop

namespace CurvatureWorldFramework

variable {T : FriedmannTypes}

def radiusIncreasesBetweenAt
    (framework : CurvatureWorldFramework T) (_cosmos : T.Cosmos)
    (earlierRadius : T.Radius) (earlierTime : T.Time)
    (laterRadius : T.Radius) (laterTime : T.Time) (_regime : T.Regime) : Prop :=
  framework.properTimeValueAt earlierTime < framework.properTimeValueAt laterTime ∧
    framework.radiusValueAt earlierRadius < framework.radiusValueAt laterRadius

/-! ## Nonstationary equations for one actual radius history -/

/-- Friedmann's proper-time convention keeps `c` explicit. The source in
equation (5) is `kappa c^2 rho`; his incoherent matter has zero pressure. -/
def toHomogeneousFluidHistory
    (framework : CurvatureWorldFramework T) :
    PhysicsLogic.Framework.HomogeneousFluidHistory where
  radius := framework.radiusHistoryValue
  density := framework.densityHistoryValue
  pressure := fun _ => 0
  curvatureSpeed := framework.lightSpeedValue
  coupling := framework.gravitationalCouplingValue * framework.lightSpeedValue ^ 2
  cosmologicalTerm := framework.parameterValueAt framework.cosmologicalParameter

/-- The radius label is calibrated to this history by the selected-point
part of `EquationsFourThroughSixRadiusEvolutionFormulaAt`. It does not carry
an independently assignable velocity. -/
noncomputable def radiusFirstTimeDerivativeValueAt
    (framework : CurvatureWorldFramework T) (_radius : T.Radius)
    (time : T.Time) : Real :=
  deriv framework.radiusHistoryValue (framework.properTimeValueAt time)

noncomputable def radiusSecondTimeDerivativeValueAt
    (framework : CurvatureWorldFramework T) (_radius : T.Radius)
    (time : T.Time) : Real :=
  deriv (deriv framework.radiusHistoryValue) (framework.properTimeValueAt time)

/-- The right-hand side of Friedmann's journal p. 381 equation (6):

(A - R + lambda R^3 / (3 c^2)) / R.

It is isolated so a finite countermodel can distinguish the displayed first
integral from a merely named nonstationary reduction. -/
noncomputable def equationSixRadiusEvolutionRightHandSideValue
    (massParameter radius cosmologicalParameter lightSpeed : Real) : Real :=
  (massParameter - radius +
      cosmologicalParameter / (3 * lightSpeed ^ 2) * radius ^ 3) /
    radius

/-- Original journal p. 381 equation (4), at one represented radius-time
point:

R'^2/R^2 + 2 R R''/R^2 + c^2/R^2 - lambda = 0.

Both derivatives belong to the same radius history. Reduction from the
metric ansatz to this differential equation remains an explicit input. -/
def EquationFourRadiusEquationAt
    (framework : CurvatureWorldFramework T)
    (radius : T.Radius) (time : T.Time) : Prop :=
  framework.radiusFirstTimeDerivativeValueAt radius time ^ 2 /
        framework.radiusValueAt radius ^ 2 +
      2 * framework.radiusValueAt radius *
          framework.radiusSecondTimeDerivativeValueAt radius time /
        framework.radiusValueAt radius ^ 2 +
      framework.lightSpeedValue ^ 2 /
        framework.radiusValueAt radius ^ 2 -
      framework.parameterValueAt framework.cosmologicalParameter = 0

/-- Original journal p. 381 equation (5), at one represented radius-time
point:

3 R'^2/R^2 + 3 c^2/R^2 - lambda = kappa c^2 rho.
-/
def EquationFiveDensityEquationAt
    (framework : CurvatureWorldFramework T)
    (radius : T.Radius) (time : T.Time) : Prop :=
  3 * framework.radiusFirstTimeDerivativeValueAt radius time ^ 2 /
        framework.radiusValueAt radius ^ 2 +
      3 * framework.lightSpeedValue ^ 2 /
        framework.radiusValueAt radius ^ 2 -
      framework.parameterValueAt framework.cosmologicalParameter =
    framework.gravitationalCouplingValue *
      framework.lightSpeedValue ^ 2 *
        framework.densityValueAt framework.matter radius

/-- Original journal p. 381 equation (6), at one represented radius-time
point:

(1/c^2)(dR/dt)^2 = (A - R + lambda R^3/(3c^2))/R.
-/
def EquationSixRadiusEvolutionFormulaAt
    (framework : CurvatureWorldFramework T)
    (radius : T.Radius) (time : T.Time) : Prop :=
  (1 / framework.lightSpeedValue ^ 2) *
      framework.radiusFirstTimeDerivativeValueAt radius time ^ 2 =
    equationSixRadiusEvolutionRightHandSideValue
      (framework.parameterValueAt framework.massIntegrationParameter)
      (framework.radiusValueAt radius)
      (framework.parameterValueAt framework.cosmologicalParameter)
      framework.lightSpeedValue

/-- Journal p. 381 equations (4)-(6) hold along one regular history on an
open physical time domain. The first two use equivalent `R^2`-multiplied
forms; selected radius and density readouts are calibrated to that history.
This excludes silently assigning unrelated first and second derivatives.
Field-equation reduction and integration remain explicit calculations. -/
def EquationsFourThroughSixRadiusEvolutionFormulaAt
    (framework : CurvatureWorldFramework T) : Prop :=
  0 < framework.lightSpeedValue ∧
    0 < framework.gravitationalCouplingValue ∧
      IsOpen framework.evolutionTimeDomain ∧
        (∀ time ∈ framework.evolutionTimeDomain,
          framework.toHomogeneousFluidHistory.RegularAt time ∧
            framework.toHomogeneousFluidHistory.ConstraintAt time ∧
              framework.toHomogeneousFluidHistory.PressureEquationAt time ∧
                (1 / framework.lightSpeedValue ^ 2) *
                    framework.toHomogeneousFluidHistory.rate time ^ 2 =
                  equationSixRadiusEvolutionRightHandSideValue
                    (framework.parameterValueAt framework.massIntegrationParameter)
                    (framework.radiusHistoryValue time)
                    (framework.parameterValueAt framework.cosmologicalParameter)
                    framework.lightSpeedValue) ∧
          (∀ radius time,
            framework.radiusRepresentsCurvatureScaleAt
                radius framework.geometry framework.cosmos time framework.regime →
              framework.properTimeValueAt time ∈ framework.evolutionTimeDomain ∧
                framework.radiusValueAt radius =
                  framework.radiusHistoryValue (framework.properTimeValueAt time) ∧
                  framework.densityValueAt framework.matter radius =
                    framework.densityHistoryValue (framework.properTimeValueAt time)) ∧
            ∃ movingTime ∈ framework.evolutionTimeDomain,
              framework.toHomogeneousFluidHistory.rate movingTime ≠ 0

theorem actual_history_retains_original_equations_at_selected_point
    (framework : CurvatureWorldFramework T)
    (equations : framework.EquationsFourThroughSixRadiusEvolutionFormulaAt)
    (radius : T.Radius) (time : T.Time)
    (represented : framework.radiusRepresentsCurvatureScaleAt
      radius framework.geometry framework.cosmos time framework.regime) :
    0 < framework.radiusValueAt radius ∧
      framework.EquationFourRadiusEquationAt radius time ∧
        framework.EquationFiveDensityEquationAt radius time ∧
          framework.EquationSixRadiusEvolutionFormulaAt radius time := by
  rcases equations with ⟨_light, _coupling, _open, evolution, calibration, _moving⟩
  rcases calibration radius time represented with ⟨inDomain, radiusValue, densityValue⟩
  rcases evolution _ inDomain with ⟨regular, constraint, pressure, integral⟩
  have radiusPositive : 0 < framework.radiusValueAt radius := by
    rw [radiusValue]
    exact regular.1
  have nonzero := ne_of_gt radiusPositive
  dsimp [PhysicsLogic.Framework.HomogeneousFluidHistory.ConstraintAt,
    PhysicsLogic.Framework.HomogeneousFluidHistory.constraintResidual,
    PhysicsLogic.Framework.HomogeneousFluidHistory.PressureEquationAt,
    PhysicsLogic.Framework.HomogeneousFluidHistory.pressureResidual,
    PhysicsLogic.Framework.HomogeneousFluidHistory.rate,
    PhysicsLogic.Framework.HomogeneousFluidHistory.acceleration,
    toHomogeneousFluidHistory] at constraint pressure integral
  rw [← radiusValue] at constraint pressure integral
  rw [← densityValue] at constraint
  refine ⟨radiusPositive, ?_, ?_, ?_⟩
  · dsimp [EquationFourRadiusEquationAt, radiusFirstTimeDerivativeValueAt,
      radiusSecondTimeDerivativeValueAt]
    field_simp
    nlinarith [pressure]
  · dsimp [EquationFiveDensityEquationAt, radiusFirstTimeDerivativeValueAt]
    field_simp
    nlinarith [constraint]
  · exact integral

def actualWorldKindDeterminedAt
    (framework : CurvatureWorldFramework T)
    (cosmos : T.Cosmos) (regime : T.Regime) : Prop :=
  ∃ worldKind,
    framework.actualWorldKindAt worldKind cosmos regime ∧
      ∀ candidate,
        framework.actualWorldKindAt candidate cosmos regime →
          candidate = worldKind

/--
Original p. 382, Eq. (8): along every selected curvature-radius point in the
nonstationary geometry, the matter density is `3A / (kappa R^3)`.
-/
def densityMassRadiusLawCalculatedAt
    (framework : CurvatureWorldFramework T)
    (matter : T.Matter) (massParameter : T.Parameter)
    (geometry : T.Geometry) (cosmos : T.Cosmos) (regime : T.Regime) : Prop :=
  0 < framework.gravitationalCouplingValue ∧
    ∀ radius time,
      framework.radiusRepresentsCurvatureScaleAt
          radius geometry cosmos time regime →
        0 < framework.radiusValueAt radius ∧
          framework.densityValueAt matter radius =
            3 * framework.parameterValueAt massParameter /
              (framework.gravitationalCouplingValue *
                framework.radiusValueAt radius ^ 3)

/-- Original p. 382, Eq. (9): `A = kappa M / (6 pi^2)`. -/
def massParameterFromTotalMassCalculatedAt
    (framework : CurvatureWorldFramework T)
    (massParameter : T.Parameter) (totalMass : T.Mass)
    (_cosmos : T.Cosmos) (_regime : T.Regime) : Prop :=
  0 < framework.gravitationalCouplingValue ∧
    framework.parameterValueAt massParameter =
      framework.gravitationalCouplingValue *
          framework.massValueAt totalMass /
        (6 * Real.pi ^ 2)

/-- Positive total spatial mass, represented by the selected real mass. -/
def totalMassPositiveAt
    (framework : CurvatureWorldFramework T)
    (totalMass : T.Mass) (_cosmos : T.Cosmos) (_regime : T.Regime) : Prop :=
  0 < framework.massValueAt totalMass

/-- Positivity of Friedmann's integration parameter `A`. -/
def positiveMassIntegrationParameterAt
    (framework : CurvatureWorldFramework T)
    (massParameter : T.Parameter) (_cosmos : T.Cosmos) (_regime : T.Regime) :
    Prop :=
  0 < framework.parameterValueAt massParameter

theorem equation_eight_applies_to_represented_curvature_radius
    (framework : CurvatureWorldFramework T)
    (matter : T.Matter) (massParameter : T.Parameter)
    (geometry : T.Geometry) (cosmos : T.Cosmos) (regime : T.Regime)
    (radius : T.Radius) (time : T.Time)
    (densityLaw :
      framework.densityMassRadiusLawCalculatedAt
        matter massParameter geometry cosmos regime)
    (represented :
      framework.radiusRepresentsCurvatureScaleAt
        radius geometry cosmos time regime) :
    0 < framework.gravitationalCouplingValue ∧
      0 < framework.radiusValueAt radius ∧
        framework.densityValueAt matter radius =
          3 * framework.parameterValueAt massParameter /
            (framework.gravitationalCouplingValue *
              framework.radiusValueAt radius ^ 3) :=
  ⟨densityLaw.1, densityLaw.2 radius time represented⟩

theorem equation_nine_and_positive_total_mass_give_positive_integration_parameter
    (framework : CurvatureWorldFramework T)
    (massParameter : T.Parameter) (totalMass : T.Mass)
    (cosmos : T.Cosmos) (regime : T.Regime)
    (massPositive :
      framework.totalMassPositiveAt totalMass cosmos regime)
    (massRelation :
      framework.massParameterFromTotalMassCalculatedAt
        massParameter totalMass cosmos regime) :
    framework.positiveMassIntegrationParameterAt
      massParameter cosmos regime := by
  unfold totalMassPositiveAt at massPositive
  unfold massParameterFromTotalMassCalculatedAt at massRelation
  unfold positiveMassIntegrationParameterAt
  rw [massRelation.2]
  have denominatorPositive : 0 < (6 : Real) * Real.pi ^ 2 :=
    mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)
  exact
    div_pos (mul_pos massRelation.1 massPositive) denominatorPositive

def RelativisticCurvatureSetup
    (framework : CurvatureWorldFramework T) : Prop :=
  framework.descriptionValidAt framework.description framework.regime ∧
    framework.fieldEquationsWithCosmologicalTermAt
        framework.fieldEquationSystem framework.cosmologicalParameter
          framework.geometry framework.matter framework.cosmos
            framework.regime ∧
      framework.incoherentMatterAt
          framework.matter framework.cosmos framework.regime ∧
        framework.matterAtRelativeRestAt
            framework.matter framework.cosmos framework.regime ∧
          framework.spatialCurvatureUniformAt
              framework.geometry framework.cosmos framework.regime ∧
            framework.radiusMayDependOnTimeAt
                framework.geometry framework.cosmos framework.regime ∧
              framework.radiusRepresentsCurvatureScaleAt
                  framework.earlierRadius framework.geometry framework.cosmos
                    framework.earlierTime framework.regime ∧
                framework.radiusRepresentsCurvatureScaleAt
                    framework.laterRadius framework.geometry framework.cosmos
                      framework.laterTime framework.regime ∧
                  framework.timeEarlierThan
                      framework.earlierTime framework.laterTime ∧
                    framework.timeOrthogonalToSpaceAt
                        framework.geometry framework.cosmos
                          framework.regime ∧
                      framework.orthogonalityChosenForCalculationAt
                        framework.geometry framework.cosmos framework.regime

theorem assumptions_and_variable_radius_ansatz_establish_setup
    (framework : CurvatureWorldFramework T)
    (valid :
      framework.descriptionValidAt
        framework.description framework.regime)
    (equations :
      framework.fieldEquationsWithCosmologicalTermAt
        framework.fieldEquationSystem framework.cosmologicalParameter
          framework.geometry framework.matter framework.cosmos
            framework.regime)
    (incoherent :
      framework.incoherentMatterAt
        framework.matter framework.cosmos framework.regime)
    (relativeRest :
      framework.matterAtRelativeRestAt
        framework.matter framework.cosmos framework.regime)
    (homogeneous :
      framework.spatialCurvatureUniformAt
        framework.geometry framework.cosmos framework.regime)
    (variableRadius :
      framework.radiusMayDependOnTimeAt
        framework.geometry framework.cosmos framework.regime)
    (earlierScale :
      framework.radiusRepresentsCurvatureScaleAt
        framework.earlierRadius framework.geometry framework.cosmos
          framework.earlierTime framework.regime)
    (laterScale :
      framework.radiusRepresentsCurvatureScaleAt
        framework.laterRadius framework.geometry framework.cosmos
          framework.laterTime framework.regime)
    (ordered :
      framework.timeEarlierThan
        framework.earlierTime framework.laterTime)
    (orthogonal :
      framework.timeOrthogonalToSpaceAt
        framework.geometry framework.cosmos framework.regime)
    (calculationChoice :
      framework.orthogonalityChosenForCalculationAt
        framework.geometry framework.cosmos framework.regime) :
    framework.RelativisticCurvatureSetup :=
  ⟨valid, equations, incoherent, relativeRest, homogeneous, variableRadius,
    earlierScale, laterScale, ordered, orthogonal, calculationChoice⟩

def StationaryNonstationarySplitCalculation
    (framework : CurvatureWorldFramework T) : Prop :=
  framework.RelativisticCurvatureSetup →
    framework.mixedFieldEquationsSplitStationaryAndNonstationaryAt
        framework.fieldEquationSystem framework.cosmos framework.regime ∧
      framework.stationaryBranchIdentifiedAt
          framework.cosmos framework.regime ∧
        framework.nonstationaryBranchIdentifiedAt
          framework.cosmos framework.regime

def EstablishedStationaryNonstationarySplit
    (framework : CurvatureWorldFramework T) : Prop :=
  framework.RelativisticCurvatureSetup ∧
    framework.mixedFieldEquationsSplitStationaryAndNonstationaryAt
        framework.fieldEquationSystem framework.cosmos framework.regime ∧
      framework.stationaryBranchIdentifiedAt
          framework.cosmos framework.regime ∧
        framework.nonstationaryBranchIdentifiedAt
          framework.cosmos framework.regime ∧
          framework.StationaryNonstationarySplitCalculation

theorem mixed_equations_split_stationary_and_nonstationary_branches
    (framework : CurvatureWorldFramework T)
    (setup : framework.RelativisticCurvatureSetup)
    (calculation : framework.StationaryNonstationarySplitCalculation) :
    framework.EstablishedStationaryNonstationarySplit := by
  have split := calculation setup
  exact ⟨setup, split.1, split.2.1, split.2.2, calculation⟩

def StationaryClassificationCalculation
    (framework : CurvatureWorldFramework T) : Prop :=
  framework.EstablishedStationaryNonstationarySplit →
    framework.stationaryWorldClassifiedAsAt
        framework.einsteinWorld framework.cosmos framework.regime ∧
      framework.stationaryWorldClassifiedAsAt
          framework.deSitterWorld framework.cosmos framework.regime ∧
        framework.stationaryClassificationExhaustedBySelectedCasesAt
            framework.cosmos framework.regime ∧
          framework.einsteinMatterRadiusRelationRecoveredAt
              framework.einsteinWorld framework.matter framework.cosmos
                framework.regime ∧
            framework.deSitterMatterVanishingRecoveredAt
              framework.deSitterWorld framework.matter framework.cosmos
                framework.regime

def EstablishedStationaryClassification
    (framework : CurvatureWorldFramework T) : Prop :=
  framework.EstablishedStationaryNonstationarySplit ∧
    framework.stationaryWorldClassifiedAsAt
        framework.einsteinWorld framework.cosmos framework.regime ∧
      framework.stationaryWorldClassifiedAsAt
          framework.deSitterWorld framework.cosmos framework.regime ∧
        framework.stationaryClassificationExhaustedBySelectedCasesAt
            framework.cosmos framework.regime ∧
          framework.einsteinMatterRadiusRelationRecoveredAt
              framework.einsteinWorld framework.matter framework.cosmos
                framework.regime ∧
            framework.deSitterMatterVanishingRecoveredAt
                framework.deSitterWorld framework.matter framework.cosmos
                  framework.regime ∧
              framework.StationaryClassificationCalculation

theorem stationary_equations_recover_einstein_and_de_sitter_worlds
    (framework : CurvatureWorldFramework T)
    (split : framework.EstablishedStationaryNonstationarySplit)
    (calculation : framework.StationaryClassificationCalculation) :
    framework.EstablishedStationaryClassification := by
  have result := calculation split
  exact
    ⟨split, result.1, result.2.1, result.2.2.1, result.2.2.2.1,
      result.2.2.2.2, calculation⟩

theorem stationary_classification_retains_matter_contrast
    (framework : CurvatureWorldFramework T)
    (classification : framework.EstablishedStationaryClassification) :
    framework.einsteinMatterRadiusRelationRecoveredAt
        framework.einsteinWorld framework.matter framework.cosmos
          framework.regime ∧
      framework.deSitterMatterVanishingRecoveredAt
        framework.deSitterWorld framework.matter framework.cosmos
          framework.regime := by
  rcases classification with
    ⟨_split, _einstein, _deSitter, _exhausted,
      einsteinMatter, deSitterVacuum, _calculation⟩
  exact ⟨einsteinMatter, deSitterVacuum⟩

def NonstationaryMassSetup
    (framework : CurvatureWorldFramework T) : Prop :=
  framework.totalMassPositiveAt
    framework.totalMass framework.cosmos framework.regime

def NonstationaryReductionCalculation
    (framework : CurvatureWorldFramework T) : Prop :=
  framework.EstablishedStationaryNonstationarySplit →
    framework.NonstationaryMassSetup →
      framework.lapseNormalizedOnNonstationaryBranchAt
          framework.cosmos framework.regime ∧
        framework.radiusDensityEquationsReducedAt
            framework.fieldEquationSystem framework.geometry
              framework.matter framework.cosmos framework.regime ∧
          framework.radiusEvolutionIntegralObtainedAt
              framework.geometry framework.matter framework.cosmos
                framework.regime ∧
            framework.EquationsFourThroughSixRadiusEvolutionFormulaAt ∧
              framework.densityMassRadiusLawCalculatedAt
                  framework.matter framework.massIntegrationParameter
                    framework.geometry framework.cosmos framework.regime ∧
                framework.massParameterFromTotalMassCalculatedAt
                    framework.massIntegrationParameter framework.totalMass
                      framework.cosmos framework.regime

def EstablishedNonstationaryReduction
    (framework : CurvatureWorldFramework T) : Prop :=
  framework.EstablishedStationaryNonstationarySplit ∧
    framework.NonstationaryMassSetup ∧
      framework.lapseNormalizedOnNonstationaryBranchAt
          framework.cosmos framework.regime ∧
        framework.radiusDensityEquationsReducedAt
            framework.fieldEquationSystem framework.geometry
              framework.matter framework.cosmos framework.regime ∧
          framework.radiusEvolutionIntegralObtainedAt
              framework.geometry framework.matter framework.cosmos
                framework.regime ∧
            framework.EquationsFourThroughSixRadiusEvolutionFormulaAt ∧
              framework.densityMassRadiusLawCalculatedAt
                  framework.matter framework.massIntegrationParameter
                    framework.geometry framework.cosmos framework.regime ∧
                framework.massParameterFromTotalMassCalculatedAt
                    framework.massIntegrationParameter framework.totalMass
                      framework.cosmos framework.regime ∧
                  framework.positiveMassIntegrationParameterAt
                      framework.massIntegrationParameter framework.cosmos
                        framework.regime ∧
                    framework.NonstationaryReductionCalculation

/-- The imported p. 381-382 reduction retains Friedmann's displayed
equations (4)-(6), not only a named radius-evolution result. -/
theorem nonstationary_calculation_retains_equations_four_through_six
    (framework : CurvatureWorldFramework T)
    (split : framework.EstablishedStationaryNonstationarySplit)
    (massSetup : framework.NonstationaryMassSetup)
    (calculation : framework.NonstationaryReductionCalculation) :
    framework.EquationsFourThroughSixRadiusEvolutionFormulaAt :=
  (calculation split massSetup).2.2.2.1

theorem nonstationary_field_equations_reduce_to_radius_evolution
    (framework : CurvatureWorldFramework T)
    (split : framework.EstablishedStationaryNonstationarySplit)
    (massSetup : framework.NonstationaryMassSetup)
    (calculation : framework.NonstationaryReductionCalculation)
    (equationsFourThroughSix :
      framework.EquationsFourThroughSixRadiusEvolutionFormulaAt) :
    framework.EstablishedNonstationaryReduction := by
  have result := calculation split massSetup
  have positiveParameter :=
    framework.equation_nine_and_positive_total_mass_give_positive_integration_parameter
      framework.massIntegrationParameter framework.totalMass
        framework.cosmos framework.regime massSetup result.2.2.2.2.2
  exact
    ⟨split, massSetup, result.1, result.2.1, result.2.2.1,
      equationsFourThroughSix, result.2.2.2.2.1,
      result.2.2.2.2.2, positiveParameter, calculation⟩

/-- The established nonstationary reduction exposes equations (4)-(6) as
literal radius, density, and first-integral formulas. -/
theorem nonstationary_reduction_retains_equations_four_through_six
    (framework : CurvatureWorldFramework T)
    (reduction : framework.EstablishedNonstationaryReduction) :
    framework.EquationsFourThroughSixRadiusEvolutionFormulaAt := by
  rcases reduction with
    ⟨_split, _massSetup, _lapse, _reduced, _evolution,
      equationsFourThroughSix, _densityLaw, _massRelation,
      _positiveParameter, _calculation⟩
  exact equationsFourThroughSix

/-- The main nonstationary route consumes the actual shared field equations.
Energy conservation follows from their differential compatibility, rather
than from an independently supplied density-rate number. -/
theorem nonstationary_reduction_exhibits_actual_fluid_evolution
    (framework : CurvatureWorldFramework T)
    (reduction : framework.EstablishedNonstationaryReduction)
    (time : Real) (inDomain : time ∈ framework.evolutionTimeDomain) :
    framework.toHomogeneousFluidHistory.NonvacuousHomogeneousFluidEvolutionAt time := by
  rcases framework.nonstationary_reduction_retains_equations_four_through_six reduction with
    ⟨lightPositive, couplingPositive, domainOpen, evolution, _calibration, _moving⟩
  have regular := (evolution time inDomain).1
  have constraintNear :=
    framework.toHomogeneousFluidHistory.constraint_on_open_domain_holds_near
      framework.evolutionTimeDomain domainOpen
      (fun nearby nearbyInDomain => (evolution nearby nearbyInDomain).2.1)
      time inDomain
  exact framework.toHomogeneousFluidHistory.field_equations_realize_nonvacuous_fluid_evolution
    time ⟨lightPositive, mul_pos couplingPositive (sq_pos_of_pos lightPositive)⟩
    regular constraintNear (evolution time inDomain).2.2.1

theorem represented_nonstationary_point_exhibits_actual_fluid_evolution
    (framework : CurvatureWorldFramework T)
    (reduction : framework.EstablishedNonstationaryReduction)
    (radius : T.Radius) (time : T.Time)
    (represented : framework.radiusRepresentsCurvatureScaleAt
      radius framework.geometry framework.cosmos time framework.regime) :
    framework.toHomogeneousFluidHistory.NonvacuousHomogeneousFluidEvolutionAt
      (framework.properTimeValueAt time) := by
  have equations := framework.nonstationary_reduction_retains_equations_four_through_six reduction
  exact framework.nonstationary_reduction_exhibits_actual_fluid_evolution reduction
    (framework.properTimeValueAt time) (equations.2.2.2.2.1 radius time represented).1

/-- A nonstationary solution must actually move somewhere. Isolated
turning points remain allowed; nonstationarity is not `R' != 0` everywhere. -/
theorem nonstationary_reduction_has_an_actual_nonzero_radius_rate
    (framework : CurvatureWorldFramework T)
    (reduction : framework.EstablishedNonstationaryReduction) :
    ∃ time ∈ framework.evolutionTimeDomain,
      framework.toHomogeneousFluidHistory.rate time ≠ 0 :=
  (framework.nonstationary_reduction_retains_equations_four_through_six reduction).2.2.2.2.2

theorem nonstationary_field_equations_imply_actual_dust_conservation
    (framework : CurvatureWorldFramework T)
    (reduction : framework.EstablishedNonstationaryReduction)
    (time : Real) (inDomain : time ∈ framework.evolutionTimeDomain) :
    framework.radiusHistoryValue time * deriv framework.densityHistoryValue time +
      3 * deriv framework.radiusHistoryValue time * framework.densityHistoryValue time = 0 := by
  have actual := framework.nonstationary_reduction_exhibits_actual_fluid_evolution
    reduction time inDomain
  simpa [PhysicsLogic.Framework.HomogeneousFluidHistory.EnergyConservationAt,
    PhysicsLogic.Framework.HomogeneousFluidHistory.energyResidual,
    PhysicsLogic.Framework.HomogeneousFluidHistory.rate, toHomogeneousFluidHistory]
    using actual.2.2.2.2

theorem nonstationary_reduction_retains_density_and_mass_relations
    (framework : CurvatureWorldFramework T)
    (reduction : framework.EstablishedNonstationaryReduction) :
    framework.densityMassRadiusLawCalculatedAt
        framework.matter framework.massIntegrationParameter
          framework.geometry framework.cosmos framework.regime ∧
      framework.massParameterFromTotalMassCalculatedAt
          framework.massIntegrationParameter framework.totalMass
            framework.cosmos framework.regime ∧
        framework.totalMassPositiveAt
            framework.totalMass framework.cosmos framework.regime ∧
          framework.positiveMassIntegrationParameterAt
            framework.massIntegrationParameter framework.cosmos
              framework.regime := by
  rcases reduction with
    ⟨_split, totalMassPositive, _lapse, _reduced, _evolution,
      _equationsFourThroughSix, densityLaw, massRelation,
      positiveParameter, _calculation⟩
  exact
    ⟨densityLaw, massRelation, totalMassPositive, positiveParameter⟩

/--
Friedmann directly supplies the increasing homogeneous curvature-radius
history. Calling that history homogeneous cosmic expansion is a
source-anchored reconstruction, not wording attributed to the 1922 paper.
Keeping the reconstruction as a function of the selected history and its
increase prevents the shared adapter from treating expansion as an
independent stored conclusion.
-/
def ReconstructedExpansionInterpretationCalculation
    (framework : CurvatureWorldFramework T) : Prop :=
  framework.selectedRadiusHistoryRealizesNonstationarySolutionAt
      framework.geometry framework.matter framework.cosmos
        framework.earlierRadius framework.earlierTime
          framework.laterRadius framework.laterTime framework.regime →
    framework.radiusIncreasesBetweenAt
        framework.cosmos framework.earlierRadius framework.earlierTime
          framework.laterRadius framework.laterTime framework.regime →
      framework.homogeneousCosmicExpansionAt
        framework.cosmos framework.earlierRadius framework.earlierTime
          framework.laterRadius framework.laterTime framework.regime

/--
Friedmann pp. 383-385 directly supply the root classification, monotone world
types, selected nonstationary history, and increasing curvature radius. The
final conjunct retains the separate reconstructed physical-interpretation
bridge above; it is not attributed to Friedmann as later expansion-of-space
terminology.
-/
def RootClassificationCalculation
    (framework : CurvatureWorldFramework T) : Prop :=
  framework.EstablishedNonstationaryReduction →
    framework.rootStructureClassifiedAt
        framework.fieldEquationSystem framework.cosmos framework.regime ∧
      framework.criticalParameterCalculatedFromMassAt
          framework.criticalCosmologicalParameter
            framework.massIntegrationParameter framework.cosmos
              framework.regime ∧
        framework.negativeParameterOnePositiveRootClassifiedAt
            framework.massIntegrationParameter
              framework.lowerPositiveTurningRadius framework.cosmos
                framework.regime ∧
          framework.subcriticalPositiveParameterTwoRootsClassifiedAt
              framework.massIntegrationParameter
                framework.lowerPositiveTurningRadius
                  framework.upperPositiveTurningRadius framework.cosmos
                    framework.regime ∧
            framework.supercriticalParameterNoPositiveRootsClassifiedAt
                framework.criticalCosmologicalParameter framework.cosmos
                  framework.regime ∧
              framework.lowerTurningRootIncreasesWithParameterAndMassAt
                  framework.lowerPositiveTurningRadius
                    framework.massIntegrationParameter framework.cosmos
                      framework.regime ∧
                framework.upperTurningRootDecreasesWithParameterAndMassAt
                    framework.upperPositiveTurningRadius
                      framework.massIntegrationParameter framework.cosmos
                        framework.regime ∧
                  framework.initialRadiusBetweenRootsForbiddenAt
                      framework.lowerPositiveTurningRadius
                        framework.upperPositiveTurningRadius framework.cosmos
                          framework.regime ∧
                    framework.initialRadiusAboveNegativeRootForbiddenAt
                        framework.lowerPositiveTurningRadius framework.cosmos
                          framework.regime ∧
                      framework.timeOrientationChosenForIncreasingRadiusAt
                        framework.cosmos framework.regime

def EstablishedRootClassification
    (framework : CurvatureWorldFramework T) : Prop :=
  framework.EstablishedNonstationaryReduction ∧
    framework.rootStructureClassifiedAt
        framework.fieldEquationSystem framework.cosmos framework.regime ∧
      framework.criticalParameterCalculatedFromMassAt
          framework.criticalCosmologicalParameter
            framework.massIntegrationParameter framework.cosmos
              framework.regime ∧
        framework.negativeParameterOnePositiveRootClassifiedAt
            framework.massIntegrationParameter
              framework.lowerPositiveTurningRadius framework.cosmos
                framework.regime ∧
          framework.subcriticalPositiveParameterTwoRootsClassifiedAt
              framework.massIntegrationParameter
                framework.lowerPositiveTurningRadius
                  framework.upperPositiveTurningRadius framework.cosmos
                    framework.regime ∧
            framework.supercriticalParameterNoPositiveRootsClassifiedAt
                framework.criticalCosmologicalParameter framework.cosmos
                  framework.regime ∧
              framework.lowerTurningRootIncreasesWithParameterAndMassAt
                  framework.lowerPositiveTurningRadius
                    framework.massIntegrationParameter framework.cosmos
                      framework.regime ∧
                framework.upperTurningRootDecreasesWithParameterAndMassAt
                    framework.upperPositiveTurningRadius
                      framework.massIntegrationParameter framework.cosmos
                        framework.regime ∧
                  framework.initialRadiusBetweenRootsForbiddenAt
                      framework.lowerPositiveTurningRadius
                        framework.upperPositiveTurningRadius framework.cosmos
                          framework.regime ∧
                    framework.initialRadiusAboveNegativeRootForbiddenAt
                        framework.lowerPositiveTurningRadius framework.cosmos
                          framework.regime ∧
                      framework.timeOrientationChosenForIncreasingRadiusAt
                          framework.cosmos framework.regime ∧
                        framework.RootClassificationCalculation

theorem root_analysis_classifies_parameter_and_turning_radius_regimes
    (framework : CurvatureWorldFramework T)
    (reduction : framework.EstablishedNonstationaryReduction)
    (calculation : framework.RootClassificationCalculation) :
    framework.EstablishedRootClassification := by
  have result := calculation reduction
  exact
    ⟨reduction, result.1, result.2.1, result.2.2.1,
      result.2.2.2.1, result.2.2.2.2.1, result.2.2.2.2.2.1,
      result.2.2.2.2.2.2.1, result.2.2.2.2.2.2.2.1,
      result.2.2.2.2.2.2.2.2.1, result.2.2.2.2.2.2.2.2.2,
      calculation⟩

theorem root_classification_retains_forbidden_initial_radii
    (framework : CurvatureWorldFramework T)
    (roots : framework.EstablishedRootClassification) :
    framework.subcriticalPositiveParameterTwoRootsClassifiedAt
        framework.massIntegrationParameter
          framework.lowerPositiveTurningRadius
            framework.upperPositiveTurningRadius framework.cosmos
              framework.regime ∧
      framework.initialRadiusBetweenRootsForbiddenAt
          framework.lowerPositiveTurningRadius
            framework.upperPositiveTurningRadius framework.cosmos
              framework.regime ∧
        framework.initialRadiusAboveNegativeRootForbiddenAt
            framework.lowerPositiveTurningRadius framework.cosmos
              framework.regime ∧
          framework.timeOrientationChosenForIncreasingRadiusAt
            framework.cosmos framework.regime := by
  rcases roots with
    ⟨_reduction, _structure, _critical, _negative, twoRoots,
      _supercritical, _lowerTrend, _upperTrend, betweenForbidden,
      negativeForbidden, orientation, _calculation⟩
  exact ⟨twoRoots, betweenForbidden, negativeForbidden, orientation⟩

def MonotoneWorldCalculation
    (framework : CurvatureWorldFramework T) : Prop :=
  framework.EstablishedRootClassification →
    framework.monotoneFirstKindWorldObtainedAt
        framework.monotoneFirstKindWorld framework.cosmos framework.regime ∧
      framework.monotoneSecondKindWorldObtainedAt
          framework.monotoneSecondKindWorld framework.cosmos
            framework.regime ∧
        framework.monotoneFirstKindWorld ≠
            framework.monotoneSecondKindWorld ∧
          framework.firstKindBeginsAtZeroRadiusAt
              framework.monotoneFirstKindWorld framework.zeroRadius
                framework.cosmos framework.regime ∧
            framework.firstKindCreationDurationCalculatedAt
                framework.monotoneFirstKindWorld
                  framework.firstKindCreationDuration framework.cosmos
                    framework.regime ∧
              framework.firstKindCreationDurationTrendCalculatedAt
                  framework.monotoneFirstKindWorld framework.cosmos
                    framework.regime ∧
                framework.firstKindCreationDurationCanDivergeNearCriticalAt
                    framework.monotoneFirstKindWorld
                      framework.criticalCosmologicalParameter
                        framework.cosmos framework.regime ∧
                  framework.secondKindBeginsAtUpperTurningRadiusAt
                      framework.monotoneSecondKindWorld
                        framework.upperPositiveTurningRadius framework.cosmos
                          framework.regime ∧
                    framework.secondKindCreationDurationCalculatedAt
                        framework.monotoneSecondKindWorld
                          framework.secondKindCreationDuration framework.cosmos
                            framework.regime ∧
                      framework.selectedRadiusHistoryRealizesNonstationarySolutionAt
                          framework.geometry framework.matter framework.cosmos
                            framework.earlierRadius framework.earlierTime
                              framework.laterRadius framework.laterTime
                                framework.regime ∧
                        framework.radiusIncreasesBetweenAt
                          framework.cosmos framework.earlierRadius
                            framework.earlierTime framework.laterRadius
                              framework.laterTime framework.regime

def EstablishedMonotoneWorldAssessment
    (framework : CurvatureWorldFramework T) : Prop :=
  framework.EstablishedRootClassification ∧
    framework.monotoneFirstKindWorldObtainedAt
        framework.monotoneFirstKindWorld framework.cosmos framework.regime ∧
      framework.monotoneSecondKindWorldObtainedAt
          framework.monotoneSecondKindWorld framework.cosmos
            framework.regime ∧
        framework.monotoneFirstKindWorld ≠
            framework.monotoneSecondKindWorld ∧
          framework.firstKindBeginsAtZeroRadiusAt
              framework.monotoneFirstKindWorld framework.zeroRadius
                framework.cosmos framework.regime ∧
            framework.firstKindCreationDurationCalculatedAt
                framework.monotoneFirstKindWorld
                  framework.firstKindCreationDuration framework.cosmos
                    framework.regime ∧
              framework.firstKindCreationDurationTrendCalculatedAt
                  framework.monotoneFirstKindWorld framework.cosmos
                    framework.regime ∧
                framework.firstKindCreationDurationCanDivergeNearCriticalAt
                    framework.monotoneFirstKindWorld
                      framework.criticalCosmologicalParameter
                        framework.cosmos framework.regime ∧
                  framework.secondKindBeginsAtUpperTurningRadiusAt
                      framework.monotoneSecondKindWorld
                        framework.upperPositiveTurningRadius framework.cosmos
                          framework.regime ∧
                    framework.secondKindCreationDurationCalculatedAt
                        framework.monotoneSecondKindWorld
                          framework.secondKindCreationDuration framework.cosmos
                            framework.regime ∧
                      framework.selectedRadiusHistoryRealizesNonstationarySolutionAt
                          framework.geometry framework.matter framework.cosmos
                            framework.earlierRadius framework.earlierTime
                              framework.laterRadius framework.laterTime
                                framework.regime ∧
                        framework.radiusIncreasesBetweenAt
                            framework.cosmos framework.earlierRadius
                              framework.earlierTime framework.laterRadius
                                framework.laterTime framework.regime ∧
                          framework.MonotoneWorldCalculation ∧
                            framework.ReconstructedExpansionInterpretationCalculation

theorem root_analysis_yields_distinct_monotone_worlds
    (framework : CurvatureWorldFramework T)
    (roots : framework.EstablishedRootClassification)
    (calculation : framework.MonotoneWorldCalculation)
    (interpretation :
      framework.ReconstructedExpansionInterpretationCalculation) :
    framework.EstablishedMonotoneWorldAssessment := by
  have result := calculation roots
  exact
    ⟨roots, result.1, result.2.1, result.2.2.1,
      result.2.2.2.1, result.2.2.2.2.1, result.2.2.2.2.2.1,
      result.2.2.2.2.2.2.1, result.2.2.2.2.2.2.2.1,
      result.2.2.2.2.2.2.2.2.1, result.2.2.2.2.2.2.2.2.2.1,
      result.2.2.2.2.2.2.2.2.2.2, calculation, interpretation⟩

theorem monotone_worlds_retain_distinct_creation_origins
    (framework : CurvatureWorldFramework T)
    (monotone : framework.EstablishedMonotoneWorldAssessment) :
    framework.firstKindBeginsAtZeroRadiusAt
        framework.monotoneFirstKindWorld framework.zeroRadius
          framework.cosmos framework.regime ∧
      framework.secondKindBeginsAtUpperTurningRadiusAt
          framework.monotoneSecondKindWorld
            framework.upperPositiveTurningRadius framework.cosmos
              framework.regime ∧
        framework.firstKindCreationDurationCanDivergeNearCriticalAt
            framework.monotoneFirstKindWorld
              framework.criticalCosmologicalParameter framework.cosmos
                framework.regime := by
  rcases monotone with
    ⟨_roots, _first, _second, _distinct, firstOrigin,
      _firstDuration, _trend, divergence, secondOrigin,
      _secondDuration, _history, _increase, _calculation,
      _interpretation⟩
  exact ⟨firstOrigin, secondOrigin, divergence⟩

theorem monotone_world_has_numerically_ordered_radius_times
    (framework : CurvatureWorldFramework T)
    (monotone : framework.EstablishedMonotoneWorldAssessment) :
    framework.properTimeValueAt framework.earlierTime <
        framework.properTimeValueAt framework.laterTime ∧
      framework.radiusValueAt framework.earlierRadius <
        framework.radiusValueAt framework.laterRadius := by
  rcases monotone with
    ⟨_roots, _first, _second, _distinct, _firstOrigin, _firstDuration,
      _trend, _divergence, _secondOrigin, _secondDuration, _history,
      increase, _calculation, _interpretation⟩
  exact increase

def PeriodicWorldCalculation
    (framework : CurvatureWorldFramework T) : Prop :=
  framework.EstablishedRootClassification →
    framework.periodicWorldObtainedAt
        framework.periodicWorld framework.cosmos framework.regime ∧
      framework.monotoneFirstKindWorld ≠ framework.periodicWorld ∧
        framework.monotoneSecondKindWorld ≠ framework.periodicWorld ∧
          framework.periodicBranchBelowLowerTurningRadiusAt
              framework.periodicWorld framework.lowerPositiveTurningRadius
                framework.cosmos framework.regime ∧
            framework.periodicRadiusVariesBetweenAt
                framework.periodicWorld framework.zeroRadius
                  framework.lowerPositiveTurningRadius framework.cosmos
                    framework.regime ∧
              framework.worldPeriodCalculatedAt
                  framework.periodicWorld framework.selectedWorldPeriod
                    framework.cosmos framework.regime ∧
                framework.worldPeriodIncreasesWithCosmologicalParameterAt
                    framework.periodicWorld framework.cosmos
                      framework.regime ∧
                  framework.worldPeriodDivergesAtCriticalParameterAt
                      framework.periodicWorld
                        framework.criticalCosmologicalParameter
                          framework.cosmos framework.regime ∧
                    framework.smallParameterWorldPeriodApproximationCalculatedAt
                        framework.periodicWorld framework.selectedWorldPeriod
                          framework.massIntegrationParameter framework.cosmos
                            framework.regime

def EstablishedPeriodicWorldAssessment
    (framework : CurvatureWorldFramework T) : Prop :=
  framework.EstablishedRootClassification ∧
    framework.periodicWorldObtainedAt
        framework.periodicWorld framework.cosmos framework.regime ∧
      framework.monotoneFirstKindWorld ≠ framework.periodicWorld ∧
        framework.monotoneSecondKindWorld ≠ framework.periodicWorld ∧
          framework.periodicBranchBelowLowerTurningRadiusAt
              framework.periodicWorld framework.lowerPositiveTurningRadius
                framework.cosmos framework.regime ∧
            framework.periodicRadiusVariesBetweenAt
                framework.periodicWorld framework.zeroRadius
                  framework.lowerPositiveTurningRadius framework.cosmos
                    framework.regime ∧
              framework.worldPeriodCalculatedAt
                  framework.periodicWorld framework.selectedWorldPeriod
                    framework.cosmos framework.regime ∧
                framework.worldPeriodIncreasesWithCosmologicalParameterAt
                    framework.periodicWorld framework.cosmos
                      framework.regime ∧
                  framework.worldPeriodDivergesAtCriticalParameterAt
                      framework.periodicWorld
                        framework.criticalCosmologicalParameter
                          framework.cosmos framework.regime ∧
                    framework.smallParameterWorldPeriodApproximationCalculatedAt
                          framework.periodicWorld framework.selectedWorldPeriod
                            framework.massIntegrationParameter framework.cosmos
                              framework.regime ∧
                      framework.PeriodicWorldCalculation

theorem root_analysis_yields_periodic_world_and_critical_period_scope
    (framework : CurvatureWorldFramework T)
    (roots : framework.EstablishedRootClassification)
    (calculation : framework.PeriodicWorldCalculation) :
    framework.EstablishedPeriodicWorldAssessment := by
  have result := calculation roots
  exact
    ⟨roots, result.1, result.2.1, result.2.2.1,
      result.2.2.2.1, result.2.2.2.2.1, result.2.2.2.2.2.1,
      result.2.2.2.2.2.2.1, result.2.2.2.2.2.2.2.1,
      result.2.2.2.2.2.2.2.2, calculation⟩

theorem periodic_world_retains_amplitude_and_critical_period_behavior
    (framework : CurvatureWorldFramework T)
    (periodic : framework.EstablishedPeriodicWorldAssessment) :
    framework.periodicRadiusVariesBetweenAt
        framework.periodicWorld framework.zeroRadius
          framework.lowerPositiveTurningRadius framework.cosmos
            framework.regime ∧
      framework.worldPeriodCalculatedAt
          framework.periodicWorld framework.selectedWorldPeriod
            framework.cosmos framework.regime ∧
        framework.worldPeriodIncreasesWithCosmologicalParameterAt
            framework.periodicWorld framework.cosmos framework.regime ∧
          framework.worldPeriodDivergesAtCriticalParameterAt
              framework.periodicWorld
                framework.criticalCosmologicalParameter framework.cosmos
                  framework.regime ∧
            framework.smallParameterWorldPeriodApproximationCalculatedAt
              framework.periodicWorld framework.selectedWorldPeriod
                framework.massIntegrationParameter framework.cosmos
                  framework.regime := by
  rcases periodic with
    ⟨_roots, _periodic, _firstDistinct, _secondDistinct, _branch,
      amplitude, period, increases, diverges, approximation,
      _calculation⟩
  exact ⟨amplitude, period, increases, diverges, approximation⟩

theorem classified_monotone_radius_supports_reconstructed_expansion
    (framework : CurvatureWorldFramework T)
    (classification : framework.EstablishedMonotoneWorldAssessment) :
    framework.homogeneousCosmicExpansionAt
      framework.cosmos framework.earlierRadius framework.earlierTime
        framework.laterRadius framework.laterTime framework.regime := by
  rcases classification with
    ⟨_roots, _firstKind, _secondKind, _firstSecondDistinct,
      _firstOrigin, _firstDuration, _firstTrend, _firstDivergence,
      _secondOrigin, _secondDuration, selectedRadiusHistory, increase,
      _calculation, interpretationBridge⟩
  exact interpretationBridge selectedRadiusHistory increase

/--
Friedmann, p. 385: after obtaining the periodic world, the paper keeps two
temporal viewpoints distinct. Identifying events with the same spatial
coordinates after an integer multiple of the world period makes
world-existence time finite.
If time instead ranges from -infinity to +infinity and coincidence requires
all world coordinates to agree, spatial curvature is genuinely periodic. The
paper does not select either viewpoint as the actual one, so the result
remains a pair of conditional branches rather than a chosen temporal
topology.
-/
def PeriodicTemporalInterpretation
    (framework : CurvatureWorldFramework T) : Prop :=
  (framework.sameSpaceIntegerPeriodSeparatedEventsIdentifiedAt
      framework.periodicWorld framework.cosmos framework.regime →
    framework.finiteWorldExistenceTimeAt
      framework.periodicWorld framework.cosmos framework.regime) ∧
    (framework.timeCoordinateUnboundedAt
        framework.periodicWorld framework.cosmos framework.regime →
      framework.eventsCoincideOnlyAtEqualWorldCoordinatesAt
          framework.periodicWorld framework.cosmos framework.regime →
        framework.genuinelyPeriodicSpatialCurvatureAt
          framework.periodicWorld framework.cosmos framework.regime)

def PeriodicTemporalInterpretationCalculation
    (framework : CurvatureWorldFramework T) : Prop :=
  framework.EstablishedPeriodicWorldAssessment →
    framework.PeriodicTemporalInterpretation

theorem periodic_world_yields_two_temporal_interpretation_branches
    (framework : CurvatureWorldFramework T)
    (periodic : framework.EstablishedPeriodicWorldAssessment)
    (calculation : framework.PeriodicTemporalInterpretationCalculation) :
    framework.PeriodicTemporalInterpretation :=
  calculation periodic

def IllustrativePeriodCalculation
    (framework : CurvatureWorldFramework T) : Prop :=
  framework.illustrativeParameterChoiceAt
      framework.zeroCosmologicalParameter framework.illustrativeMass
        framework.cosmos framework.regime →
    framework.illustrativeWorldPeriodEstimateAt
      framework.cosmos framework.regime

theorem illustrative_parameter_choice_yields_qualified_period_estimate
    (framework : CurvatureWorldFramework T)
    (choice :
      framework.illustrativeParameterChoiceAt
        framework.zeroCosmologicalParameter framework.illustrativeMass
          framework.cosmos framework.regime)
    (calculation : framework.IllustrativePeriodCalculation)
    (notMeasurement :
      ¬framework.worldPeriodEmpiricallyEstablishedAt
        framework.cosmos framework.regime) :
    framework.illustrativeWorldPeriodEstimateAt
        framework.cosmos framework.regime ∧
      ¬framework.worldPeriodEmpiricallyEstablishedAt
        framework.cosmos framework.regime := by
  exact ⟨calculation choice, notMeasurement⟩

def EpistemicScope
    (framework : CurvatureWorldFramework T) : Prop :=
  framework.orthogonalityChosenForCalculationAt
      framework.geometry framework.cosmos framework.regime ∧
    ¬framework.orthogonalityPhysicallyOrPhilosophicallyJustifiedAt
        framework.geometry framework.cosmos framework.regime ∧
      ¬framework.actualWorldKindDeterminedAt
          framework.cosmos framework.regime ∧
        ¬framework.cosmologicalParameterDeterminedAt
            framework.cosmologicalParameter framework.cosmos
              framework.regime ∧
          framework.causalityAndCentrifugalQuestionsMayInformWorldChoiceAt
              framework.cosmos framework.regime ∧
            framework.electrodynamicConsiderationsMayDetermineParameterAt
                framework.cosmologicalParameter framework.cosmos
                  framework.regime ∧
              framework.illustrativeParameterChoiceAt
                  framework.zeroCosmologicalParameter
                    framework.illustrativeMass framework.cosmos
                      framework.regime ∧
                framework.illustrativeWorldPeriodEstimateAt
                    framework.cosmos framework.regime ∧
                  ¬framework.worldPeriodEmpiricallyEstablishedAt
                    framework.cosmos framework.regime

theorem paper_scope_retains_world_and_parameter_underdetermination
    (framework : CurvatureWorldFramework T)
    (calculationChoice :
      framework.orthogonalityChosenForCalculationAt
        framework.geometry framework.cosmos framework.regime)
    (noPhysicalJustification :
      ¬framework.orthogonalityPhysicallyOrPhilosophicallyJustifiedAt
        framework.geometry framework.cosmos framework.regime)
    (worldUnderdetermined :
      ¬framework.actualWorldKindDeterminedAt
        framework.cosmos framework.regime)
    (parameterUndetermined :
      ¬framework.cosmologicalParameterDeterminedAt
        framework.cosmologicalParameter framework.cosmos framework.regime)
    (possibleWorldChoiceGuidance :
      framework.causalityAndCentrifugalQuestionsMayInformWorldChoiceAt
        framework.cosmos framework.regime)
    (possibleParameterGuidance :
      framework.electrodynamicConsiderationsMayDetermineParameterAt
        framework.cosmologicalParameter framework.cosmos framework.regime)
    (illustrativeChoice :
      framework.illustrativeParameterChoiceAt
        framework.zeroCosmologicalParameter framework.illustrativeMass
          framework.cosmos framework.regime)
    (illustration :
      framework.illustrativeWorldPeriodEstimateAt
        framework.cosmos framework.regime)
    (notMeasurement :
      ¬framework.worldPeriodEmpiricallyEstablishedAt
        framework.cosmos framework.regime) :
    framework.EpistemicScope :=
  ⟨calculationChoice, noPhysicalJustification, worldUnderdetermined,
    parameterUndetermined, possibleWorldChoiceGuidance,
      possibleParameterGuidance, illustrativeChoice, illustration,
        notMeasurement⟩

def toWorldAlternativeSelectionStatusContext
    (framework : CurvatureWorldFramework T) :
    AlternativeSelectionStatusContext T.WorldKind T.Regime where
  proposedAt := fun worldKind regime =>
    framework.monotoneFirstKindWorldObtainedAt
        worldKind framework.cosmos regime ∨
      framework.monotoneSecondKindWorldObtainedAt
          worldKind framework.cosmos regime ∨
        framework.periodicWorldObtainedAt
          worldKind framework.cosmos regime
  alternativesDistinctAt := fun left right _regime => left ≠ right
  uniquelySelectedAt := fun worldKind regime =>
    framework.actualWorldKindAt worldKind framework.cosmos regime ∧
      ∀ candidate,
        framework.actualWorldKindAt candidate framework.cosmos regime →
          candidate = worldKind

/--
The shared reduced cosmological calculation leaves the selected monotone and
periodic world branches in one inhabited admissible domain. Neither candidate
is asserted to be the actually realized universe.
-/
def toSelectedWorldBranchDeterminationContext
    (framework : CurvatureWorldFramework T) :
    DeterminationContext T.WorldKind Unit T.Regime where
  reduce := fun _ => ()
  admissible := fun world regime =>
    (world = framework.monotoneFirstKindWorld ∧
      framework.monotoneFirstKindWorldObtainedAt
        world framework.cosmos regime) ∨
    (world = framework.periodicWorld ∧
      framework.periodicWorldObtainedAt world framework.cosmos regime)

/-- Two calculated, physically distinct branches defeat world determination. -/
theorem distinct_world_branches_refute_reduced_cosmological_determination
    (framework : CurvatureWorldFramework T)
    (monotone : framework.EstablishedMonotoneWorldAssessment)
    (periodic : framework.EstablishedPeriodicWorldAssessment) :
    (framework.toSelectedWorldBranchDeterminationContext
        |>.AdmissibleDomainInhabitedAt framework.regime) ∧
      ¬(framework.toSelectedWorldBranchDeterminationContext
        |>.ReducedDeterminesFullAt framework.regime) := by
  have first := monotone.2.1
  have recurring := periodic.2.1
  have distinct := periodic.2.2.1
  have firstAdmissible :
      framework.toSelectedWorldBranchDeterminationContext.admissible
        framework.monotoneFirstKindWorld framework.regime :=
    Or.inl ⟨rfl, first⟩
  have periodicAdmissible :
      framework.toSelectedWorldBranchDeterminationContext.admissible
        framework.periodicWorld framework.regime :=
    Or.inr ⟨rfl, recurring⟩
  refine ⟨⟨framework.monotoneFirstKindWorld, firstAdmissible⟩, ?_⟩
  intro determines
  exact distinct
    (determines.2 framework.monotoneFirstKindWorld framework.periodicWorld
      firstAdmissible periodicAdmissible rfl)

/--
Friedmann, pp. 383-386: root analysis supplies distinct monotone and periodic
world classes, while the closing scope statement says existing knowledge does
not determine which world describes actuality. This adapter derives only the
corresponding open-alternatives status.
-/
theorem classified_world_kinds_remain_open_alternatives
    (framework : CurvatureWorldFramework T)
    (monotone : framework.EstablishedMonotoneWorldAssessment)
    (periodic : framework.EstablishedPeriodicWorldAssessment)
    (scope : framework.EpistemicScope) :
    (framework.toWorldAlternativeSelectionStatusContext
      |>.OpenAlternativePairAt
        framework.monotoneFirstKindWorld framework.periodicWorld
          framework.regime) ∧
      ¬framework.actualWorldKindDeterminedAt
        framework.cosmos framework.regime := by
  rcases monotone with
    ⟨_roots, firstKind, _secondKind, _firstSecondDistinct,
      _firstOrigin, _firstDuration, _firstTrend, _firstDivergence,
      _secondOrigin, _secondDuration, _history, _increase,
      _calculation, _interpretation⟩
  rcases periodic with
    ⟨_roots, periodicWorld, firstPeriodicDistinct,
      _secondPeriodicDistinct, _branch, _amplitude, _period,
      _increases, _diverges, _approximation, _calculation⟩
  have undetermined :
      ¬framework.actualWorldKindDeterminedAt
        framework.cosmos framework.regime :=
    scope.2.2.1
  refine ⟨⟨firstPeriodicDistinct, Or.inl firstKind,
    Or.inr (Or.inr periodicWorld), ?_, ?_⟩, undetermined⟩
  · intro selected
    exact undetermined
      ⟨framework.monotoneFirstKindWorld, selected.1, selected.2⟩
  · intro selected
    exact undetermined
      ⟨framework.periodicWorld, selected.1, selected.2⟩

def CompleteScopedResult
    (framework : CurvatureWorldFramework T) : Prop :=
  framework.RelativisticCurvatureSetup ∧
    framework.EstablishedStationaryNonstationarySplit ∧
      framework.EstablishedStationaryClassification ∧
        framework.EstablishedNonstationaryReduction ∧
          framework.EstablishedRootClassification ∧
            framework.EstablishedMonotoneWorldAssessment ∧
              framework.EstablishedPeriodicWorldAssessment ∧
                framework.PeriodicTemporalInterpretation ∧
                  framework.EpistemicScope

theorem independent_routes_establish_complete_friedmann_result
    (framework : CurvatureWorldFramework T)
    (setup : framework.RelativisticCurvatureSetup)
    (split : framework.EstablishedStationaryNonstationarySplit)
    (stationary : framework.EstablishedStationaryClassification)
    (nonstationary : framework.EstablishedNonstationaryReduction)
    (roots : framework.EstablishedRootClassification)
    (monotone : framework.EstablishedMonotoneWorldAssessment)
    (periodic : framework.EstablishedPeriodicWorldAssessment)
    (periodicTemporal : framework.PeriodicTemporalInterpretation)
    (scope : framework.EpistemicScope) :
    framework.CompleteScopedResult :=
  ⟨setup, split, stationary, nonstationary, roots, monotone, periodic,
    periodicTemporal, scope⟩

theorem complete_result_retains_open_world_alternatives
    (framework : CurvatureWorldFramework T)
    (result : framework.CompleteScopedResult) :
    (framework.toWorldAlternativeSelectionStatusContext
      |>.OpenAlternativePairAt
        framework.monotoneFirstKindWorld framework.periodicWorld
          framework.regime) ∧
      ¬framework.actualWorldKindDeterminedAt
        framework.cosmos framework.regime :=
  framework.classified_world_kinds_remain_open_alternatives
    result.2.2.2.2.2.1 result.2.2.2.2.2.2.1
      result.2.2.2.2.2.2.2.2

def toHomogeneousCosmicExpansionContext
    (framework : CurvatureWorldFramework T) :
    HomogeneousCosmicExpansionContext
      T.Cosmos T.Geometry T.Matter T.Time T.Radius T.Regime where
  selectedCosmos := framework.cosmos
  selectedGeometry := framework.geometry
  selectedMatter := framework.matter
  selectedEarlierTime := framework.earlierTime
  selectedLaterTime := framework.laterTime
  selectedEarlierRadius := framework.earlierRadius
  selectedLaterRadius := framework.laterRadius
  selectedRegime := framework.regime
  homogeneousSpatialGeometryAt := framework.spatialCurvatureUniformAt
  uniformMatterDistributionAt := fun matter cosmos regime =>
    framework.incoherentMatterAt matter cosmos regime ∧
      framework.matterAtRelativeRestAt matter cosmos regime
  relativisticFieldEquationsApplicableAt :=
    fun geometry matter cosmos regime =>
      framework.fieldEquationsWithCosmologicalTermAt
        framework.fieldEquationSystem framework.cosmologicalParameter
          geometry matter cosmos regime
  radiusRepresentsSpatialScaleAt :=
    framework.radiusRepresentsCurvatureScaleAt
  earlierThan := framework.timeEarlierThan
  radiusEvolutionRelationObtainedAt :=
    framework.radiusEvolutionIntegralObtainedAt
  selectedRadiusHistoryRealizesNonstationarySolutionAt :=
    framework.selectedRadiusHistoryRealizesNonstationarySolutionAt
  radiusIncreasesBetweenAt := framework.radiusIncreasesBetweenAt
  homogeneousCosmicExpansionAt := framework.homogeneousCosmicExpansionAt

def sharedExpansionModel
    (framework : CurvatureWorldFramework T) :
    HomogeneousCosmicExpansionModel
      T.Cosmos T.Geometry T.Matter T.Time T.Radius T.Regime :=
  framework.toHomogeneousCosmicExpansionContext.selectedModel

theorem homogeneous_expansion_model_retains_paper_semantics
    (framework : CurvatureWorldFramework T) :
    framework.toHomogeneousCosmicExpansionContext
      |>.SelectedHomogeneousCosmicExpansionSemanticsAt
        framework.sharedExpansionModel :=
  rfl

theorem relativistic_curvature_setup_realizes_selected_shared_setup
    (framework : CurvatureWorldFramework T)
    (setup : framework.RelativisticCurvatureSetup) :
    framework.toHomogeneousCosmicExpansionContext
      |>.SelectedHomogeneousCosmicExpansionSetupAt
        framework.sharedExpansionModel := by
  rcases setup with
    ⟨_valid, equations, incoherent, relativeRest, homogeneous,
      _variableRadius, earlierScale, laterScale, ordered,
      _orthogonal, _calculationChoice⟩
  exact
    ⟨framework.homogeneous_expansion_model_retains_paper_semantics,
      homogeneous, ⟨incoherent, relativeRest⟩, equations,
      earlierScale, laterScale, ordered⟩

def toHomogeneousCosmicExpansionInterpretation
    (framework : CurvatureWorldFramework T) :
    HomogeneousCosmicExpansionInterpretation
      FriedmannTheory FriedmannWorld
        T.Cosmos T.Geometry T.Matter T.Time T.Radius T.Regime where
  theoryUsesHomogeneousExpansionModel theory model :=
    model = framework.sharedExpansionModel ∧
      framework.theoryUsesSelectedExpansionModelAt theory model
  homogeneousExpansionModelRepresentsWorld model world :=
    model = framework.sharedExpansionModel ∧
      framework.selectedExpansionModelRepresentsWorldAt model world
  theoryClaim := framework.theoryAcceptsSharedClaimAt
  physicalClaim := framework.worldRealizesSharedClaimAt

/--
Raw paper-local contracts realizing the Friedmann source token. The final
conjunct is deliberately the source-anchored reconstruction bridge: the 1922
paper supplies increasing homogeneous curvature radius but does not use the
later expansion-of-space terminology.
-/
def FriedmannHomogeneousExpansionDerivationObtains
    (framework : CurvatureWorldFramework T) :
    FriedmannHomogeneousExpansionDerivation → Prop
  | .nonstationaryRootAndMonotoneWorldWithReconstructedExpansion =>
      framework.RelativisticCurvatureSetup ∧
        framework.StationaryNonstationarySplitCalculation ∧
          framework.NonstationaryMassSetup ∧
            framework.NonstationaryReductionCalculation ∧
              framework.RootClassificationCalculation ∧
                framework.MonotoneWorldCalculation ∧
                  framework.ReconstructedExpansionInterpretationCalculation

/--
Friedmann's raw source inputs make the shared route applicable without
consuming a terminal paper-local or shared expansion result.
-/
theorem friedmann_source_inputs_make_shared_homogeneous_expansion_route_applicable
    (framework : CurvatureWorldFramework T)
    (setup : framework.RelativisticCurvatureSetup)
    (splitCalculation : framework.StationaryNonstationarySplitCalculation)
    (massSetup : framework.NonstationaryMassSetup)
    (reductionCalculation : framework.NonstationaryReductionCalculation)
    (rootCalculation : framework.RootClassificationCalculation)
    (monotoneCalculation : framework.MonotoneWorldCalculation)
    (interpretation :
      framework.ReconstructedExpansionInterpretationCalculation) :
    framework.toHomogeneousCosmicExpansionContext
      |>.HomogeneousCosmicExpansionRouteApplicableAt
        framework.sharedExpansionModel := by
  have split :=
    framework.mixed_equations_split_stationary_and_nonstationary_branches
      setup splitCalculation
  have reduction :=
    framework.nonstationary_field_equations_reduce_to_radius_evolution
      split massSetup reductionCalculation
        (framework.nonstationary_calculation_retains_equations_four_through_six
          split massSetup reductionCalculation)
  have roots :=
    framework.root_analysis_classifies_parameter_and_turning_radius_regimes
      reduction rootCalculation
  have monotoneOutputs := monotoneCalculation roots
  rcases setup with
    ⟨_valid, equations, incoherent, relativeRest, homogeneous,
      _variableRadius, earlierScale, laterScale, ordered,
      _orthogonal, _calculationChoice⟩
  rcases reduction with
    ⟨_split, _massSetup, _lapse, _reduced, evolution,
      _equationsFourThroughSix, _densityLaw, _massRelation,
      _positiveParameter, _reductionCalculation⟩
  rcases monotoneOutputs with
    ⟨_firstKind, _secondKind, _distinct, _firstOrigin,
      _firstDuration, _firstTrend, _firstDivergence, _secondOrigin,
      _secondDuration, selectedRadiusHistory, increase⟩
  let shared := framework.toHomogeneousCosmicExpansionContext
  let model := framework.sharedExpansionModel
  have sharedSetup : shared.HomogeneousExpansionSetupAt model :=
    ⟨homogeneous, ⟨incoherent, relativeRest⟩, equations,
      earlierScale, laterScale, ordered⟩
  have evolutionCalculation : shared.RadiusEvolutionCalculationAt model := by
    intro _
    exact evolution
  have branchCalculation : shared.IncreasingBranchCalculationAt model := by
    intro _ _
    exact ⟨selectedRadiusHistory, increase⟩
  have interpretationCalculation : shared.ExpansionInterpretationAt model := by
    intro _ _ _
    exact interpretation selectedRadiusHistory increase
  exact
    shared.setup_calculations_and_interpretation_make_route_applicable
      framework.homogeneous_expansion_model_retains_paper_semantics
        sharedSetup evolutionCalculation branchCalculation
          interpretationCalculation

/--
Friedmann, original journal pp. 377-385: the variable-radius setup, branch
split, nonstationary field-equation reduction, root classification, and
monotone-world calculation directly realize the shared structural expansion
explanation. The final physical interpretation remains the separate
source-anchored reconstruction from increasing homogeneous curvature radius;
no terminal paper-local or shared expansion result is assumed.
-/
theorem friedmann_source_inputs_realize_structural_homogeneous_expansion_explanation
    (framework : CurvatureWorldFramework T)
    (setup : framework.RelativisticCurvatureSetup)
    (splitCalculation : framework.StationaryNonstationarySplitCalculation)
    (massSetup : framework.NonstationaryMassSetup)
    (reductionCalculation : framework.NonstationaryReductionCalculation)
    (rootCalculation : framework.RootClassificationCalculation)
    (monotoneCalculation : framework.MonotoneWorldCalculation)
    (interpretation :
      framework.ReconstructedExpansionInterpretationCalculation) :
    framework.toHomogeneousCosmicExpansionContext
      |>.RouteStructuralHomogeneousExpansionExplanationAt
        framework.sharedExpansionModel := by
  exact
    framework.toHomogeneousCosmicExpansionContext
      |>.applicable_route_realizes_structural_homogeneous_expansion_explanation
        (framework
          |>.friedmann_source_inputs_make_shared_homogeneous_expansion_route_applicable
            setup splitCalculation massSetup reductionCalculation rootCalculation
              monotoneCalculation interpretation)

/--
Friedmann's raw route realizes a source-sensitive explanation whose token
records that the expansion interpretation is reconstructed rather than
wording attributed to the original paper.
-/
theorem
    friedmann_source_inputs_realize_source_structural_homogeneous_expansion_explanation
    (framework : CurvatureWorldFramework T)
    (setup : framework.RelativisticCurvatureSetup)
    (splitCalculation : framework.StationaryNonstationarySplitCalculation)
    (massSetup : framework.NonstationaryMassSetup)
    (reductionCalculation : framework.NonstationaryReductionCalculation)
    (rootCalculation : framework.RootClassificationCalculation)
    (monotoneCalculation : framework.MonotoneWorldCalculation)
    (interpretation :
      framework.ReconstructedExpansionInterpretationCalculation) :
    framework.toHomogeneousCosmicExpansionContext
      |>.SourceStructuralHomogeneousExpansionExplanationAt
        framework.sharedExpansionModel
          .nonstationaryRootAndMonotoneWorldWithReconstructedExpansion
            framework.FriedmannHomogeneousExpansionDerivationObtains := by
  have route :=
    framework
      |>.friedmann_source_inputs_make_shared_homogeneous_expansion_route_applicable
        setup splitCalculation massSetup reductionCalculation rootCalculation
          monotoneCalculation interpretation
  exact
    framework.toHomogeneousCosmicExpansionContext
      |>.source_derivation_and_applicable_route_realize_structural_homogeneous_expansion_explanation
        .nonstationaryRootAndMonotoneWorldWithReconstructedExpansion
          framework.FriedmannHomogeneousExpansionDerivationObtains
            ⟨setup, splitCalculation, massSetup, reductionCalculation,
              rootCalculation, monotoneCalculation, interpretation⟩ route

/--
Friedmann's selected monotone-world calculation supplies the shared route in
source order. The adapter retains the paper's reconstructed expansion bridge
and does not consume a shared established-expansion result.
-/
theorem friedmann_monotone_world_makes_shared_homogeneous_expansion_route_applicable
    (framework : CurvatureWorldFramework T)
    (result : framework.EstablishedMonotoneWorldAssessment) :
    framework.toHomogeneousCosmicExpansionContext
      |>.HomogeneousCosmicExpansionRouteApplicableAt
        framework.sharedExpansionModel := by
  rcases result with
    ⟨roots, _firstKind, _secondKind, _firstSecondDistinct,
      _firstOrigin, _firstDuration, _firstTrend, _firstDivergence,
      _secondOrigin, _secondDuration, selectedRadiusHistory, increase,
      _monotoneCalculation, interpretationBridge⟩
  rcases roots with
    ⟨reduction, _rootStructure, _critical, _negativeRoot,
      _twoRoots, _noRoots, _lowerTrend, _upperTrend, _betweenForbidden,
      _negativeForbidden, _orientation, _rootCalculation⟩
  rcases reduction with
    ⟨split, _massSetup, _lapse, _reduced, evolution,
      _equationsFourThroughSix, _densityLaw, _massRelation,
      _positiveMass, _nonstationaryCalculation⟩
  rcases split with
    ⟨setup, _mixedSplit, _stationaryBranch, _nonstationaryBranch,
      _splitCalculation⟩
  rcases setup with
    ⟨_valid, equations, incoherent, relativeRest, homogeneous,
      _variableRadius, earlierScale, laterScale, ordered,
      _orthogonal, _calculationChoice⟩
  exact
    ⟨framework.homogeneous_expansion_model_retains_paper_semantics,
      ⟨homogeneous, ⟨incoherent, relativeRest⟩, equations,
        earlierScale, laterScale, ordered⟩,
      (fun _setup => evolution),
      (fun _setup _evolution => ⟨selectedRadiusHistory, increase⟩),
      (fun _setup _history _increase =>
        interpretationBridge selectedRadiusHistory increase)⟩

/--
The field-equation reduction, monotone branch, and reconstructed physical
interpretation structurally explain Friedmann's selected expanding history.
No cause of expansion or uniqueness of cosmological evolution is inferred.
-/
theorem friedmann_monotone_world_realizes_structural_homogeneous_expansion_explanation
    (framework : CurvatureWorldFramework T)
    (result : framework.EstablishedMonotoneWorldAssessment) :
    framework.toHomogeneousCosmicExpansionContext
      |>.RouteStructuralHomogeneousExpansionExplanationAt
        framework.sharedExpansionModel :=
  framework.toHomogeneousCosmicExpansionContext
    |>.applicable_route_realizes_structural_homogeneous_expansion_explanation
      (framework
        |>.friedmann_monotone_world_makes_shared_homogeneous_expansion_route_applicable
          result)

theorem friedmann_monotone_world_realizes_shared_homogeneous_expansion
    (framework : CurvatureWorldFramework T)
    (result : framework.EstablishedMonotoneWorldAssessment) :
    framework.toHomogeneousCosmicExpansionContext
      |>.EstablishedHomogeneousCosmicExpansionAt
        framework.sharedExpansionModel :=
  framework.toHomogeneousCosmicExpansionContext
    |>.applicable_route_establishes_homogeneous_cosmic_expansion
      (framework
        |>.friedmann_monotone_world_makes_shared_homogeneous_expansion_route_applicable
          result)

theorem friedmann_monotone_world_exhibits_nonvacuous_shared_homogeneous_expansion
    (framework : CurvatureWorldFramework T)
    (result : framework.EstablishedMonotoneWorldAssessment) :
    framework.sharedExpansionModel
      |>.NonvacuousHomogeneousCosmicExpansionAt :=
  (framework
    |>.friedmann_monotone_world_realizes_shared_homogeneous_expansion
      result).2

/--
Friedmann's selected monotone radius history realizes one neutral forward
evolution.  The theorem does not assert uniqueness of the cosmological
continuation.
-/
theorem friedmann_monotone_world_exhibits_selected_forward_radius_evolution
    (framework : CurvatureWorldFramework T)
    (result : framework.EstablishedMonotoneWorldAssessment) :
    framework.sharedExpansionModel.toRadiusHistoryDynamics.HasForwardEvolutionAt
      (framework.sharedExpansionModel.earlierTime,
        framework.sharedExpansionModel.laterTime)
      framework.sharedExpansionModel.earlierRadius :=
  framework.toHomogeneousCosmicExpansionContext
    |>.established_expansion_exhibits_selected_forward_radius_evolution
      (framework
        |>.friedmann_monotone_world_realizes_shared_homogeneous_expansion
          result)

theorem shared_expansion_establishes_theory_model_grounding
    (framework : CurvatureWorldFramework T)
    (setup : framework.RelativisticCurvatureSetup)
    (theoryUse :
      framework.theoryUsesSelectedExpansionModelAt
        .relativisticVariableCurvature framework.sharedExpansionModel)
    (worldRepresentation :
      framework.selectedExpansionModelRepresentsWorldAt
        framework.sharedExpansionModel .selectedCosmos)
    (theoryTransfer :
      ∀ claim,
        (framework.toHomogeneousCosmicExpansionContext
          |>.ClaimHoldsAt framework.sharedExpansionModel claim) →
          framework.theoryAcceptsSharedClaimAt
            .relativisticVariableCurvature
              framework.sharedExpansionModel claim)
    (worldTransfer :
      ∀ claim,
        (framework.toHomogeneousCosmicExpansionContext
          |>.ClaimHoldsAt framework.sharedExpansionModel claim) →
          framework.worldRealizesSharedClaimAt
            .selectedCosmos framework.sharedExpansionModel claim) :
    framework.toHomogeneousCosmicExpansionContext
      |>.TheoryModelGroundingAt
        framework.toHomogeneousCosmicExpansionInterpretation
          .relativisticVariableCurvature .selectedCosmos
            framework.sharedExpansionModel := by
  exact
    framework.toHomogeneousCosmicExpansionContext
      |>.theory_model_inputs_establish_grounding
        framework.toHomogeneousCosmicExpansionInterpretation
        .relativisticVariableCurvature .selectedCosmos
        framework.sharedExpansionModel
        (framework
          |>.relativistic_curvature_setup_realizes_selected_shared_setup
            setup)
        ⟨rfl, theoryUse⟩ ⟨rfl, worldRepresentation⟩
        theoryTransfer worldTransfer

theorem local_result_establishes_grounded_shared_expansion
    (framework : CurvatureWorldFramework T)
    (result : framework.EstablishedMonotoneWorldAssessment)
    (theoryUse :
      framework.theoryUsesSelectedExpansionModelAt
        .relativisticVariableCurvature framework.sharedExpansionModel)
    (worldRepresentation :
      framework.selectedExpansionModelRepresentsWorldAt
        framework.sharedExpansionModel .selectedCosmos)
    (theoryTransfer :
      ∀ claim,
        (framework.toHomogeneousCosmicExpansionContext
          |>.ClaimHoldsAt framework.sharedExpansionModel claim) →
          framework.theoryAcceptsSharedClaimAt
            .relativisticVariableCurvature
              framework.sharedExpansionModel claim)
    (worldTransfer :
      ∀ claim,
        (framework.toHomogeneousCosmicExpansionContext
          |>.ClaimHoldsAt framework.sharedExpansionModel claim) →
          framework.worldRealizesSharedClaimAt
            .selectedCosmos framework.sharedExpansionModel claim) :
    framework.toHomogeneousCosmicExpansionContext
      |>.TheoryModelGroundedHomogeneousCosmicExpansionAt
        framework.toHomogeneousCosmicExpansionInterpretation
          .relativisticVariableCurvature .selectedCosmos
            framework.sharedExpansionModel := by
  have established :=
    framework
      |>.friedmann_monotone_world_realizes_shared_homogeneous_expansion
        result
  have setup : framework.RelativisticCurvatureSetup :=
    result.1.1.1.1
  exact
    framework.toHomogeneousCosmicExpansionContext
      |>.established_expansion_and_grounding_establish_grounded_result
        framework.toHomogeneousCosmicExpansionInterpretation
          established
            (framework
              |>.shared_expansion_establishes_theory_model_grounding
                setup theoryUse worldRepresentation
                  theoryTransfer worldTransfer)

theorem grounded_friedmann_expansion_transfers_every_shared_claim
    (framework : CurvatureWorldFramework T)
    (grounded :
      framework.toHomogeneousCosmicExpansionContext
        |>.TheoryModelGroundedHomogeneousCosmicExpansionAt
          framework.toHomogeneousCosmicExpansionInterpretation
            .relativisticVariableCurvature .selectedCosmos
              framework.sharedExpansionModel) :
    ∀ claim,
      (framework.toHomogeneousCosmicExpansionContext
        |>.toTheoryModelContext
          framework.toHomogeneousCosmicExpansionInterpretation
        |>.theoryEntails
          (HomogeneousCosmicExpansionContext.expansionTheoryAt
            FriedmannTheory.relativisticVariableCurvature
              framework.sharedExpansionModel)
          claim ()) ∧
        (framework.toHomogeneousCosmicExpansionContext
          |>.toTheoryModelContext
            framework.toHomogeneousCosmicExpansionInterpretation
          |>.trueIn
            (HomogeneousCosmicExpansionContext.expansionWorldAt
              FriedmannWorld.selectedCosmos
                framework.sharedExpansionModel)
            claim ()) :=
  framework.toHomogeneousCosmicExpansionContext
    |>.grounded_expansion_transfers_every_claim_to_theory_and_world
      grounded

theorem orthogonal_time_choice_is_calculational_not_physical
    (framework : CurvatureWorldFramework T)
    (scope : framework.EpistemicScope) :
    framework.orthogonalityChosenForCalculationAt
        framework.geometry framework.cosmos framework.regime ∧
      ¬framework.orthogonalityPhysicallyOrPhilosophicallyJustifiedAt
        framework.geometry framework.cosmos framework.regime :=
  ⟨scope.1, scope.2.1⟩

theorem illustrative_period_is_not_an_empirical_determination
    (framework : CurvatureWorldFramework T)
    (scope : framework.EpistemicScope) :
    framework.illustrativeWorldPeriodEstimateAt
        framework.cosmos framework.regime ∧
      ¬framework.worldPeriodEmpiricallyEstablishedAt
        framework.cosmos framework.regime :=
  ⟨scope.2.2.2.2.2.2.2.1, scope.2.2.2.2.2.2.2.2⟩

theorem epistemic_scope_retains_tentative_guidance_and_illustrative_choice
    (framework : CurvatureWorldFramework T)
    (scope : framework.EpistemicScope) :
    framework.causalityAndCentrifugalQuestionsMayInformWorldChoiceAt
        framework.cosmos framework.regime ∧
      framework.electrodynamicConsiderationsMayDetermineParameterAt
          framework.cosmologicalParameter framework.cosmos
            framework.regime ∧
        framework.illustrativeParameterChoiceAt
          framework.zeroCosmologicalParameter framework.illustrativeMass
            framework.cosmos framework.regime :=
  ⟨scope.2.2.2.2.1, scope.2.2.2.2.2.1,
    scope.2.2.2.2.2.2.1⟩

end CurvatureWorldFramework

namespace Countermodels

noncomputable section

/-- A reduced, value-bearing readout of the distinctions used in Friedmann's
original pp. 381-386. The calculation and interpretation residuals make the
directional countermodels independent of proposition or status truth tables. -/
structure ReducedFriedmannCurvatureReadout where
  lightSpeedValue : Real
  gravitationalCouplingValue : Real
  totalMassValue : Real
  massIntegrationParameterValue : Real
  cosmologicalParameterValue : Real
  radiusValue : Real
  radiusFirstDerivativeValue : Real
  radiusSecondDerivativeValue : Real
  matterDensityValue : Real
  equationFourResidualValue : Real
  equationFiveResidualValue : Real
  equationSixResidualValue : Real
  stationaryRadiusRateValue : Real
  nonstationaryRadiusRateValue : Real
  branchSplitResidualValue : Real
  einsteinMatterDensityValue : Real
  deSitterMatterDensityValue : Real
  stationaryClassificationResidualValue : Real
  rootMassParameterValue : Real
  rootCosmologicalParameterValue : Real
  criticalCosmologicalParameterValue : Real
  lowerPositiveTurningRadiusValue : Real
  upperPositiveTurningRadiusValue : Real
  betweenRootRadiusValue : Real
  rootClassificationResidualValue : Real
  firstKindCreationRadiusValue : Real
  secondKindCreationRadiusValue : Real
  firstKindCreationDurationValue : Real
  secondKindCreationDurationValue : Real
  worldPeriodValue : Real
  smallParameterPeriodApproximationValue : Real
  periodCalculationResidualValue : Real
  integerPeriodMultipleValue : Nat
  eventTimeSeparationValue : Real
  sameSpatialCoordinateResidualValue : Real
  periodIdentificationResidualValue : Real
  finiteWorldExistenceDurationValue : Real
  finiteWorldExistenceResidualValue : Real
  unboundedTimeDirectionCountValue : Nat
  unboundedTimeResidualValue : Real
  initialCurvatureValue : Real
  curvatureAfterOnePeriodValue : Real
  curvatureRecurrenceResidualValue : Real
  periodIdentificationEvidenceCountValue : Nat
  unboundedTimeEvidenceCountValue : Nat
  illustrativeCosmologicalParameterValue : Real
  illustrativeMassInSolarUnitsValue : Real
  illustrativePeriodInYearsValue : Real
  illustrativePeriodOrderResidualValue : Real
  actualWorldCandidateCountValue : Nat
  actualWorldDeterminationResidualValue : Real

def ReducedFriedmannCurvatureReadout.HasRadiusDensityReductionAt
    (readout : ReducedFriedmannCurvatureReadout) : Prop :=
  0 < readout.lightSpeedValue ∧
    0 < readout.gravitationalCouplingValue ∧
      0 < readout.radiusValue ∧
        readout.radiusFirstDerivativeValue ^ 2 / readout.radiusValue ^ 2 +
              2 * readout.radiusValue * readout.radiusSecondDerivativeValue /
                  readout.radiusValue ^ 2 +
                readout.lightSpeedValue ^ 2 / readout.radiusValue ^ 2 -
                  readout.cosmologicalParameterValue =
            readout.equationFourResidualValue ∧
          readout.equationFourResidualValue = 0 ∧
            3 * readout.radiusFirstDerivativeValue ^ 2 /
                  readout.radiusValue ^ 2 +
                3 * readout.lightSpeedValue ^ 2 / readout.radiusValue ^ 2 -
                  readout.cosmologicalParameterValue =
              readout.gravitationalCouplingValue *
                    readout.lightSpeedValue ^ 2 * readout.matterDensityValue +
                  readout.equationFiveResidualValue ∧
              readout.equationFiveResidualValue = 0

def ReducedFriedmannCurvatureReadout.HasEquationSixAt
    (readout : ReducedFriedmannCurvatureReadout) : Prop :=
  (1 / readout.lightSpeedValue ^ 2) *
        readout.radiusFirstDerivativeValue ^ 2 =
      CurvatureWorldFramework.equationSixRadiusEvolutionRightHandSideValue
          readout.massIntegrationParameterValue readout.radiusValue
            readout.cosmologicalParameterValue readout.lightSpeedValue +
        readout.equationSixResidualValue ∧
    readout.equationSixResidualValue = 0

def ReducedFriedmannCurvatureReadout.HasPositiveTotalMassAt
    (readout : ReducedFriedmannCurvatureReadout) : Prop :=
  0 < readout.gravitationalCouplingValue ∧ 0 < readout.totalMassValue

def ReducedFriedmannCurvatureReadout.HasEquationNineAt
    (readout : ReducedFriedmannCurvatureReadout) : Prop :=
  readout.massIntegrationParameterValue =
    readout.gravitationalCouplingValue * readout.totalMassValue /
      (6 * Real.pi ^ 2)

def ReducedFriedmannCurvatureReadout.HasBranchSplitAt
    (readout : ReducedFriedmannCurvatureReadout) : Prop :=
  readout.stationaryRadiusRateValue = 0 ∧
    readout.nonstationaryRadiusRateValue ≠ 0 ∧
      readout.branchSplitResidualValue = 0

def ReducedFriedmannCurvatureReadout.HasStationaryClassificationAt
    (readout : ReducedFriedmannCurvatureReadout) : Prop :=
  0 < readout.einsteinMatterDensityValue ∧
    readout.deSitterMatterDensityValue = 0 ∧
      readout.stationaryClassificationResidualValue = 0

def ReducedFriedmannCurvatureReadout.HasNonstationaryReductionAt
    (readout : ReducedFriedmannCurvatureReadout) : Prop :=
  readout.HasRadiusDensityReductionAt ∧ readout.HasEquationSixAt

def ReducedFriedmannCurvatureReadout.HasTwoPositiveTurningRootsAt
    (readout : ReducedFriedmannCurvatureReadout) : Prop :=
  0 < readout.rootMassParameterValue ∧
    0 < readout.rootCosmologicalParameterValue ∧
      readout.criticalCosmologicalParameterValue =
          4 * readout.lightSpeedValue ^ 2 /
            (9 * readout.rootMassParameterValue ^ 2) ∧
        readout.rootCosmologicalParameterValue <
            readout.criticalCosmologicalParameterValue ∧
          0 < readout.lowerPositiveTurningRadiusValue ∧
            readout.lowerPositiveTurningRadiusValue <
                readout.upperPositiveTurningRadiusValue ∧
              CurvatureWorldFramework.equationSixRadiusEvolutionRightHandSideValue
                    readout.rootMassParameterValue
                      readout.lowerPositiveTurningRadiusValue
                        readout.rootCosmologicalParameterValue
                          readout.lightSpeedValue = 0 ∧
                CurvatureWorldFramework.equationSixRadiusEvolutionRightHandSideValue
                    readout.rootMassParameterValue
                      readout.upperPositiveTurningRadiusValue
                        readout.rootCosmologicalParameterValue
                          readout.lightSpeedValue = 0 ∧
                  readout.rootClassificationResidualValue = 0

def ReducedFriedmannCurvatureReadout.HasAdmissibleBetweenRootRadiusAt
    (readout : ReducedFriedmannCurvatureReadout) : Prop :=
  readout.lowerPositiveTurningRadiusValue < readout.betweenRootRadiusValue ∧
    readout.betweenRootRadiusValue < readout.upperPositiveTurningRadiusValue ∧
      0 ≤ CurvatureWorldFramework.equationSixRadiusEvolutionRightHandSideValue
        readout.rootMassParameterValue readout.betweenRootRadiusValue
          readout.rootCosmologicalParameterValue readout.lightSpeedValue

def ReducedFriedmannCurvatureReadout.HasFirstMonotoneOriginAt
    (readout : ReducedFriedmannCurvatureReadout) : Prop :=
  readout.firstKindCreationRadiusValue = 0 ∧
    0 < readout.firstKindCreationDurationValue

def ReducedFriedmannCurvatureReadout.HasSecondMonotoneOriginAt
    (readout : ReducedFriedmannCurvatureReadout) : Prop :=
  readout.secondKindCreationRadiusValue =
      readout.upperPositiveTurningRadiusValue ∧
    0 < readout.secondKindCreationDurationValue

def ReducedFriedmannCurvatureReadout.HasCalculatedWorldPeriodAt
    (readout : ReducedFriedmannCurvatureReadout) : Prop :=
  0 < readout.worldPeriodValue ∧
    readout.smallParameterPeriodApproximationValue =
        Real.pi * readout.massIntegrationParameterValue /
          readout.lightSpeedValue ∧
      readout.worldPeriodValue =
          readout.smallParameterPeriodApproximationValue +
            readout.periodCalculationResidualValue ∧
        readout.periodCalculationResidualValue = 0

def ReducedFriedmannCurvatureReadout.HasPeriodIdentificationAt
    (readout : ReducedFriedmannCurvatureReadout) : Prop :=
  0 < readout.worldPeriodValue ∧
    0 < readout.integerPeriodMultipleValue ∧
      readout.eventTimeSeparationValue =
          (readout.integerPeriodMultipleValue : Real) *
            readout.worldPeriodValue ∧
        readout.sameSpatialCoordinateResidualValue = 0 ∧
          readout.periodIdentificationResidualValue = 0

def ReducedFriedmannCurvatureReadout.HasFiniteWorldExistenceAt
    (readout : ReducedFriedmannCurvatureReadout) : Prop :=
  readout.HasPeriodIdentificationAt ∧
    readout.finiteWorldExistenceDurationValue = readout.worldPeriodValue ∧
      readout.finiteWorldExistenceResidualValue = 0

def ReducedFriedmannCurvatureReadout.HasUnboundedTimeAt
    (readout : ReducedFriedmannCurvatureReadout) : Prop :=
  readout.unboundedTimeDirectionCountValue = 2 ∧
    readout.unboundedTimeResidualValue = 0

def ReducedFriedmannCurvatureReadout.HasGenuineCurvaturePeriodicityAt
    (readout : ReducedFriedmannCurvatureReadout) : Prop :=
  readout.HasUnboundedTimeAt ∧
    0 < readout.worldPeriodValue ∧
      readout.curvatureAfterOnePeriodValue =
          readout.initialCurvatureValue +
            readout.curvatureRecurrenceResidualValue ∧
        readout.curvatureRecurrenceResidualValue = 0

def ReducedFriedmannCurvatureReadout.HasSelectedTemporalReadingAt
    (readout : ReducedFriedmannCurvatureReadout) : Prop :=
  0 < readout.periodIdentificationEvidenceCountValue ∨
    0 < readout.unboundedTimeEvidenceCountValue

def ReducedFriedmannCurvatureReadout.HasIllustrativePeriodAt
    (readout : ReducedFriedmannCurvatureReadout) : Prop :=
  readout.illustrativeCosmologicalParameterValue = 0 ∧
    readout.illustrativeMassInSolarUnitsValue = 5 * 10 ^ (21 : Nat) ∧
      readout.illustrativePeriodInYearsValue = 10 ^ (10 : Nat) ∧
        readout.illustrativePeriodOrderResidualValue = 0

def ReducedFriedmannCurvatureReadout.HasActualWorldDeterminationAt
    (readout : ReducedFriedmannCurvatureReadout) : Prop :=
  readout.actualWorldCandidateCountValue = 1 ∧
    readout.actualWorldDeterminationResidualValue = 0

def completeReducedFriedmannCurvatureReadout :
    ReducedFriedmannCurvatureReadout where
  lightSpeedValue := 1
  gravitationalCouplingValue := 1
  totalMassValue := 12 * Real.pi ^ 2
  massIntegrationParameterValue := 2
  cosmologicalParameterValue := 0
  radiusValue := 1
  radiusFirstDerivativeValue := 1
  radiusSecondDerivativeValue := -1
  matterDensityValue := 6
  equationFourResidualValue := 0
  equationFiveResidualValue := 0
  equationSixResidualValue := 0
  stationaryRadiusRateValue := 0
  nonstationaryRadiusRateValue := 1
  branchSplitResidualValue := 0
  einsteinMatterDensityValue := 1
  deSitterMatterDensityValue := 0
  stationaryClassificationResidualValue := 0
  rootMassParameterValue := 6 / 7
  rootCosmologicalParameterValue := 3 / 7
  criticalCosmologicalParameterValue := 49 / 81
  lowerPositiveTurningRadiusValue := 1
  upperPositiveTurningRadiusValue := 2
  betweenRootRadiusValue := 3 / 2
  rootClassificationResidualValue := 0
  firstKindCreationRadiusValue := 0
  secondKindCreationRadiusValue := 2
  firstKindCreationDurationValue := 1
  secondKindCreationDurationValue := 1
  worldPeriodValue := 2 * Real.pi
  smallParameterPeriodApproximationValue := 2 * Real.pi
  periodCalculationResidualValue := 0
  integerPeriodMultipleValue := 2
  eventTimeSeparationValue := 4 * Real.pi
  sameSpatialCoordinateResidualValue := 0
  periodIdentificationResidualValue := 0
  finiteWorldExistenceDurationValue := 2 * Real.pi
  finiteWorldExistenceResidualValue := 0
  unboundedTimeDirectionCountValue := 0
  unboundedTimeResidualValue := 1
  initialCurvatureValue := 1
  curvatureAfterOnePeriodValue := 2
  curvatureRecurrenceResidualValue := 1
  periodIdentificationEvidenceCountValue := 0
  unboundedTimeEvidenceCountValue := 0
  illustrativeCosmologicalParameterValue := 0
  illustrativeMassInSolarUnitsValue := 5 * 10 ^ (21 : Nat)
  illustrativePeriodInYearsValue := 10 ^ (10 : Nat)
  illustrativePeriodOrderResidualValue := 0
  actualWorldCandidateCountValue := 0
  actualWorldDeterminationResidualValue := 1

def radiusDensityReductionWithoutEquationSix :
    ReducedFriedmannCurvatureReadout :=
  { completeReducedFriedmannCurvatureReadout with
    radiusFirstDerivativeValue := 0
    radiusSecondDerivativeValue := -(1 / 2)
    matterDensityValue := 3 }

def positiveMassWithoutEquationNine : ReducedFriedmannCurvatureReadout :=
  { completeReducedFriedmannCurvatureReadout with
    totalMassValue := 1
    massIntegrationParameterValue := 0 }

def branchSplitWithoutStationaryClassification :
    ReducedFriedmannCurvatureReadout :=
  { completeReducedFriedmannCurvatureReadout with
    deSitterMatterDensityValue := 1
    stationaryClassificationResidualValue := 1 }

def nonstationaryReductionWithoutRootClassification :
    ReducedFriedmannCurvatureReadout :=
  { completeReducedFriedmannCurvatureReadout with
    rootClassificationResidualValue := 1 }

def unboundedTimePeriodicCurvatureReadout :
    ReducedFriedmannCurvatureReadout :=
  { completeReducedFriedmannCurvatureReadout with
    periodIdentificationResidualValue := 1
    finiteWorldExistenceResidualValue := 1
    unboundedTimeDirectionCountValue := 2
    unboundedTimeResidualValue := 0
    curvatureAfterOnePeriodValue := 1
    curvatureRecurrenceResidualValue := 0 }

theorem complete_reduced_friedmann_curvature_readout_realizes_source_boundaries :
    ReducedFriedmannCurvatureReadout.HasRadiusDensityReductionAt
        completeReducedFriedmannCurvatureReadout ∧
      ReducedFriedmannCurvatureReadout.HasEquationSixAt
          completeReducedFriedmannCurvatureReadout ∧
        ReducedFriedmannCurvatureReadout.HasPositiveTotalMassAt
            completeReducedFriedmannCurvatureReadout ∧
          ReducedFriedmannCurvatureReadout.HasEquationNineAt
              completeReducedFriedmannCurvatureReadout ∧
            ReducedFriedmannCurvatureReadout.HasBranchSplitAt
                completeReducedFriedmannCurvatureReadout ∧
              ReducedFriedmannCurvatureReadout.HasStationaryClassificationAt
                  completeReducedFriedmannCurvatureReadout ∧
                ReducedFriedmannCurvatureReadout.HasNonstationaryReductionAt
                    completeReducedFriedmannCurvatureReadout ∧
                  ReducedFriedmannCurvatureReadout.HasTwoPositiveTurningRootsAt
                      completeReducedFriedmannCurvatureReadout ∧
                    ReducedFriedmannCurvatureReadout.HasFirstMonotoneOriginAt
                        completeReducedFriedmannCurvatureReadout ∧
                      ReducedFriedmannCurvatureReadout.HasSecondMonotoneOriginAt
                          completeReducedFriedmannCurvatureReadout ∧
                        ReducedFriedmannCurvatureReadout.HasCalculatedWorldPeriodAt
                            completeReducedFriedmannCurvatureReadout ∧
                          ReducedFriedmannCurvatureReadout.HasFiniteWorldExistenceAt
                              completeReducedFriedmannCurvatureReadout ∧
                            ReducedFriedmannCurvatureReadout.HasIllustrativePeriodAt
                              completeReducedFriedmannCurvatureReadout := by
  norm_num [ReducedFriedmannCurvatureReadout.HasRadiusDensityReductionAt,
    ReducedFriedmannCurvatureReadout.HasEquationSixAt,
    ReducedFriedmannCurvatureReadout.HasPositiveTotalMassAt,
    ReducedFriedmannCurvatureReadout.HasEquationNineAt,
    ReducedFriedmannCurvatureReadout.HasBranchSplitAt,
    ReducedFriedmannCurvatureReadout.HasStationaryClassificationAt,
    ReducedFriedmannCurvatureReadout.HasNonstationaryReductionAt,
    ReducedFriedmannCurvatureReadout.HasTwoPositiveTurningRootsAt,
    ReducedFriedmannCurvatureReadout.HasFirstMonotoneOriginAt,
    ReducedFriedmannCurvatureReadout.HasSecondMonotoneOriginAt,
    ReducedFriedmannCurvatureReadout.HasCalculatedWorldPeriodAt,
    ReducedFriedmannCurvatureReadout.HasFiniteWorldExistenceAt,
    ReducedFriedmannCurvatureReadout.HasPeriodIdentificationAt,
    ReducedFriedmannCurvatureReadout.HasIllustrativePeriodAt,
    CurvatureWorldFramework.equationSixRadiusEvolutionRightHandSideValue,
    completeReducedFriedmannCurvatureReadout, Real.pi_pos.ne']
  refine ⟨rfl, sq_pos_of_pos Real.pi_pos, ?_, rfl,
    ⟨Real.pi_pos, by ring⟩, Real.pi_pos, by ring⟩
  field_simp [Real.pi_pos.ne']
  norm_num

theorem named_nonstationary_reduction_does_not_supply_equation_six_formula :
    ReducedFriedmannCurvatureReadout.HasRadiusDensityReductionAt
        radiusDensityReductionWithoutEquationSix ∧
      ¬ReducedFriedmannCurvatureReadout.HasEquationSixAt
        radiusDensityReductionWithoutEquationSix := by
  norm_num [ReducedFriedmannCurvatureReadout.HasRadiusDensityReductionAt,
    ReducedFriedmannCurvatureReadout.HasEquationSixAt,
    CurvatureWorldFramework.equationSixRadiusEvolutionRightHandSideValue,
    radiusDensityReductionWithoutEquationSix,
    completeReducedFriedmannCurvatureReadout]
  exact (by norm_num : (0 : Real) ≠ 1)

theorem positive_total_mass_does_not_supply_equation_nine :
    ReducedFriedmannCurvatureReadout.HasPositiveTotalMassAt
        positiveMassWithoutEquationNine ∧
      ¬ReducedFriedmannCurvatureReadout.HasEquationNineAt
        positiveMassWithoutEquationNine := by
  constructor
  · norm_num [ReducedFriedmannCurvatureReadout.HasPositiveTotalMassAt,
      positiveMassWithoutEquationNine,
      completeReducedFriedmannCurvatureReadout]
  · intro relation
    have nonzero : (0 : Real) < 1 / (6 * Real.pi ^ 2) :=
      div_pos (by norm_num) (mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos))
    norm_num [ReducedFriedmannCurvatureReadout.HasEquationNineAt,
      positiveMassWithoutEquationNine,
      completeReducedFriedmannCurvatureReadout] at relation

theorem a_branch_split_does_not_supply_stationary_classification :
    ReducedFriedmannCurvatureReadout.HasBranchSplitAt
        branchSplitWithoutStationaryClassification ∧
      ¬ReducedFriedmannCurvatureReadout.HasStationaryClassificationAt
        branchSplitWithoutStationaryClassification := by
  norm_num [ReducedFriedmannCurvatureReadout.HasBranchSplitAt,
    ReducedFriedmannCurvatureReadout.HasStationaryClassificationAt,
    branchSplitWithoutStationaryClassification,
    completeReducedFriedmannCurvatureReadout]

theorem a_nonstationary_reduction_does_not_supply_root_classification :
    ReducedFriedmannCurvatureReadout.HasNonstationaryReductionAt
        nonstationaryReductionWithoutRootClassification ∧
      ¬ReducedFriedmannCurvatureReadout.HasTwoPositiveTurningRootsAt
        nonstationaryReductionWithoutRootClassification := by
  norm_num [ReducedFriedmannCurvatureReadout.HasNonstationaryReductionAt,
    ReducedFriedmannCurvatureReadout.HasRadiusDensityReductionAt,
    ReducedFriedmannCurvatureReadout.HasEquationSixAt,
    ReducedFriedmannCurvatureReadout.HasTwoPositiveTurningRootsAt,
    CurvatureWorldFramework.equationSixRadiusEvolutionRightHandSideValue,
    nonstationaryReductionWithoutRootClassification,
    completeReducedFriedmannCurvatureReadout]
  rfl

theorem two_positive_roots_do_not_make_the_between_root_radius_admissible :
    ReducedFriedmannCurvatureReadout.HasTwoPositiveTurningRootsAt
        completeReducedFriedmannCurvatureReadout ∧
      ¬ReducedFriedmannCurvatureReadout.HasAdmissibleBetweenRootRadiusAt
        completeReducedFriedmannCurvatureReadout := by
  norm_num [ReducedFriedmannCurvatureReadout.HasTwoPositiveTurningRootsAt,
    ReducedFriedmannCurvatureReadout.HasAdmissibleBetweenRootRadiusAt,
    CurvatureWorldFramework.equationSixRadiusEvolutionRightHandSideValue,
    completeReducedFriedmannCurvatureReadout]

theorem first_and_second_monotone_worlds_have_distinct_creation_origins :
    ReducedFriedmannCurvatureReadout.HasFirstMonotoneOriginAt
        completeReducedFriedmannCurvatureReadout ∧
      ReducedFriedmannCurvatureReadout.HasSecondMonotoneOriginAt
          completeReducedFriedmannCurvatureReadout ∧
        completeReducedFriedmannCurvatureReadout.firstKindCreationRadiusValue ≠
          completeReducedFriedmannCurvatureReadout.secondKindCreationRadiusValue := by
  norm_num [ReducedFriedmannCurvatureReadout.HasFirstMonotoneOriginAt,
    ReducedFriedmannCurvatureReadout.HasSecondMonotoneOriginAt,
    completeReducedFriedmannCurvatureReadout]

theorem period_identification_does_not_supply_genuine_curvature_periodicity :
    ReducedFriedmannCurvatureReadout.HasFiniteWorldExistenceAt
        completeReducedFriedmannCurvatureReadout ∧
      ¬ReducedFriedmannCurvatureReadout.HasGenuineCurvaturePeriodicityAt
        completeReducedFriedmannCurvatureReadout := by
  norm_num [ReducedFriedmannCurvatureReadout.HasFiniteWorldExistenceAt,
    ReducedFriedmannCurvatureReadout.HasPeriodIdentificationAt,
    ReducedFriedmannCurvatureReadout.HasGenuineCurvaturePeriodicityAt,
    ReducedFriedmannCurvatureReadout.HasUnboundedTimeAt,
    completeReducedFriedmannCurvatureReadout, Real.pi_pos.ne']
  exact ⟨Real.pi_pos, by ring⟩

theorem unbounded_time_periodicity_does_not_supply_finite_world_existence :
    ReducedFriedmannCurvatureReadout.HasGenuineCurvaturePeriodicityAt
        unboundedTimePeriodicCurvatureReadout ∧
      ¬ReducedFriedmannCurvatureReadout.HasFiniteWorldExistenceAt
        unboundedTimePeriodicCurvatureReadout := by
  norm_num [ReducedFriedmannCurvatureReadout.HasGenuineCurvaturePeriodicityAt,
    ReducedFriedmannCurvatureReadout.HasUnboundedTimeAt,
    ReducedFriedmannCurvatureReadout.HasFiniteWorldExistenceAt,
    ReducedFriedmannCurvatureReadout.HasPeriodIdentificationAt,
    unboundedTimePeriodicCurvatureReadout,
    completeReducedFriedmannCurvatureReadout, Real.pi_pos.ne']
  exact Real.pi_pos

theorem a_period_calculation_does_not_select_a_temporal_reading :
    ReducedFriedmannCurvatureReadout.HasCalculatedWorldPeriodAt
        completeReducedFriedmannCurvatureReadout ∧
      ¬ReducedFriedmannCurvatureReadout.HasSelectedTemporalReadingAt
        completeReducedFriedmannCurvatureReadout := by
  norm_num [ReducedFriedmannCurvatureReadout.HasCalculatedWorldPeriodAt,
    ReducedFriedmannCurvatureReadout.HasSelectedTemporalReadingAt,
    completeReducedFriedmannCurvatureReadout, Real.pi_pos.ne']
  exact ⟨Real.pi_pos, by ring⟩

theorem an_illustrative_period_does_not_determine_the_actual_world :
    ReducedFriedmannCurvatureReadout.HasIllustrativePeriodAt
        completeReducedFriedmannCurvatureReadout ∧
      ¬ReducedFriedmannCurvatureReadout.HasActualWorldDeterminationAt
        completeReducedFriedmannCurvatureReadout := by
  norm_num [ReducedFriedmannCurvatureReadout.HasIllustrativePeriodAt,
    ReducedFriedmannCurvatureReadout.HasActualWorldDeterminationAt,
    completeReducedFriedmannCurvatureReadout]

end

end Countermodels

namespace ActualDynamicsControls

open PhysicsLogic.Framework
open CurvatureWorldFramework

noncomputable section

/-- A candidate stalled at the dust first integral's turning radius.
It is deliberately not asserted to solve the spatial field equation. -/
def stalledDustHistory : HomogeneousFluidHistory where
  radius := fun _ => 1
  density := fun _ => 3
  pressure := fun _ => 0
  curvatureSpeed := 1
  coupling := 1
  cosmologicalTerm := 0

def RetainsRegularUnitMassDustConstraint
    (history : HomogeneousFluidHistory) : Prop :=
  history.PhysicalConstants ∧
    ∀ time,
      history.RegularAt time ∧ history.ConstraintAt time ∧
        history.EnergyConservationAt time ∧ history.pressure time = 0 ∧
          history.coupling * history.density time * history.radius time ^ 3 =
            3 * history.curvatureSpeed ^ 2 ∧
          (1 / history.curvatureSpeed ^ 2) * history.rate time ^ 2 =
            equationSixRadiusEvolutionRightHandSideValue
              1 (history.radius time) history.cosmologicalTerm history.curvatureSpeed

theorem regular_dust_constraint_and_conservation_do_not_supply_acceleration :
    RetainsRegularUnitMassDustConstraint stalledDustHistory ∧
      ¬stalledDustHistory.PressureEquationAt 0 := by
  norm_num [RetainsRegularUnitMassDustConstraint, stalledDustHistory,
    HomogeneousFluidHistory.PhysicalConstants, HomogeneousFluidHistory.RegularAt,
    HomogeneousFluidHistory.ConstraintAt, HomogeneousFluidHistory.constraintResidual,
    HomogeneousFluidHistory.PressureEquationAt, HomogeneousFluidHistory.pressureResidual,
    HomogeneousFluidHistory.EnergyConservationAt, HomogeneousFluidHistory.energyResidual,
    HomogeneousFluidHistory.rate, HomogeneousFluidHistory.acceleration,
    equationSixRadiusEvolutionRightHandSideValue]

theorem the_stalled_countermodel_satisfies_the_constraint_in_a_neighborhood :
    stalledDustHistory.ConstraintHoldsNear 0 :=
  Filter.Eventually.of_forall
    (fun time => (regular_dust_constraint_and_conservation_do_not_supply_acceleration.1.2 time).2.1)

/-- The genuine Einstein dust solution is a different constant history:
the cosmological term and matter density must also satisfy equation (4). -/
def einsteinDustHistory : HomogeneousFluidHistory where
  radius := fun _ => 1
  density := fun _ => 2
  pressure := fun _ => 0
  curvatureSpeed := 1
  coupling := 1
  cosmologicalTerm := 1

theorem einstein_dust_history_is_an_actual_field_equation_solution (time : Real) :
    einsteinDustHistory.NonvacuousHomogeneousFluidEvolutionAt time := by
  norm_num [HomogeneousFluidHistory.NonvacuousHomogeneousFluidEvolutionAt,
    einsteinDustHistory, HomogeneousFluidHistory.PhysicalConstants,
    HomogeneousFluidHistory.RegularAt, HomogeneousFluidHistory.ConstraintAt,
    HomogeneousFluidHistory.constraintResidual, HomogeneousFluidHistory.PressureEquationAt,
    HomogeneousFluidHistory.pressureResidual, HomogeneousFluidHistory.EnergyConservationAt,
    HomogeneousFluidHistory.energyResidual, HomogeneousFluidHistory.rate,
    HomogeneousFluidHistory.acceleration]

theorem full_field_equations_and_positive_matter_do_not_force_expansion :
    (einsteinDustHistory.NonvacuousHomogeneousFluidEvolutionAt 0 ∧
      0 < einsteinDustHistory.density 0) ∧
        ¬(einsteinDustHistory.radius 0 < einsteinDustHistory.radius 1) := by
  exact ⟨⟨einstein_dust_history_is_an_actual_field_equation_solution 0, by norm_num [einsteinDustHistory]⟩,
    by norm_num [einsteinDustHistory]⟩

end

end ActualDynamicsControls

end PhysicsLogic.Papers.Friedmann1922
