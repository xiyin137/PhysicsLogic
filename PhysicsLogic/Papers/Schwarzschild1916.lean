import PhysicsLogic.Framework.ExactExteriorVacuumMetricSolution
import PhysicsLogic.Framework.VacuumMetricDynamics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Schwarzschild's 1916 Point-Mass Solution

This module parses the logical structure of Schwarzschild's original exterior
point-mass paper. The tensor variation, connection calculation, reduction of
the vacuum equations, integrations, orbital calculation, and numerical
estimates remain explicit proposition-valued hypotheses. Checked Lean
theorems connect their exact outputs.

The paper does not formulate a black-hole or event-horizon interpretation.
Its content is an exact static spherically symmetric vacuum metric, uniqueness
under the stated conditions, comparison with Einstein's approximation,
perihelion recovery, and an exact circular-orbit law.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Schwarzschild1916

universe u

/--
The theory role is the general-relativistic exterior point-mass problem, not
Schwarzschild's selected metric calculation itself.
-/
inductive SchwarzschildVacuumTheory where
  | exteriorPointMass

/-- Schwarzschild's paper-local source of the exact exterior metric. -/
inductive SchwarzschildExteriorMetricDerivation where
  | volumePreservingSphericalIntegrationAndPointSourceContinuity
deriving DecidableEq, Repr

/-- Typed name for Schwarzschild's exact metric plus free-orbit route. -/
inductive SchwarzschildVacuumMetricDynamicsDerivation where
  | volumePreservingSphericalIntegrationAndMetricSelectedOrbit
deriving DecidableEq, Repr

structure SchwarzschildTypes where
  CoordinateSystem : Type u
  CoordinateMap : Type u
  Metric : Type u
  Situation : Type u
  Source : Type u
  Worldline : Type u
  MotionEquation : Type u
  Connection : Type u
  ReducedEquationSystem : Type u
  CoefficientFamily : Type u
  IntegrationConstant : Type u
  OrbitEquation : Type u
  Approximation : Type u
  CircularOrbit : Type u
  FrequencyLaw : Type u
  ForceLaw : Type u

/--
The paper-local data selecting Schwarzschild's integration construction.
It carries coordinates and a coefficient family, never proofs that the
construction succeeds.
-/
structure ExteriorVacuumConstruction (T : SchwarzschildTypes) where
  cartesianCoordinates : T.CoordinateSystem
  polarCoordinates : T.CoordinateSystem
  coordinateMap : T.CoordinateMap
  coefficientFamily : T.CoefficientFamily

def mercuryRadialCorrectionInversePower : Nat := 12

def solarMassLimitingFrequencyPerSecond : Nat := 10000

/--
Typed scalar readout of Schwarzschild's original pp. 195-196 equations
(15)-(18). The source first restricts to an equatorial free orbit, extracts
three first integrals, and then writes the exact orbit equation in
`x = 1 / R`. The readout keeps that source-local route separate from the
later circular-orbit specialization.
-/
structure EquatorialOrbitFormulaReadout
    (Metric Worldline OrbitEquation Situation : Type u) where
  selectedMetric : Metric
  selectedWorldline : Worldline
  selectedOrbitEquation : OrbitEquation
  selectedSituation : Situation
  massParameterValue : Real
  arealRadiusValue : Real
  reciprocalArealRadiusValue : Real
  energyConstantValue : Real
  angularMomentumConstantValue : Real
  timeProperDerivativeValue : Real
  arealRadiusProperDerivativeValue : Real
  azimuthProperDerivativeValue : Real
  reciprocalRadiusAzimuthDerivativeValue : Real

namespace EquatorialOrbitFormulaReadout

variable
  {Metric Worldline OrbitEquation Situation : Type u}

/--
The printed equations use a positive exterior areal radius, nonzero angular
momentum constant, and a nonvanishing `1 - alpha / R` factor. The selected
reciprocal radius is explicitly tied to `1 / R`.
-/
def FormulaDomainAt
    (readout :
      EquatorialOrbitFormulaReadout
        Metric Worldline OrbitEquation Situation) : Prop :=
  0 < readout.massParameterValue /\
    0 < readout.arealRadiusValue /\
      readout.angularMomentumConstantValue ≠ 0 /\
        1 - readout.massParameterValue / readout.arealRadiusValue ≠ 0 /\
          readout.reciprocalArealRadiusValue =
            1 / readout.arealRadiusValue

/--
Original p. 195, equation (15): the normalization first integral in the
equatorial plane.
-/
def EquationFifteenAt
    (readout :
      EquatorialOrbitFormulaReadout
        Metric Worldline OrbitEquation Situation) : Prop :=
  (1 - readout.massParameterValue / readout.arealRadiusValue) *
        readout.timeProperDerivativeValue ^ 2 -
      (1 /
          (1 - readout.massParameterValue / readout.arealRadiusValue)) *
        readout.arealRadiusProperDerivativeValue ^ 2 -
    readout.arealRadiusValue ^ 2 *
        readout.azimuthProperDerivativeValue ^ 2 =
      readout.energyConstantValue

/-- Original p. 195, equation (16): `R^2 dphi/ds = c`. -/
def EquationSixteenAt
    (readout :
      EquatorialOrbitFormulaReadout
        Metric Worldline OrbitEquation Situation) : Prop :=
  readout.arealRadiusValue ^ 2 *
      readout.azimuthProperDerivativeValue =
    readout.angularMomentumConstantValue

/-- Original p. 195, equation (17): `(1 - alpha/R) dt/ds = 1`. -/
def EquationSeventeenAt
    (readout :
      EquatorialOrbitFormulaReadout
        Metric Worldline OrbitEquation Situation) : Prop :=
  (1 - readout.massParameterValue / readout.arealRadiusValue) *
      readout.timeProperDerivativeValue = 1

/--
Original p. 195, equation (18): after writing `x = 1 / R`, the exact orbit
equation contains the relativistic cubic correction `alpha x^3`.
-/
def EquationEighteenAt
    (readout :
      EquatorialOrbitFormulaReadout
        Metric Worldline OrbitEquation Situation) : Prop :=
  readout.reciprocalRadiusAzimuthDerivativeValue ^ 2 =
    (1 - readout.energyConstantValue) /
        readout.angularMomentumConstantValue ^ 2 +
      (readout.energyConstantValue * readout.massParameterValue /
          readout.angularMomentumConstantValue ^ 2) *
        readout.reciprocalArealRadiusValue -
      readout.reciprocalArealRadiusValue ^ 2 +
        readout.massParameterValue *
          readout.reciprocalArealRadiusValue ^ 3

def SourceFormulaAt
    (readout :
      EquatorialOrbitFormulaReadout
        Metric Worldline OrbitEquation Situation) : Prop :=
  readout.FormulaDomainAt /\
    readout.EquationFifteenAt /\
      readout.EquationSixteenAt /\
        readout.EquationSeventeenAt /\
          readout.EquationEighteenAt

/-- The source package retains all four p. 195 equatorial-orbit equations. -/
theorem source_formula_retains_equations_fifteen_through_eighteen
    (readout :
      EquatorialOrbitFormulaReadout
        Metric Worldline OrbitEquation Situation)
    (formula : readout.SourceFormulaAt) :
    readout.EquationFifteenAt /\
      readout.EquationSixteenAt /\
        readout.EquationSeventeenAt /\
          readout.EquationEighteenAt :=
  formula.2

/-- A positive selected areal radius gives a positive reciprocal orbit variable. -/
theorem reciprocal_areal_radius_is_positive
    (readout :
      EquatorialOrbitFormulaReadout
        Metric Worldline OrbitEquation Situation)
    (domain : readout.FormulaDomainAt) :
    0 < readout.reciprocalArealRadiusValue := by
  rw [domain.2.2.2.2]
  exact one_div_pos.mpr domain.2.1

namespace Countermodels

noncomputable def wrongNamedEquatorialOrbit :
    EquatorialOrbitFormulaReadout Unit Unit Unit Unit where
  selectedMetric := ()
  selectedWorldline := ()
  selectedOrbitEquation := ()
  selectedSituation := ()
  massParameterValue := 1
  arealRadiusValue := 2
  reciprocalArealRadiusValue := 1 / 2
  energyConstantValue := 0
  angularMomentumConstantValue := 1
  timeProperDerivativeValue := 0
  arealRadiusProperDerivativeValue := 0
  azimuthProperDerivativeValue := 0
  reciprocalRadiusAzimuthDerivativeValue := 0

def NamedExactOrbitEquationAt
    (readout : EquatorialOrbitFormulaReadout Unit Unit Unit Unit) : Prop :=
  readout.FormulaDomainAt

/--
Naming an exact orbit equation does not supply the three first integrals or
the printed reciprocal-radius equation; this readout falsifies equation (18).
-/
theorem named_exact_orbit_equation_does_not_supply_equations_fifteen_through_eighteen :
    NamedExactOrbitEquationAt wrongNamedEquatorialOrbit /\
      Not wrongNamedEquatorialOrbit.SourceFormulaAt := by
  constructor
  · norm_num [NamedExactOrbitEquationAt, FormulaDomainAt,
      wrongNamedEquatorialOrbit]
  · intro formula
    have equationEighteen := formula.2.2.2.2
    norm_num [EquationEighteenAt, wrongNamedEquatorialOrbit] at equationEighteen

end Countermodels

end EquatorialOrbitFormulaReadout

/--
Paper-local physical data and relations. Every proposition field is indexed by
the physical objects to which it applies; no field stores a proof of a desired
paper conclusion.
-/
structure PointMassFramework (T : SchwarzschildTypes) where
  massParameterValueAt : T.Source → T.Situation → Real
  ordinaryRadialCoordinateValueAt : T.Situation → Real
  arealRadialCoordinateValueAt : T.Metric → T.Situation → Real
  polarAngleValueAt : T.Situation → Real
  timeLineElementCoefficientValueAt : T.Metric → T.Situation → Real
  radialLineElementCoefficientValueAt : T.Metric → T.Situation → Real
  polarLineElementCoefficientValueAt : T.Metric → T.Situation → Real
  azimuthalLineElementCoefficientValueAt : T.Metric → T.Situation → Real

  physicalMetric : T.Metric → Prop
  metricDynamicallyRelevant : T.Metric → Prop
  metricFixedIndependentlyOfSource : T.Metric → Prop
  metricGovernedByFieldEquation :
    T.Metric → T.Situation → Prop
  matterAbsent : T.Situation → Prop
  vacuumFieldEquationSatisfied :
    T.Metric → T.Situation → Prop

  pointMassAtOrigin : T.Source → T.Situation → Prop
  exteriorOfPointMass :
    T.Situation → T.Source → Prop
  staticAt : T.Metric → T.Situation → Prop
  timeSpaceCrossTermsVanishAt :
    T.Metric → T.Situation → Prop
  sphericallySymmetricAt :
    T.Metric → T.Situation → Prop
  asymptoticallyMinkowskianAt :
    T.Metric → T.Situation → Prop
  determinantConditionAt :
    T.Metric → T.CoordinateSystem → T.Situation → Prop

  coordinateMapHasUnitJacobian :
    T.CoordinateMap → Prop
  transformsToPolarVariables :
    T.CoordinateMap →
      T.CoordinateSystem → T.CoordinateSystem → Prop
  preservesVacuumEquationForm :
    T.CoordinateMap → T.Situation → Prop
  polarMetricAnsatzAt :
    T.Metric → T.CoordinateSystem → T.Situation → Prop

  connectionOf : T.Metric → T.Connection
  motionEquationOf : T.Metric → T.MotionEquation
  freeTestWorldlineAt :
    T.Worldline → T.Situation → Prop
  worldlineSatisfiesMotionEquation :
    T.Worldline → T.MotionEquation → T.Situation → Prop
  geodesicVariationCalculatesConnectionAt :
    T.Metric → T.Connection → T.Situation → Prop
  reducedEquationSystemOf :
    T.Metric → T.ReducedEquationSystem
  vacuumEquationsReduceToAt :
    T.Metric → T.ReducedEquationSystem →
      T.CoordinateSystem → T.Situation → Prop
  determinantEquationIncludedIn :
    T.ReducedEquationSystem → T.Situation → Prop

  coefficientFamilySolves :
    T.CoefficientFamily → T.ReducedEquationSystem → Prop
  firstConstantOf :
    T.CoefficientFamily → T.IntegrationConstant
  secondConstantOf :
    T.CoefficientFamily → T.IntegrationConstant
  boundaryConditionFixesScaleAt :
    T.CoefficientFamily → T.Situation → Prop
  continuityLinksConstants :
    T.IntegrationConstant → T.IntegrationConstant → Prop
  continuityPlacesDiscontinuityAtOrigin :
    T.CoefficientFamily → T.Situation → Prop
  metricSelectedFromFamily :
    T.Metric → T.CoefficientFamily → Prop
  exactLineElementObtainedAt :
    T.Metric → T.Situation → Prop
  uniqueAmongAdmissibleMetricsAt :
    T.Metric → T.Situation → Prop

  finiteApproximationSatisfiesProblemAt :
    T.Approximation → T.Situation → Prop
  approximationLeavesConstantsIndependentAt :
    T.Approximation →
      T.IntegrationConstant → T.IntegrationConstant → Prop
  approximationEstablishesUniqueSolutionAt :
    T.Approximation → T.Situation → Prop
  exactContinuityRelationVisibleAt :
    T.Situation → Prop

  threeFirstIntegralsExistAt :
    T.Metric → T.Worldline → T.Situation → Prop
  equatorialOrbitFormulaReadout :
    EquatorialOrbitFormulaReadout
      T.Metric T.Worldline T.OrbitEquation T.Situation
  orbitEquationOf :
    T.Metric → T.Worldline → T.OrbitEquation
  orbitEquationDerivedAt :
    T.OrbitEquation → T.Situation → Prop
  orbitEquationMatchesEinsteinAt :
    T.OrbitEquation → T.Situation → Prop
  mercuryPerihelionAnomalyRecoveredAt :
    T.OrbitEquation → T.Situation → Prop

  exactRadialSubstitutionAppliedAt :
    T.Metric → T.Situation → Prop
  radialDifferenceHasInversePowerAt :
    T.Metric → T.Situation → Nat → Prop
  einsteinApproximationPracticallyAdequateAt :
    T.Approximation → T.Situation → Prop

  circularOrbitAt :
    T.CircularOrbit → T.Metric → T.Situation → Prop
  exactFrequencyLawOf :
    T.Metric → T.CircularOrbit → T.FrequencyLaw
  frequencyLawDerivedAt :
    T.FrequencyLaw → T.Situation → Prop
  frequencyDeviationUnobservableToSolarSurfaceAt :
    T.FrequencyLaw → T.Situation → Prop
  angularFrequencyApproachesFiniteLimitAt :
    T.FrequencyLaw → T.Situation → Prop
  limitingFrequencyPerSecondAt :
    T.FrequencyLaw → T.Situation → Nat → Prop

  analogousMolecularForceLaw :
    T.ForceLaw → T.FrequencyLaw → Prop
  molecularScaleEffectMayBeRelevant :
    T.ForceLaw → Prop

namespace PointMassFramework

variable {T : SchwarzschildTypes}

open PhysicsLogic.Framework

def selectedVacuumMetricDynamicsContext
    (framework : PointMassFramework T)
    (metric : T.Metric) (worldline : T.Worldline)
    (situation : T.Situation) :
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
  freeTestWorldlineAt := framework.freeTestWorldlineAt
  motionEquationOf := framework.motionEquationOf
  worldlineSatisfiesMotionEquation :=
    framework.worldlineSatisfiesMotionEquation

/--
Schwarzschild's named proof-free model retains the exact exterior metric,
situation, selected worldline, and every route-used relation family.
-/
def selectedVacuumMetricDynamicsModel
    (framework : PointMassFramework T)
    (metric : T.Metric) (worldline : T.Worldline)
    (situation : T.Situation) :
    VacuumMetricCalculationModel
      T.Metric T.Situation T.Worldline T.MotionEquation :=
  (framework.selectedVacuumMetricDynamicsContext
    metric worldline situation).modelAt

/-- The named Schwarzschild model has exactly the paper-local semantics. -/
theorem vacuum_metric_model_retains_paper_semantics
    (framework : PointMassFramework T)
    (metric : T.Metric) (worldline : T.Worldline)
    (situation : T.Situation) :
    (framework.selectedVacuumMetricDynamicsContext
      metric worldline situation)
      |>.SelectedVacuumMetricSemanticsAt
        (framework.selectedVacuumMetricDynamicsModel
          metric worldline situation) :=
  rfl

/--
Interpret Schwarzschild's exact metric calculation as a model of the
general-relativistic exterior point-mass theory and of the physical exterior
situation represented by the metric.

The representation bridge retains the point source, exterior domain, exact
line element, and selected free worldline. It does not transfer uniqueness,
spherical symmetry, coordinate construction, the orbit formula, or the
Mercury calculation through the shared framework.

Primary-source anchors: journal pp. 189-194 for the exterior point-mass
problem and exact line element, and p. 195 for the geodesic orbit equation.
-/
def selectedVacuumMetricDynamicsInterpretation
    (framework : PointMassFramework T)
    (source : T.Source) (metric : T.Metric)
    (worldline : T.Worldline) (situation : T.Situation) :
    VacuumMetricDynamicsInterpretation
      SchwarzschildVacuumTheory T.Situation
        T.Metric T.Situation T.Worldline T.MotionEquation where
  theoryUsesMetricModel := fun theory model =>
    theory = .exteriorPointMass ∧
      framework.physicalMetric model.metric ∧
        framework.metricGovernedByFieldEquation
            model.metric model.situation ∧
          framework.freeTestWorldlineAt
            model.worldline model.situation
  metricModelRepresentsWorld := fun model world =>
    world = model.situation ∧
      framework.pointMassAtOrigin source world ∧
        framework.exteriorOfPointMass world source ∧
          framework.exactLineElementObtainedAt model.metric world ∧
            framework.freeTestWorldlineAt model.worldline world
  theoryClaim := fun theory model claim =>
    theory = .exteriorPointMass ∧
      ((framework.selectedVacuumMetricDynamicsContext
          metric worldline situation)
        |>.ClaimHoldsAt model claim)
  physicalClaim := fun world model claim =>
    world = model.situation ∧
      ((framework.selectedVacuumMetricDynamicsContext
          metric worldline situation)
        |>.ClaimHoldsAt model claim)

def PointMassProblemConditions
    (framework : PointMassFramework T)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (cartesianCoordinates : T.CoordinateSystem) : Prop :=
  framework.pointMassAtOrigin source situation ∧
    framework.exteriorOfPointMass situation source ∧
      framework.matterAbsent situation ∧
        framework.staticAt metric situation ∧
          framework.timeSpaceCrossTermsVanishAt metric situation ∧
            framework.sphericallySymmetricAt metric situation ∧
              framework.asymptoticallyMinkowskianAt metric situation ∧
                framework.determinantConditionAt
                  metric cartesianCoordinates situation

def VolumePreservingPolarConstruction
    (framework : PointMassFramework T)
    (coordinateMap : T.CoordinateMap)
    (cartesianCoordinates polarCoordinates : T.CoordinateSystem)
    (metric : T.Metric) (situation : T.Situation) : Prop :=
  framework.coordinateMapHasUnitJacobian coordinateMap ∧
    framework.transformsToPolarVariables
        coordinateMap cartesianCoordinates polarCoordinates ∧
      framework.preservesVacuumEquationForm
          coordinateMap situation ∧
        framework.polarMetricAnsatzAt
          metric polarCoordinates situation

def ReducedFieldEquationCalculation
    (framework : PointMassFramework T)
    (metric : T.Metric) (polarCoordinates : T.CoordinateSystem)
    (situation : T.Situation) : Prop :=
  framework.geodesicVariationCalculatesConnectionAt
      metric (framework.connectionOf metric) situation ∧
    framework.vacuumEquationsReduceToAt
        metric (framework.reducedEquationSystemOf metric)
          polarCoordinates situation ∧
      framework.determinantEquationIncludedIn
        (framework.reducedEquationSystemOf metric) situation

/-! ## Equation-(14) value data -/

/-- Schwarzschild's p. 194 auxiliary areal radius
R = (r^3 + alpha^3)^(1/3) from equation (14). The cube-root notation is
represented by the corresponding real one-third power. -/
noncomputable def equationFourteenArealRadiusValueAt
    (framework : PointMassFramework T)
    (source : T.Source) (situation : T.Situation) : Real :=
  Real.rpow
    (framework.ordinaryRadialCoordinateValueAt situation ^ 3 +
      framework.massParameterValueAt source situation ^ 3)
    (1 / 3 : Real)

/-- The dt^2 coefficient 1 - alpha/R in equation (14), isolated so a
finite countermodel can distinguish the displayed value from a named
line-element label. -/
noncomputable def equationFourteenTimeCoefficientValue
    (massParameter arealRadius : Real) : Real :=
  1 - massParameter / arealRadius

/-- Schwarzschild's exact p. 194 equation (14), recorded as the selected
diagonal line-element coefficients together with its auxiliary areal-radius
substitution:

ds^2 = (1-alpha/R)dt^2 - dR^2/(1-alpha/R)
       - R^2(dtheta^2 + sin^2(theta)dphi^2).

The integration establishing these values remains a paper-local calculation
contract; this proposition keeps its literal output inspectable. -/
def EquationFourteenLineElementFormulaAt
    (framework : PointMassFramework T)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation) : Prop :=
  framework.arealRadialCoordinateValueAt metric situation =
      framework.equationFourteenArealRadiusValueAt source situation /\
    framework.timeLineElementCoefficientValueAt metric situation =
        equationFourteenTimeCoefficientValue
          (framework.massParameterValueAt source situation)
          (framework.arealRadialCoordinateValueAt metric situation) /\
      framework.radialLineElementCoefficientValueAt metric situation =
          -(1 /
            equationFourteenTimeCoefficientValue
              (framework.massParameterValueAt source situation)
              (framework.arealRadialCoordinateValueAt metric situation)) /\
        framework.polarLineElementCoefficientValueAt metric situation =
            -(framework.arealRadialCoordinateValueAt metric situation ^ 2) /\
          framework.azimuthalLineElementCoefficientValueAt metric situation =
            -(framework.arealRadialCoordinateValueAt metric situation ^ 2 *
              Real.sin (framework.polarAngleValueAt situation) ^ 2)

def ExactPointMassSolutionAt
    (framework : PointMassFramework T)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation) : Prop :=
  framework.physicalMetric metric ∧
    framework.metricDynamicallyRelevant metric ∧
      ¬framework.metricFixedIndependentlyOfSource metric ∧
        framework.metricGovernedByFieldEquation metric situation ∧
          framework.pointMassAtOrigin source situation ∧
            framework.exteriorOfPointMass situation source ∧
              framework.matterAbsent situation ∧
                framework.vacuumFieldEquationSatisfied metric situation ∧
                  framework.exactLineElementObtainedAt metric situation ∧
                    framework.EquationFourteenLineElementFormulaAt
                      metric source situation ∧
                      framework.uniqueAmongAdmissibleMetricsAt metric situation

/-- The selected exact point-mass solution retains Schwarzschild's literal
equation (14), not only the named line-element result. -/
theorem exact_point_mass_solution_retains_equation_fourteen_line_element
    (framework : PointMassFramework T)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (solution : framework.ExactPointMassSolutionAt metric source situation) :
    framework.EquationFourteenLineElementFormulaAt
      metric source situation := by
  rcases solution with
    ⟨_physical, _dynamic, _sourceDependent, _governed, _pointMass,
      _exterior, _matterAbsent, _vacuum, _lineElement, formula, _unique⟩
  exact formula

/--
The imported exact integration performs the differential-equation work and
returns precisely the paper's continuity relation, selected metric, vacuum
equation, and uniqueness conclusion.
-/
def ExactIntegrationCalculation
    (framework : PointMassFramework T)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (cartesianCoordinates polarCoordinates : T.CoordinateSystem)
    (coordinateMap : T.CoordinateMap)
    (family : T.CoefficientFamily) : Prop :=
  framework.PointMassProblemConditions
      metric source situation cartesianCoordinates →
    framework.VolumePreservingPolarConstruction
        coordinateMap cartesianCoordinates polarCoordinates
          metric situation →
      framework.ReducedFieldEquationCalculation
          metric polarCoordinates situation →
        framework.coefficientFamilySolves
            family (framework.reducedEquationSystemOf metric) ∧
          framework.boundaryConditionFixesScaleAt family situation ∧
            framework.continuityLinksConstants
                (framework.firstConstantOf family)
                (framework.secondConstantOf family) ∧
              framework.exactContinuityRelationVisibleAt situation ∧
                framework.continuityPlacesDiscontinuityAtOrigin
                    family situation ∧
                  framework.metricSelectedFromFamily metric family ∧
                    framework.ExactPointMassSolutionAt
                      metric source situation

/-- The imported p. 194 integration exposes equation (14)'s value bundle
after the exact problem, coordinate construction, and reduced field equations
are supplied. -/
theorem exact_integration_retains_equation_fourteen_line_element
    (framework : PointMassFramework T)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (cartesianCoordinates polarCoordinates : T.CoordinateSystem)
    (coordinateMap : T.CoordinateMap)
    (family : T.CoefficientFamily)
    (conditions :
      framework.PointMassProblemConditions
        metric source situation cartesianCoordinates)
    (coordinates :
      framework.VolumePreservingPolarConstruction
        coordinateMap cartesianCoordinates polarCoordinates
          metric situation)
    (reduction :
      framework.ReducedFieldEquationCalculation
        metric polarCoordinates situation)
    (integration :
      framework.ExactIntegrationCalculation
        metric source situation cartesianCoordinates
          polarCoordinates coordinateMap family) :
    framework.EquationFourteenLineElementFormulaAt
      metric source situation := by
  rcases integration conditions coordinates reduction with
    ⟨_familySolves, _scale, _linked, _visible, _discontinuity,
      _selected, solution⟩
  exact
    framework.exact_point_mass_solution_retains_equation_fourteen_line_element
      metric source situation solution

theorem boundary_and_continuity_yield_unique_exact_solution
    (framework : PointMassFramework T)
    (metric : T.Metric) (source : T.Source)
    (situation : T.Situation)
    (cartesianCoordinates polarCoordinates : T.CoordinateSystem)
    (coordinateMap : T.CoordinateMap)
    (family : T.CoefficientFamily)
    (conditions :
      framework.PointMassProblemConditions
        metric source situation cartesianCoordinates)
    (coordinates :
      framework.VolumePreservingPolarConstruction
        coordinateMap cartesianCoordinates polarCoordinates
          metric situation)
    (reduction :
      framework.ReducedFieldEquationCalculation
        metric polarCoordinates situation)
    (integration :
      framework.ExactIntegrationCalculation
        metric source situation cartesianCoordinates
          polarCoordinates coordinateMap family) :
    framework.coefficientFamilySolves
        family (framework.reducedEquationSystemOf metric) ∧
      framework.continuityLinksConstants
          (framework.firstConstantOf family)
          (framework.secondConstantOf family) ∧
        framework.exactContinuityRelationVisibleAt situation ∧
          framework.ExactPointMassSolutionAt
            metric source situation := by
  have result := integration conditions coordinates reduction
  exact
    ⟨result.1, result.2.2.1, result.2.2.2.1,
      result.2.2.2.2.2.2⟩

/-! ## Shared exact exterior vacuum-solution component -/

/--
Interpret Schwarzschild's coordinate construction and exact integration in
the narrow shared exterior-vacuum vocabulary. The point source remains the
paper-local boundary object.
-/
def selectedExactExteriorVacuumMetricContext
    (framework : PointMassFramework T)
    (metric : T.Metric) (source : T.Source) (situation : T.Situation)
    (construction : ExteriorVacuumConstruction T) :
    ExactExteriorVacuumMetricContext
      T.Metric T.Situation T.Source (ExteriorVacuumConstruction T) where
  selectedMetric := metric
  selectedSituation := situation
  selectedBoundary := source
  selectedConstruction := construction
  physicalMetric := framework.physicalMetric
  governedByFieldEquation := framework.metricGovernedByFieldEquation
  exteriorVacuumSelectedAt := fun _metric situation source =>
    framework.pointMassAtOrigin source situation ∧
      framework.exteriorOfPointMass situation source ∧
        framework.matterAbsent situation
  constructionSelectedAt := fun construction metric situation =>
    framework.VolumePreservingPolarConstruction
        construction.coordinateMap construction.cartesianCoordinates
          construction.polarCoordinates metric situation
  vacuumEquationCalculatedAt := fun construction metric situation =>
    framework.coefficientFamilySolves
        construction.coefficientFamily
          (framework.reducedEquationSystemOf metric) ∧
      framework.metricSelectedFromFamily
          metric construction.coefficientFamily ∧
        framework.vacuumFieldEquationSatisfied metric situation
  exactMetricExpressionCalculatedAt :=
    framework.exactLineElementObtainedAt
  asymptoticReferenceMatchedAt := framework.asymptoticallyMinkowskianAt
  exteriorRegularityScopeRetainedAt := fun _metric source situation =>
    framework.exteriorOfPointMass situation source ∧
      framework.exactContinuityRelationVisibleAt situation

def selectedExactExteriorVacuumMetricModel
    (framework : PointMassFramework T)
    (metric : T.Metric) (source : T.Source) (situation : T.Situation)
    (construction : ExteriorVacuumConstruction T) :
    ExactExteriorVacuumMetricModel
      T.Metric T.Situation T.Source (ExteriorVacuumConstruction T) :=
  framework.selectedExactExteriorVacuumMetricContext
      metric source situation construction
    |>.selectedModel

theorem exact_exterior_vacuum_metric_model_retains_paper_semantics
    (framework : PointMassFramework T)
    (metric : T.Metric) (source : T.Source) (situation : T.Situation)
    (construction : ExteriorVacuumConstruction T) :
    framework.selectedExactExteriorVacuumMetricContext
        metric source situation construction
      |>.SelectedExteriorSolutionSemanticsAt
        (framework.selectedExactExteriorVacuumMetricModel
          metric source situation construction) :=
  rfl

/--
The paper-local physical and construction premises needed to ground the shared
model before using vacuum satisfaction, the exact line element, asymptotic
matching, or exterior regularity outputs.
-/
def SharedExteriorVacuumGroundingSetup
    (framework : PointMassFramework T)
    (metric : T.Metric) (source : T.Source) (situation : T.Situation)
    (construction : ExteriorVacuumConstruction T) : Prop :=
  framework.physicalMetric metric ∧
    framework.metricGovernedByFieldEquation metric situation ∧
      framework.pointMassAtOrigin source situation ∧
        framework.exteriorOfPointMass situation source ∧
          framework.matterAbsent situation ∧
            framework.VolumePreservingPolarConstruction
              construction.coordinateMap construction.cartesianCoordinates
                construction.polarCoordinates metric situation

theorem paper_setup_realizes_shared_selected_exterior_vacuum_setup
    (framework : PointMassFramework T)
    (metric : T.Metric) (source : T.Source) (situation : T.Situation)
    (construction : ExteriorVacuumConstruction T)
    (groundingSetup :
      framework.SharedExteriorVacuumGroundingSetup
        metric source situation construction) :
    framework.selectedExactExteriorVacuumMetricContext
        metric source situation construction
      |>.SelectedExteriorVacuumSetupAt
        (framework.selectedExactExteriorVacuumMetricModel
          metric source situation construction) := by
  rcases groundingSetup with
    ⟨physical, governed, pointMass, exterior, matterAbsent, coordinates⟩
  exact
    ⟨framework.exact_exterior_vacuum_metric_model_retains_paper_semantics
        metric source situation construction,
      ⟨physical, governed, ⟨pointMass, exterior, matterAbsent⟩, coordinates⟩⟩

/--
The shared model is interpreted as the exterior point-mass theory and the
physical exterior represented by its exact metric. These bridges do not
supply the integration calculation.
-/
def selectedExactExteriorVacuumMetricInterpretation
    (framework : PointMassFramework T)
    (metric : T.Metric) (source : T.Source) (situation : T.Situation)
    (construction : ExteriorVacuumConstruction T) :
    ExactExteriorVacuumMetricInterpretation
      SchwarzschildVacuumTheory T.Situation T.Metric T.Situation T.Source
        (ExteriorVacuumConstruction T) where
  theoryUsesExteriorVacuumMetricModel := fun theory model =>
    theory = .exteriorPointMass ∧
      framework.physicalMetric model.metric ∧
        framework.metricGovernedByFieldEquation
          model.metric model.situation
  exteriorVacuumMetricModelRepresentsWorld := fun model world =>
    world = model.situation ∧
      framework.pointMassAtOrigin model.boundary world ∧
        framework.exteriorOfPointMass world model.boundary ∧
          framework.matterAbsent world
  theoryClaim := fun theory model claim =>
    theory = .exteriorPointMass ∧
      (framework.selectedExactExteriorVacuumMetricContext
          metric source situation construction
        |>.SharedClaimHoldsAt model claim)
  physicalClaim := fun world model claim =>
    world = model.situation ∧
      (framework.selectedExactExteriorVacuumMetricContext
          metric source situation construction
        |>.SharedClaimHoldsAt model claim)

/--
The exact integration route on journal pp. 189-194 realizes every technical
premise of the shared exterior-vacuum component.
-/
theorem exact_integration_makes_shared_exterior_solution_route_applicable
    (framework : PointMassFramework T)
    (metric : T.Metric) (source : T.Source) (situation : T.Situation)
    (construction : ExteriorVacuumConstruction T)
    (conditions :
      framework.PointMassProblemConditions metric source situation
        construction.cartesianCoordinates)
    (coordinates :
      framework.VolumePreservingPolarConstruction
        construction.coordinateMap construction.cartesianCoordinates
          construction.polarCoordinates metric situation)
    (reduction :
      framework.ReducedFieldEquationCalculation
        metric construction.polarCoordinates situation)
    (integration :
      framework.ExactIntegrationCalculation
        metric source situation construction.cartesianCoordinates
          construction.polarCoordinates construction.coordinateMap
            construction.coefficientFamily) :
    framework.selectedExactExteriorVacuumMetricContext
        metric source situation construction
      |>.ExactExteriorVacuumMetricRouteApplicableAt
        (framework.selectedExactExteriorVacuumMetricModel
          metric source situation construction) := by
  have integrated := integration conditions coordinates reduction
  rcases integrated with
    ⟨familySolves, _scale, _linkedConstants, continuityVisible,
      _discontinuity, metricSelected, solution⟩
  rcases solution with
    ⟨physical, _dynamic, _sourceDependent, governed, pointMass, exterior,
      matterAbsent, vacuum, lineElement, _lineElementFormula, _unique⟩
  have asymptotic := conditions.2.2.2.2.2.2.1
  have setup :
      framework.selectedExactExteriorVacuumMetricContext
          metric source situation construction
        |>.ExteriorVacuumSetupAt
          (framework.selectedExactExteriorVacuumMetricModel
            metric source situation construction) :=
    ⟨physical, governed, ⟨pointMass, exterior, matterAbsent⟩,
      coordinates⟩
  have calculation :
      framework.selectedExactExteriorVacuumMetricContext
          metric source situation construction
        |>.ExactSolutionCalculationAt
          (framework.selectedExactExteriorVacuumMetricModel
            metric source situation construction) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _selectedSetup
      exact ⟨familySolves, metricSelected, vacuum⟩
    · intro _selectedSetup
      exact lineElement
    · intro _selectedSetup
      exact asymptotic
    · intro _selectedSetup
      exact ⟨exterior, continuityVisible⟩
  exact
    framework.selectedExactExteriorVacuumMetricContext
        metric source situation construction
      |>.setup_and_calculation_make_route_applicable
        (framework.exact_exterior_vacuum_metric_model_retains_paper_semantics
          metric source situation construction)
        setup calculation

theorem exact_integration_establishes_shared_exterior_vacuum_solution
    (framework : PointMassFramework T)
    (metric : T.Metric) (source : T.Source) (situation : T.Situation)
    (construction : ExteriorVacuumConstruction T)
    (conditions :
      framework.PointMassProblemConditions metric source situation
        construction.cartesianCoordinates)
    (coordinates :
      framework.VolumePreservingPolarConstruction
        construction.coordinateMap construction.cartesianCoordinates
          construction.polarCoordinates metric situation)
    (reduction :
      framework.ReducedFieldEquationCalculation
        metric construction.polarCoordinates situation)
    (integration :
      framework.ExactIntegrationCalculation
        metric source situation construction.cartesianCoordinates
          construction.polarCoordinates construction.coordinateMap
            construction.coefficientFamily) :
    framework.selectedExactExteriorVacuumMetricContext
        metric source situation construction
      |>.EstablishedExactExteriorVacuumMetricSolutionAt
        (framework.selectedExactExteriorVacuumMetricModel
          metric source situation construction) :=
  framework.selectedExactExteriorVacuumMetricContext
      metric source situation construction
    |>.applicable_route_establishes_exact_exterior_vacuum_solution
      (framework.exact_integration_makes_shared_exterior_solution_route_applicable
        metric source situation construction conditions coordinates reduction
          integration)

/--
Journal pp. 189-194 also exhibit the direct realized stopping point: one
physical exterior setup together with the verified vacuum equation, exact
line element, asymptotic match, and retained point-source exterior scope.
-/
theorem exact_integration_exhibits_nonvacuous_shared_exterior_vacuum_solution
    (framework : PointMassFramework T)
    (metric : T.Metric) (source : T.Source) (situation : T.Situation)
    (construction : ExteriorVacuumConstruction T)
    (conditions :
      framework.PointMassProblemConditions metric source situation
        construction.cartesianCoordinates)
    (coordinates :
      framework.VolumePreservingPolarConstruction
        construction.coordinateMap construction.cartesianCoordinates
          construction.polarCoordinates metric situation)
    (reduction :
      framework.ReducedFieldEquationCalculation
        metric construction.polarCoordinates situation)
    (integration :
      framework.ExactIntegrationCalculation
        metric source situation construction.cartesianCoordinates
          construction.polarCoordinates construction.coordinateMap
            construction.coefficientFamily) :
    (framework.selectedExactExteriorVacuumMetricModel
        metric source situation construction)
      |>.NonvacuousExactExteriorVacuumMetricSolutionAt :=
  framework.selectedExactExteriorVacuumMetricContext
      metric source situation construction
    |>.established_solution_exhibits_nonvacuous_exact_exterior_vacuum_metric_solution
      (framework.exact_integration_establishes_shared_exterior_vacuum_solution
        metric source situation construction conditions coordinates reduction
          integration)

/--
The selected field-equation construction structurally explains the exact
point-mass exterior metric in its retained source-delimited scope.
-/
theorem exact_integration_realizes_structural_exact_exterior_vacuum_metric_explanation
    (framework : PointMassFramework T)
    (metric : T.Metric) (source : T.Source) (situation : T.Situation)
    (construction : ExteriorVacuumConstruction T)
    (conditions :
      framework.PointMassProblemConditions metric source situation
        construction.cartesianCoordinates)
    (coordinates :
      framework.VolumePreservingPolarConstruction
        construction.coordinateMap construction.cartesianCoordinates
          construction.polarCoordinates metric situation)
    (reduction :
      framework.ReducedFieldEquationCalculation
        metric construction.polarCoordinates situation)
    (integration :
      framework.ExactIntegrationCalculation
        metric source situation construction.cartesianCoordinates
          construction.polarCoordinates construction.coordinateMap
            construction.coefficientFamily) :
    framework.selectedExactExteriorVacuumMetricContext
      metric source situation construction
      |>.DirectStructuralExactExteriorVacuumMetricExplanationAt
        (framework.selectedExactExteriorVacuumMetricModel
          metric source situation construction) :=
  framework.selectedExactExteriorVacuumMetricContext
      metric source situation construction
    |>.applicable_route_realizes_structural_exact_exterior_vacuum_metric_explanation
      (framework.exact_integration_makes_shared_exterior_solution_route_applicable
        metric source situation construction conditions coordinates reduction
          integration)

/-!
The source derivation retains the static spherical point-mass problem,
determinant-preserving polar substitution, reduced field equations, exact
integration, continuity condition, and source-delimited exterior scope.
-/
def schwarzschildExteriorMetricDerivationObtains
    (framework : PointMassFramework T)
    (metric : T.Metric) (source : T.Source) (situation : T.Situation)
    (construction : ExteriorVacuumConstruction T) :
    SchwarzschildExteriorMetricDerivation -> Prop
  | .volumePreservingSphericalIntegrationAndPointSourceContinuity =>
      framework.PointMassProblemConditions metric source situation
          construction.cartesianCoordinates ∧
        framework.VolumePreservingPolarConstruction
            construction.coordinateMap construction.cartesianCoordinates
              construction.polarCoordinates metric situation ∧
          framework.ReducedFieldEquationCalculation
              metric construction.polarCoordinates situation ∧
            framework.ExactIntegrationCalculation
              metric source situation construction.cartesianCoordinates
                construction.polarCoordinates construction.coordinateMap
                  construction.coefficientFamily

/-!
Schwarzschild's raw integration contracts realize the source-sensitive
structural explanation without consuming an established shared solution or
the ordinary structural explanation.
-/
theorem
    volume_preserving_spherical_integration_realizes_source_structural_exact_exterior_vacuum_metric_explanation
    (framework : PointMassFramework T)
    (metric : T.Metric) (source : T.Source) (situation : T.Situation)
    (construction : ExteriorVacuumConstruction T)
    (conditions :
      framework.PointMassProblemConditions metric source situation
        construction.cartesianCoordinates)
    (coordinates :
      framework.VolumePreservingPolarConstruction
        construction.coordinateMap construction.cartesianCoordinates
          construction.polarCoordinates metric situation)
    (reduction :
      framework.ReducedFieldEquationCalculation
        metric construction.polarCoordinates situation)
    (integration :
      framework.ExactIntegrationCalculation
        metric source situation construction.cartesianCoordinates
          construction.polarCoordinates construction.coordinateMap
            construction.coefficientFamily) :
    framework.selectedExactExteriorVacuumMetricContext
        metric source situation construction
      |>.DirectSourceStructuralExactExteriorVacuumMetricExplanationAt
        (framework.selectedExactExteriorVacuumMetricModel
          metric source situation construction)
        .volumePreservingSphericalIntegrationAndPointSourceContinuity
        (framework.schwarzschildExteriorMetricDerivationObtains
          metric source situation construction) := by
  have route :=
    framework.exact_integration_makes_shared_exterior_solution_route_applicable
      metric source situation construction conditions coordinates reduction
        integration
  have sourceRealized :
      framework.schwarzschildExteriorMetricDerivationObtains
          metric source situation construction
        .volumePreservingSphericalIntegrationAndPointSourceContinuity :=
    ⟨conditions, coordinates, reduction, integration⟩
  exact
    framework.selectedExactExteriorVacuumMetricContext
        metric source situation construction
      |>.source_derivation_and_applicable_route_realize_source_structural_exact_exterior_vacuum_metric_explanation
        .volumePreservingSphericalIntegrationAndPointSourceContinuity
        (framework.schwarzschildExteriorMetricDerivationObtains
          metric source situation construction)
        sourceRealized route

/--
The point-mass theory and exterior world bridges are independent of the
coordinate integration. Primary-source scope: journal pp. 189-194.
-/
theorem exterior_solution_model_inputs_establish_theory_model_grounding
    (framework : PointMassFramework T)
    (metric : T.Metric) (source : T.Source) (situation : T.Situation)
    (construction : ExteriorVacuumConstruction T)
    (groundingSetup :
      framework.SharedExteriorVacuumGroundingSetup
        metric source situation construction) :
    framework.selectedExactExteriorVacuumMetricContext
        metric source situation construction
      |>.TheoryModelGroundingAt
        (framework.selectedExactExteriorVacuumMetricInterpretation
          metric source situation construction)
          .exteriorPointMass situation
            (framework.selectedExactExteriorVacuumMetricModel
              metric source situation construction) := by
  let model := framework.selectedExactExteriorVacuumMetricModel
    metric source situation construction
  rcases groundingSetup with
    ⟨physical, governed, pointMass, exterior, matterAbsent, coordinates⟩
  have selectedSetup :=
    framework.paper_setup_realizes_shared_selected_exterior_vacuum_setup
      metric source situation construction
      ⟨physical, governed, pointMass, exterior, matterAbsent, coordinates⟩
  apply
    framework.selectedExactExteriorVacuumMetricContext
        metric source situation construction
      |>.theory_model_inputs_establish_grounding
        (framework.selectedExactExteriorVacuumMetricInterpretation
          metric source situation construction)
  · exact selectedSetup
  · exact ⟨rfl, physical, governed⟩
  · exact ⟨rfl, pointMass, exterior, matterAbsent⟩
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩

theorem exact_integration_establishes_grounded_shared_exterior_solution
    (framework : PointMassFramework T)
    (metric : T.Metric) (source : T.Source) (situation : T.Situation)
    (construction : ExteriorVacuumConstruction T)
    (conditions :
      framework.PointMassProblemConditions metric source situation
        construction.cartesianCoordinates)
    (coordinates :
      framework.VolumePreservingPolarConstruction
        construction.coordinateMap construction.cartesianCoordinates
          construction.polarCoordinates metric situation)
    (reduction :
      framework.ReducedFieldEquationCalculation
        metric construction.polarCoordinates situation)
    (integration :
      framework.ExactIntegrationCalculation
        metric source situation construction.cartesianCoordinates
          construction.polarCoordinates construction.coordinateMap
            construction.coefficientFamily) :
    framework.selectedExactExteriorVacuumMetricContext
        metric source situation construction
      |>.TheoryModelGroundedExactExteriorVacuumMetricSolutionAt
        (framework.selectedExactExteriorVacuumMetricInterpretation
          metric source situation construction)
          .exteriorPointMass situation
            (framework.selectedExactExteriorVacuumMetricModel
              metric source situation construction) := by
  have integrated := integration conditions coordinates reduction
  have solution := integrated.2.2.2.2.2.2
  apply
    framework.selectedExactExteriorVacuumMetricContext
        metric source situation construction
      |>.established_solution_and_grounding_establish_grounded_solution
        (framework.selectedExactExteriorVacuumMetricInterpretation
          metric source situation construction)
  · exact
      framework.exact_integration_establishes_shared_exterior_vacuum_solution
        metric source situation construction conditions coordinates reduction
          integration
  · exact
      framework.exterior_solution_model_inputs_establish_theory_model_grounding
        metric source situation construction
        ⟨solution.1, solution.2.2.2.1, solution.2.2.2.2.1,
          solution.2.2.2.2.2.1, solution.2.2.2.2.2.2.1,
          coordinates⟩

theorem grounded_exact_exterior_solution_transfers_every_shared_claim
    (framework : PointMassFramework T)
    (metric : T.Metric) (source : T.Source) (situation : T.Situation)
    (construction : ExteriorVacuumConstruction T)
    (grounded :
      framework.selectedExactExteriorVacuumMetricContext
          metric source situation construction
        |>.TheoryModelGroundedExactExteriorVacuumMetricSolutionAt
          (framework.selectedExactExteriorVacuumMetricInterpretation
            metric source situation construction)
            .exteriorPointMass situation
              (framework.selectedExactExteriorVacuumMetricModel
                metric source situation construction)) :
    forall claim : ExactExteriorVacuumMetricClaim,
      ((framework.selectedExactExteriorVacuumMetricContext
          metric source situation construction
        |>.toTheoryModelContext
          (framework.selectedExactExteriorVacuumMetricInterpretation
            metric source situation construction))
        |>.theoryEntails
          (ExactExteriorVacuumMetricContext.exteriorVacuumMetricTheoryAt
            SchwarzschildVacuumTheory.exteriorPointMass
              (framework.selectedExactExteriorVacuumMetricModel
                metric source situation construction)) claim ()) ∧
        ((framework.selectedExactExteriorVacuumMetricContext
            metric source situation construction
          |>.toTheoryModelContext
            (framework.selectedExactExteriorVacuumMetricInterpretation
              metric source situation construction))
          |>.trueIn
            (ExactExteriorVacuumMetricContext.exteriorVacuumMetricWorldAt
              situation
              (framework.selectedExactExteriorVacuumMetricModel
                metric source situation construction)) claim ()) :=
  framework.selectedExactExteriorVacuumMetricContext
      metric source situation construction
    |>.grounded_solution_transfers_all_claims_to_theory_and_world
      (framework.selectedExactExteriorVacuumMetricInterpretation
        metric source situation construction) grounded

def ApproximationUniquenessAssessment
    (framework : PointMassFramework T)
    (approximation : T.Approximation)
    (family : T.CoefficientFamily)
    (situation : T.Situation) : Prop :=
  framework.finiteApproximationSatisfiesProblemAt
      approximation situation ∧
    framework.approximationLeavesConstantsIndependentAt
        approximation
          (framework.firstConstantOf family)
          (framework.secondConstantOf family) ∧
      framework.exactContinuityRelationVisibleAt situation ∧
        ¬framework.approximationEstablishesUniqueSolutionAt
          approximation situation

def ApproximationUniquenessCalculation
    (framework : PointMassFramework T)
    (approximation : T.Approximation)
    (family : T.CoefficientFamily)
    (situation : T.Situation) : Prop :=
  framework.finiteApproximationSatisfiesProblemAt
      approximation situation →
    framework.approximationLeavesConstantsIndependentAt
        approximation
          (framework.firstConstantOf family)
          (framework.secondConstantOf family) →
      framework.exactContinuityRelationVisibleAt situation →
        ¬framework.approximationEstablishesUniqueSolutionAt
          approximation situation

theorem finite_approximation_does_not_establish_exact_uniqueness
    (framework : PointMassFramework T)
    (approximation : T.Approximation)
    (family : T.CoefficientFamily)
    (situation : T.Situation)
    (finite :
      framework.finiteApproximationSatisfiesProblemAt
        approximation situation)
    (independent :
      framework.approximationLeavesConstantsIndependentAt
        approximation
          (framework.firstConstantOf family)
          (framework.secondConstantOf family))
    (exactRelation :
      framework.exactContinuityRelationVisibleAt situation)
    (calculation :
      framework.ApproximationUniquenessCalculation
        approximation family situation) :
    framework.ApproximationUniquenessAssessment
      approximation family situation :=
  ⟨finite, independent, exactRelation,
    calculation finite independent exactRelation⟩

def OrbitalGeodesicCalculation
    (framework : PointMassFramework T)
    (metric : T.Metric) (worldline : T.Worldline)
    (situation : T.Situation) : Prop :=
  framework.freeTestWorldlineAt worldline situation →
    framework.worldlineSatisfiesMotionEquation
        worldline (framework.motionEquationOf metric) situation ∧
      framework.threeFirstIntegralsExistAt
          metric worldline situation ∧
        framework.orbitEquationDerivedAt
            (framework.orbitEquationOf metric worldline) situation ∧
          framework.orbitEquationMatchesEinsteinAt
              (framework.orbitEquationOf metric worldline) situation ∧
            framework.mercuryPerihelionAnomalyRecoveredAt
              (framework.orbitEquationOf metric worldline) situation

/--
The selected p. 195 readout belongs to the metric, worldline, derived orbit
equation, and exterior situation used by the paper route.
-/
def SelectedEquatorialOrbitFormulaAt
    (framework : PointMassFramework T)
    (metric : T.Metric) (worldline : T.Worldline)
    (situation : T.Situation) : Prop :=
  let readout := framework.equatorialOrbitFormulaReadout
  readout.selectedMetric = metric /\
    readout.selectedWorldline = worldline /\
      readout.selectedOrbitEquation =
        framework.orbitEquationOf metric worldline /\
        readout.selectedSituation = situation /\
          readout.SourceFormulaAt

/-- The source-sensitive orbital calculation is applied only after the exact
point-mass metric has been selected. The older unscoped calculation remains
available for shared adapters, while this contract pins the paper route's
actual dependence on the exact solution. -/
def ExactOrbitalGeodesicCalculation
    (framework : PointMassFramework T)
    (metric : T.Metric) (source : T.Source)
    (worldline : T.Worldline) (situation : T.Situation) : Prop :=
  framework.ExactPointMassSolutionAt metric source situation →
    framework.freeTestWorldlineAt worldline situation →
      framework.worldlineSatisfiesMotionEquation
          worldline (framework.motionEquationOf metric) situation ∧
        framework.threeFirstIntegralsExistAt
            metric worldline situation ∧
          framework.orbitEquationDerivedAt
              (framework.orbitEquationOf metric worldline) situation ∧
            framework.orbitEquationMatchesEinsteinAt
                (framework.orbitEquationOf metric worldline) situation ∧
              framework.mercuryPerihelionAnomalyRecoveredAt
                (framework.orbitEquationOf metric worldline) situation ∧
                framework.SelectedEquatorialOrbitFormulaAt
                  metric worldline situation

theorem exact_solution_and_exact_orbital_calculation_yield_motion_orbit_and_mercury
    (framework : PointMassFramework T)
    (metric : T.Metric) (source : T.Source)
    (worldline : T.Worldline) (situation : T.Situation)
    (solution :
      framework.ExactPointMassSolutionAt metric source situation)
    (free : framework.freeTestWorldlineAt worldline situation)
    (calculation :
      framework.ExactOrbitalGeodesicCalculation
        metric source worldline situation) :
    framework.worldlineSatisfiesMotionEquation
        worldline (framework.motionEquationOf metric) situation ∧
      framework.orbitEquationDerivedAt
          (framework.orbitEquationOf metric worldline) situation ∧
        framework.orbitEquationMatchesEinsteinAt
            (framework.orbitEquationOf metric worldline) situation ∧
          framework.mercuryPerihelionAnomalyRecoveredAt
            (framework.orbitEquationOf metric worldline) situation := by
  have result := calculation solution free
  exact
    ⟨result.1, result.2.2.1, result.2.2.2.1,
      result.2.2.2.2.1⟩

/--
The exact metric-selected orbital calculation retains Schwarzschild's literal
equations (15)-(18), not only the named orbit and Mercury outputs.
-/
theorem exact_orbital_calculation_retains_equations_fifteen_through_eighteen
    (framework : PointMassFramework T)
    (metric : T.Metric) (source : T.Source)
    (worldline : T.Worldline) (situation : T.Situation)
    (solution :
      framework.ExactPointMassSolutionAt metric source situation)
    (free : framework.freeTestWorldlineAt worldline situation)
    (calculation :
      framework.ExactOrbitalGeodesicCalculation
        metric source worldline situation) :
    framework.SelectedEquatorialOrbitFormulaAt
      metric worldline situation :=
  (calculation solution free).2.2.2.2.2

theorem exact_solution_yields_orbit_equation_and_mercury_result
    (framework : PointMassFramework T)
    (metric : T.Metric) (source : T.Source)
    (worldline : T.Worldline) (situation : T.Situation)
    (solution :
      framework.ExactPointMassSolutionAt
        metric source situation)
    (free : framework.freeTestWorldlineAt worldline situation)
    (calculation :
      framework.OrbitalGeodesicCalculation
        metric worldline situation) :
    framework.exactLineElementObtainedAt metric situation ∧
      framework.worldlineSatisfiesMotionEquation
          worldline (framework.motionEquationOf metric) situation ∧
        framework.orbitEquationMatchesEinsteinAt
            (framework.orbitEquationOf metric worldline) situation ∧
          framework.mercuryPerihelionAnomalyRecoveredAt
            (framework.orbitEquationOf metric worldline) situation := by
  have orbit := calculation free
  exact
    ⟨solution.2.2.2.2.2.2.2.2.1,
      orbit.1, orbit.2.2.2.1, orbit.2.2.2.2⟩

def PracticalApproximationCalculation
    (framework : PointMassFramework T)
    (metric : T.Metric) (situation : T.Situation) : Prop :=
  framework.exactRadialSubstitutionAppliedAt metric situation →
    framework.radialDifferenceHasInversePowerAt
        metric situation mercuryRadialCorrectionInversePower

/--
The exact radial variable is not a fresh Mercury premise. Schwarzschild
obtains it by comparing the exact orbit equation with Einstein's equation
after the exact point-mass solution has been selected.
-/
def ExactRadialSubstitutionCalculation
    (framework : PointMassFramework T)
    (metric : T.Metric) (source : T.Source)
    (worldline : T.Worldline) (situation : T.Situation) : Prop :=
  framework.ExactPointMassSolutionAt metric source situation →
    framework.orbitEquationDerivedAt
        (framework.orbitEquationOf metric worldline) situation →
      framework.orbitEquationMatchesEinsteinAt
          (framework.orbitEquationOf metric worldline) situation →
        framework.exactRadialSubstitutionAppliedAt metric situation

def PracticalAdequacyAssessment
    (framework : PointMassFramework T)
    (metric : T.Metric) (approximation : T.Approximation)
    (situation : T.Situation) : Prop :=
  framework.radialDifferenceHasInversePowerAt
      metric situation mercuryRadialCorrectionInversePower →
    framework.einsteinApproximationPracticallyAdequateAt
      approximation situation

theorem exact_solution_and_orbit_yield_radial_substitution
    (framework : PointMassFramework T)
    (metric : T.Metric) (source : T.Source)
    (worldline : T.Worldline) (situation : T.Situation)
    (solution :
      framework.ExactPointMassSolutionAt
        metric source situation)
    (orbit :
      framework.orbitEquationDerivedAt
        (framework.orbitEquationOf metric worldline) situation)
    (agreement :
      framework.orbitEquationMatchesEinsteinAt
        (framework.orbitEquationOf metric worldline) situation)
    (calculation :
      framework.ExactRadialSubstitutionCalculation
        metric source worldline situation) :
    framework.exactRadialSubstitutionAppliedAt metric situation :=
  calculation solution orbit agreement

theorem exact_radial_substitution_yields_mercury_correction
    (framework : PointMassFramework T)
    (metric : T.Metric) (situation : T.Situation)
    (substitution :
      framework.exactRadialSubstitutionAppliedAt metric situation)
    (calculation :
      framework.PracticalApproximationCalculation
        metric situation) :
    framework.radialDifferenceHasInversePowerAt
      metric situation mercuryRadialCorrectionInversePower :=
  calculation substitution

theorem mercury_correction_justifies_practical_approximation
    (framework : PointMassFramework T)
    (metric : T.Metric) (approximation : T.Approximation)
    (situation : T.Situation)
    (correction :
      framework.radialDifferenceHasInversePowerAt
        metric situation mercuryRadialCorrectionInversePower)
    (assessment :
      framework.PracticalAdequacyAssessment
        metric approximation situation) :
    framework.einsteinApproximationPracticallyAdequateAt
      approximation situation :=
  assessment correction

theorem exact_radial_substitution_justifies_practical_approximation
    (framework : PointMassFramework T)
    (metric : T.Metric) (approximation : T.Approximation)
    (situation : T.Situation)
    (substitution :
      framework.exactRadialSubstitutionAppliedAt metric situation)
    (calculation :
      framework.PracticalApproximationCalculation
        metric situation)
    (assessment :
      framework.PracticalAdequacyAssessment
        metric approximation situation) :
    framework.radialDifferenceHasInversePowerAt
        metric situation mercuryRadialCorrectionInversePower ∧
      framework.einsteinApproximationPracticallyAdequateAt
        approximation situation :=
  let correction :=
    framework.exact_radial_substitution_yields_mercury_correction
      metric situation substitution calculation
  ⟨correction,
    framework.mercury_correction_justifies_practical_approximation
      metric approximation situation correction assessment⟩

def ExactCircularOrbitCalculation
    (framework : PointMassFramework T)
    (metric : T.Metric) (worldline : T.Worldline)
    (orbit : T.CircularOrbit)
    (situation : T.Situation) : Prop :=
  framework.orbitEquationDerivedAt
      (framework.orbitEquationOf metric worldline) situation →
    framework.circularOrbitAt orbit metric situation →
      framework.frequencyLawDerivedAt
        (framework.exactFrequencyLawOf metric orbit) situation

def SolarSurfaceDeviationCalculation
    (framework : PointMassFramework T)
    (metric : T.Metric) (orbit : T.CircularOrbit)
    (situation : T.Situation) : Prop :=
  framework.frequencyLawDerivedAt
      (framework.exactFrequencyLawOf metric orbit) situation →
    framework.frequencyDeviationUnobservableToSolarSurfaceAt
      (framework.exactFrequencyLawOf metric orbit) situation

def FiniteAngularFrequencyCalculation
    (framework : PointMassFramework T)
    (metric : T.Metric) (orbit : T.CircularOrbit)
    (situation : T.Situation) : Prop :=
  framework.frequencyLawDerivedAt
      (framework.exactFrequencyLawOf metric orbit) situation →
    framework.angularFrequencyApproachesFiniteLimitAt
      (framework.exactFrequencyLawOf metric orbit) situation

def SolarMassLimitingFrequencyCalculation
    (framework : PointMassFramework T)
    (metric : T.Metric) (orbit : T.CircularOrbit)
    (situation : T.Situation) : Prop :=
  framework.angularFrequencyApproachesFiniteLimitAt
      (framework.exactFrequencyLawOf metric orbit) situation →
    framework.limitingFrequencyPerSecondAt
      (framework.exactFrequencyLawOf metric orbit)
        situation solarMassLimitingFrequencyPerSecond

theorem exact_orbit_yields_circular_frequency_law
    (framework : PointMassFramework T)
    (metric : T.Metric) (worldline : T.Worldline)
    (orbit : T.CircularOrbit) (situation : T.Situation)
    (orbitEquation :
      framework.orbitEquationDerivedAt
        (framework.orbitEquationOf metric worldline) situation)
    (circular : framework.circularOrbitAt orbit metric situation)
    (calculation :
      framework.ExactCircularOrbitCalculation
        metric worldline orbit situation) :
    framework.frequencyLawDerivedAt
      (framework.exactFrequencyLawOf metric orbit) situation :=
  calculation orbitEquation circular

theorem circular_frequency_law_yields_solar_surface_estimate
    (framework : PointMassFramework T)
    (metric : T.Metric) (orbit : T.CircularOrbit)
    (situation : T.Situation)
    (law :
      framework.frequencyLawDerivedAt
        (framework.exactFrequencyLawOf metric orbit) situation)
    (calculation :
      framework.SolarSurfaceDeviationCalculation
        metric orbit situation) :
    framework.frequencyDeviationUnobservableToSolarSurfaceAt
      (framework.exactFrequencyLawOf metric orbit) situation :=
  calculation law

theorem circular_frequency_law_yields_finite_limit
    (framework : PointMassFramework T)
    (metric : T.Metric) (orbit : T.CircularOrbit)
    (situation : T.Situation)
    (law :
      framework.frequencyLawDerivedAt
        (framework.exactFrequencyLawOf metric orbit) situation)
    (calculation :
      framework.FiniteAngularFrequencyCalculation
        metric orbit situation) :
    framework.angularFrequencyApproachesFiniteLimitAt
      (framework.exactFrequencyLawOf metric orbit) situation :=
  calculation law

theorem finite_limit_yields_solar_mass_frequency_scale
    (framework : PointMassFramework T)
    (metric : T.Metric) (orbit : T.CircularOrbit)
    (situation : T.Situation)
    (finiteLimit :
      framework.angularFrequencyApproachesFiniteLimitAt
        (framework.exactFrequencyLawOf metric orbit) situation)
    (calculation :
      framework.SolarMassLimitingFrequencyCalculation
        metric orbit situation) :
    framework.limitingFrequencyPerSecondAt
      (framework.exactFrequencyLawOf metric orbit)
        situation solarMassLimitingFrequencyPerSecond :=
  calculation finiteLimit

theorem exact_metric_yields_circular_orbit_law_and_finite_limit
    (framework : PointMassFramework T)
    (metric : T.Metric) (worldline : T.Worldline)
    (orbit : T.CircularOrbit)
    (situation : T.Situation)
    (orbitEquation :
      framework.orbitEquationDerivedAt
        (framework.orbitEquationOf metric worldline) situation)
    (circular : framework.circularOrbitAt orbit metric situation)
    (frequencyCalculation :
      framework.ExactCircularOrbitCalculation
        metric worldline orbit situation)
    (deviationCalculation :
      framework.SolarSurfaceDeviationCalculation
        metric orbit situation)
    (finiteCalculation :
      framework.FiniteAngularFrequencyCalculation
        metric orbit situation)
    (limitCalculation :
      framework.SolarMassLimitingFrequencyCalculation
        metric orbit situation) :
    framework.frequencyLawDerivedAt
        (framework.exactFrequencyLawOf metric orbit) situation ∧
      framework.frequencyDeviationUnobservableToSolarSurfaceAt
          (framework.exactFrequencyLawOf metric orbit) situation ∧
        framework.angularFrequencyApproachesFiniteLimitAt
            (framework.exactFrequencyLawOf metric orbit) situation ∧
          framework.limitingFrequencyPerSecondAt
            (framework.exactFrequencyLawOf metric orbit)
              situation solarMassLimitingFrequencyPerSecond :=
  let law :=
    framework.exact_orbit_yields_circular_frequency_law
      metric worldline orbit situation orbitEquation circular
        frequencyCalculation
  let deviation :=
    framework.circular_frequency_law_yields_solar_surface_estimate
      metric orbit situation law deviationCalculation
  let finiteLimit :=
    framework.circular_frequency_law_yields_finite_limit
      metric orbit situation law finiteCalculation
  ⟨law, deviation, finiteLimit,
    framework.finite_limit_yields_solar_mass_frequency_scale
      metric orbit situation finiteLimit limitCalculation⟩

def MolecularAnalogyExpectation
    (framework : PointMassFramework T)
    (forceLaw : T.ForceLaw) (frequencyLaw : T.FrequencyLaw)
    (situation : T.Situation) : Prop :=
  framework.angularFrequencyApproachesFiniteLimitAt
      frequencyLaw situation →
    framework.analogousMolecularForceLaw forceLaw frequencyLaw →
      framework.molecularScaleEffectMayBeRelevant forceLaw

theorem analogous_molecular_force_law_would_make_limit_relevant
    (framework : PointMassFramework T)
    (forceLaw : T.ForceLaw) (frequencyLaw : T.FrequencyLaw)
    (situation : T.Situation)
    (finiteLimit :
      framework.angularFrequencyApproachesFiniteLimitAt
        frequencyLaw situation)
    (analogy :
      framework.analogousMolecularForceLaw forceLaw frequencyLaw)
    (expectation :
      framework.MolecularAnalogyExpectation
        forceLaw frequencyLaw situation) :
    framework.molecularScaleEffectMayBeRelevant forceLaw :=
  expectation finiteLimit analogy

theorem exact_solution_realizes_shared_vacuum_equation_bridge
    (framework : PointMassFramework T)
    (metric : T.Metric) (source : T.Source)
    (worldline : T.Worldline) (situation : T.Situation)
    (solution :
      framework.ExactPointMassSolutionAt metric source situation) :
    (framework.selectedVacuumMetricDynamicsContext
      metric worldline situation)
      |>.VacuumEquationBridgeAt
        (framework.selectedVacuumMetricDynamicsModel
          metric worldline situation) := by
  intro _vacuum _governed
  exact solution.2.2.2.2.2.2.2.1

theorem orbital_calculation_realizes_shared_motion_bridge
    (framework : PointMassFramework T)
    (metric : T.Metric) (worldline : T.Worldline)
    (situation : T.Situation)
    (calculation :
      framework.OrbitalGeodesicCalculation metric worldline situation) :
    (framework.selectedVacuumMetricDynamicsContext
      metric worldline situation)
      |>.FreeMotionBridgeAt
        (framework.selectedVacuumMetricDynamicsModel
          metric worldline situation) := by
  intro free
  exact (calculation free).1

theorem exact_solution_and_orbit_make_shared_metric_route_applicable
    (framework : PointMassFramework T)
    (metric : T.Metric) (source : T.Source)
    (worldline : T.Worldline) (situation : T.Situation)
    (solution :
      framework.ExactPointMassSolutionAt metric source situation)
    (free : framework.freeTestWorldlineAt worldline situation)
    (calculation :
      framework.OrbitalGeodesicCalculation metric worldline situation) :
    (framework.selectedVacuumMetricDynamicsContext
      metric worldline situation)
      |>.VacuumMetricDynamicsRouteApplicableAt
        (framework.selectedVacuumMetricDynamicsModel
          metric worldline situation) := by
  apply
    VacuumMetricDynamicsContext.setup_and_bridges_make_vacuum_metric_route_applicable
      (framework.selectedVacuumMetricDynamicsContext
        metric worldline situation)
  · exact
      framework.vacuum_metric_model_retains_paper_semantics
        metric worldline situation
  · exact
      ⟨solution.1, solution.2.1, solution.2.2.1,
        solution.2.2.2.2.2.2.1, free⟩
  · exact solution.2.2.2.1
  · exact
      framework.exact_solution_realizes_shared_vacuum_equation_bridge
        metric source worldline situation solution
  · exact
      framework.orbital_calculation_realizes_shared_motion_bridge
        metric worldline situation calculation

/-!
Schwarzschild's source-sensitive relation preserves the route on original
pp. 189-195: the exterior point-mass conditions, determinant-preserving polar
variables, reduced vacuum equations, exact integration with continuity, and
the free orbit calculated from the resulting line element.
-/
def schwarzschildVacuumMetricDynamicsDerivationObtains
    (framework : PointMassFramework T)
    (metric : T.Metric) (source : T.Source)
    (worldline : T.Worldline) (situation : T.Situation)
    (construction : ExteriorVacuumConstruction T) :
    SchwarzschildVacuumMetricDynamicsDerivation → Prop
  | .volumePreservingSphericalIntegrationAndMetricSelectedOrbit =>
      framework.PointMassProblemConditions metric source situation
          construction.cartesianCoordinates ∧
        framework.VolumePreservingPolarConstruction
            construction.coordinateMap construction.cartesianCoordinates
              construction.polarCoordinates metric situation ∧
          framework.ReducedFieldEquationCalculation
              metric construction.polarCoordinates situation ∧
            framework.ExactIntegrationCalculation
              metric source situation construction.cartesianCoordinates
                construction.polarCoordinates construction.coordinateMap
                  construction.coefficientFamily ∧
              framework.freeTestWorldlineAt worldline situation ∧
                framework.OrbitalGeodesicCalculation
                  metric worldline situation

/--
Schwarzschild's typed source derivation reconstructs the raw shared route
rather than storing an established vacuum-metric endpoint.
-/
theorem
    schwarzschild_vacuum_metric_source_derivation_makes_shared_route_applicable
    (framework : PointMassFramework T)
    (metric : T.Metric) (source : T.Source)
    (worldline : T.Worldline) (situation : T.Situation)
    (construction : ExteriorVacuumConstruction T)
    (sourceRoute :
      framework.schwarzschildVacuumMetricDynamicsDerivationObtains
        metric source worldline situation construction
          .volumePreservingSphericalIntegrationAndMetricSelectedOrbit) :
    (framework.selectedVacuumMetricDynamicsContext
      metric worldline situation)
      |>.VacuumMetricDynamicsRouteApplicableAt
        (framework.selectedVacuumMetricDynamicsModel
          metric worldline situation) := by
  rcases sourceRoute with
    ⟨conditions, coordinates, reduction, integration, free, calculation⟩
  have solution :
      framework.ExactPointMassSolutionAt metric source situation :=
    (framework.boundary_and_continuity_yield_unique_exact_solution
      metric source situation construction.cartesianCoordinates
        construction.polarCoordinates construction.coordinateMap
          construction.coefficientFamily conditions coordinates reduction
            integration).2.2.2
  exact
    framework.exact_solution_and_orbit_make_shared_metric_route_applicable
      metric source worldline situation solution free calculation

/--
The original exterior integration and metric-selected orbit route realizes the
source-sensitive shared explanation without consuming an established shared
endpoint or the ordinary explanation.
-/
theorem
    volume_preserving_spherical_integration_and_metric_selected_orbit_realize_source_structural_vacuum_metric_dynamics_explanation
    (framework : PointMassFramework T)
    (metric : T.Metric) (source : T.Source)
    (worldline : T.Worldline) (situation : T.Situation)
    (construction : ExteriorVacuumConstruction T)
    (sourceRoute :
      framework.schwarzschildVacuumMetricDynamicsDerivationObtains
        metric source worldline situation construction
          .volumePreservingSphericalIntegrationAndMetricSelectedOrbit) :
    (framework.selectedVacuumMetricDynamicsContext
      metric worldline situation)
      |>.DirectSourceStructuralVacuumMetricDynamicsExplanationAt
        (framework.selectedVacuumMetricDynamicsModel
          metric worldline situation)
        SchwarzschildVacuumMetricDynamicsDerivation.volumePreservingSphericalIntegrationAndMetricSelectedOrbit
        (framework.schwarzschildVacuumMetricDynamicsDerivationObtains
          metric source worldline situation construction) := by
  rcases sourceRoute with
    ⟨conditions, coordinates, reduction, integration, free, calculation⟩
  have sourceRealized :
      framework.schwarzschildVacuumMetricDynamicsDerivationObtains
        metric source worldline situation construction
          .volumePreservingSphericalIntegrationAndMetricSelectedOrbit :=
    ⟨conditions, coordinates, reduction, integration, free, calculation⟩
  have route :=
    framework
      |>.schwarzschild_vacuum_metric_source_derivation_makes_shared_route_applicable
        metric source worldline situation construction sourceRealized
  exact
    framework.selectedVacuumMetricDynamicsContext
        metric worldline situation
      |>.source_derivation_and_applicable_route_realize_source_structural_vacuum_metric_dynamics_explanation
        .volumePreservingSphericalIntegrationAndMetricSelectedOrbit
        (framework.schwarzschildVacuumMetricDynamicsDerivationObtains
          metric source worldline situation construction)
        sourceRealized route

theorem exact_vacuum_solution_and_orbit_realize_shared_metric_dynamics
    (framework : PointMassFramework T)
    (metric : T.Metric) (source : T.Source)
    (worldline : T.Worldline) (situation : T.Situation)
    (solution :
      framework.ExactPointMassSolutionAt metric source situation)
    (free : framework.freeTestWorldlineAt worldline situation)
    (calculation :
      framework.OrbitalGeodesicCalculation metric worldline situation) :
    (framework.selectedVacuumMetricDynamicsContext
      metric worldline situation)
      |>.EstablishedVacuumMetricDynamicsAt
        (framework.selectedVacuumMetricDynamicsModel
          metric worldline situation) := by
  exact
    VacuumMetricDynamicsContext.applicable_route_establishes_vacuum_metric_dynamics
      (framework.selectedVacuumMetricDynamicsContext
        metric worldline situation)
      (framework.exact_solution_and_orbit_make_shared_metric_route_applicable
        metric source worldline situation solution free calculation)

/--
Schwarzschild's exact exterior solution and orbital calculation realize the
model-native shared GR result, not merely conditional bridge contracts.

Primary-source anchors: journal pp. 189-194 for the exact exterior vacuum
metric and p. 195 for the free-orbit calculation.
-/
theorem
    exact_vacuum_solution_and_orbit_exhibit_nonvacuous_shared_metric_dynamics
    (framework : PointMassFramework T)
    (metric : T.Metric) (source : T.Source)
    (worldline : T.Worldline) (situation : T.Situation)
    (solution :
      framework.ExactPointMassSolutionAt metric source situation)
    (free : framework.freeTestWorldlineAt worldline situation)
    (calculation :
      framework.OrbitalGeodesicCalculation metric worldline situation) :
    (framework.selectedVacuumMetricDynamicsModel
      metric worldline situation)
      |>.NonvacuousVacuumMetricDynamicsAt := by
  exact
    VacuumMetricDynamicsContext.established_dynamics_exhibits_nonvacuous_vacuum_metric_dynamics
      (framework.selectedVacuumMetricDynamicsContext
        metric worldline situation)
      (framework.exact_vacuum_solution_and_orbit_realize_shared_metric_dynamics
        metric source worldline situation solution free calculation)

/--
Schwarzschild's source-local exterior inputs realize the exact physical setup
used by grounding, without consuming the vacuum-equation or orbital
calculation bridges.
-/
theorem exterior_metric_inputs_realize_shared_selected_vacuum_metric_setup
    (framework : PointMassFramework T)
    (metric : T.Metric) (worldline : T.Worldline)
    (situation : T.Situation)
    (physical : framework.physicalMetric metric)
    (relevant : framework.metricDynamicallyRelevant metric)
    (notFixed :
      ¬framework.metricFixedIndependentlyOfSource metric)
    (vacuum : framework.matterAbsent situation)
    (free : framework.freeTestWorldlineAt worldline situation) :
    (framework.selectedVacuumMetricDynamicsContext
      metric worldline situation)
      |>.SelectedVacuumMetricSetupAt
        (framework.selectedVacuumMetricDynamicsModel
          metric worldline situation) :=
  ⟨framework.vacuum_metric_model_retains_paper_semantics
      metric worldline situation,
    physical, relevant, notFixed, vacuum, free⟩

/--
The selected exterior metric, point-mass situation, and free worldline supply
the theory/model and model/world bridges independently of the vacuum-equation
and orbital calculations.

Primary-source anchors: journal pp. 189-194 for the exact exterior metric and
p. 195 for the free-orbit calculation.
-/
theorem exterior_metric_model_inputs_establish_theory_model_grounding
    (framework : PointMassFramework T)
    (metric : T.Metric) (source : T.Source)
    (worldline : T.Worldline) (situation : T.Situation)
    (physical : framework.physicalMetric metric)
    (relevant : framework.metricDynamicallyRelevant metric)
    (notFixed :
      ¬framework.metricFixedIndependentlyOfSource metric)
    (vacuum : framework.matterAbsent situation)
    (governed :
      framework.metricGovernedByFieldEquation metric situation)
    (pointMass : framework.pointMassAtOrigin source situation)
    (exterior : framework.exteriorOfPointMass situation source)
    (lineElement :
      framework.exactLineElementObtainedAt metric situation)
    (free : framework.freeTestWorldlineAt worldline situation)
    :
    (framework.selectedVacuumMetricDynamicsContext
      metric worldline situation)
      |>.TheoryModelGroundingAt
        (framework.selectedVacuumMetricDynamicsInterpretation
          source metric worldline situation)
        .exteriorPointMass situation
          (framework.selectedVacuumMetricDynamicsModel
            metric worldline situation) := by
  let model :=
    framework.selectedVacuumMetricDynamicsModel
      metric worldline situation
  have theoryUse :
      (framework.selectedVacuumMetricDynamicsInterpretation
        source metric worldline situation)
        |>.theoryUsesMetricModel
          .exteriorPointMass model :=
    ⟨rfl, physical, governed, free⟩
  have represents :
      (framework.selectedVacuumMetricDynamicsInterpretation
        source metric worldline situation)
        |>.metricModelRepresentsWorld
          model situation :=
    ⟨rfl, pointMass, exterior, lineElement, free⟩
  apply
    (framework.selectedVacuumMetricDynamicsContext
      metric worldline situation)
      |>.theory_model_inputs_establish_grounding
        (framework.selectedVacuumMetricDynamicsInterpretation
          source metric worldline situation)
  · exact
      (framework
        |>.exterior_metric_inputs_realize_shared_selected_vacuum_metric_setup
          metric worldline situation physical relevant notFixed vacuum free).1
  · exact
      (framework
        |>.exterior_metric_inputs_realize_shared_selected_vacuum_metric_setup
          metric worldline situation physical relevant notFixed vacuum free).2
  · exact theoryUse
  · exact represents
  · intro _claim modelConclusion
    exact ⟨rfl, modelConclusion⟩
  · intro _claim modelConclusion
    exact ⟨rfl, modelConclusion⟩

/--
Schwarzschild's exact solution and orbital calculation establish the shared
vacuum metric dynamics together with its explicit theory/world grounding.
-/
theorem exact_vacuum_solution_and_orbit_establish_theory_model_grounded_dynamics
    (framework : PointMassFramework T)
    (metric : T.Metric) (source : T.Source)
    (worldline : T.Worldline) (situation : T.Situation)
    (solution :
      framework.ExactPointMassSolutionAt metric source situation)
    (free : framework.freeTestWorldlineAt worldline situation)
    (calculation :
      framework.OrbitalGeodesicCalculation metric worldline situation) :
    (framework.selectedVacuumMetricDynamicsContext
      metric worldline situation)
      |>.TheoryModelGroundedVacuumMetricDynamicsAt
        (framework.selectedVacuumMetricDynamicsInterpretation
          source metric worldline situation)
        .exteriorPointMass situation
          (framework.selectedVacuumMetricDynamicsModel
            metric worldline situation) := by
  have established :=
    framework.exact_vacuum_solution_and_orbit_realize_shared_metric_dynamics
      metric source worldline situation solution free calculation
  exact
    (framework.selectedVacuumMetricDynamicsContext
      metric worldline situation)
      |>.established_dynamics_and_grounding_establish_theory_model_grounded_dynamics
        (framework.selectedVacuumMetricDynamicsInterpretation
          source metric worldline situation)
        established
        (framework
          |>.exterior_metric_model_inputs_establish_theory_model_grounding
            metric source worldline situation solution.1 solution.2.1
              solution.2.2.1 solution.2.2.2.2.2.2.1
              solution.2.2.2.1 solution.2.2.2.2.1
              solution.2.2.2.2.2.1
              solution.2.2.2.2.2.2.2.2.1 free)

theorem grounded_exact_metric_dynamics_transfers_every_shared_claim
    (framework : PointMassFramework T)
    (metric : T.Metric) (source : T.Source)
    (worldline : T.Worldline) (situation : T.Situation)
    (grounded :
      (framework.selectedVacuumMetricDynamicsContext
        metric worldline situation)
        |>.TheoryModelGroundedVacuumMetricDynamicsAt
          (framework.selectedVacuumMetricDynamicsInterpretation
            source metric worldline situation)
          .exteriorPointMass situation
            (framework.selectedVacuumMetricDynamicsModel
              metric worldline situation)) :
    ∀ claim : VacuumMetricDynamicsClaim,
      ((framework.selectedVacuumMetricDynamicsContext
          metric worldline situation
          |>.toTheoryModelContext
            (framework.selectedVacuumMetricDynamicsInterpretation
              source metric worldline situation))
          |>.theoryEntails
            (vacuumMetricTheoryAt
              SchwarzschildVacuumTheory.exteriorPointMass
              (framework.selectedVacuumMetricDynamicsModel
                metric worldline situation))
            claim ()) ∧
        ((framework.selectedVacuumMetricDynamicsContext
          metric worldline situation
          |>.toTheoryModelContext
            (framework.selectedVacuumMetricDynamicsInterpretation
              source metric worldline situation))
          |>.trueIn
            (vacuumMetricWorldAt
              situation
                (framework.selectedVacuumMetricDynamicsModel
                  metric worldline situation))
            claim ()) :=
  (framework.selectedVacuumMetricDynamicsContext
    metric worldline situation)
    |>.grounded_dynamics_transfers_all_metric_claims_to_theory_and_world
      grounded

namespace Countermodels

structure ReducedLineElementFormulaModel where
  selectedCoefficientCount : Nat
  massParameterValue : Real
  arealRadiusValue : Real
  reportedTimeCoefficientValue : Real

def hasNamedExactLineElement
    (model : ReducedLineElementFormulaModel) : Prop :=
  0 < model.selectedCoefficientCount ∧
    0 < model.arealRadiusValue

noncomputable def namedLineElementWithoutEquationFourteen :
    ReducedLineElementFormulaModel where
  selectedCoefficientCount := 4
  massParameterValue := 0
  arealRadiusValue := 1
  reportedTimeCoefficientValue := 0

/-- A named exact-line-element result does not determine Schwarzschild's
equation-(14) coefficient values. The finite witness keeps the label while
assigning zero to a time coefficient whose displayed value at alpha = 0 and
R = 1 is one. -/
theorem named_exact_line_element_does_not_supply_equation_fourteen_formula :
    hasNamedExactLineElement namedLineElementWithoutEquationFourteen ∧
      ¬(namedLineElementWithoutEquationFourteen.reportedTimeCoefficientValue =
        equationFourteenTimeCoefficientValue
          namedLineElementWithoutEquationFourteen.massParameterValue
          namedLineElementWithoutEquationFourteen.arealRadiusValue) := by
  norm_num [hasNamedExactLineElement,
    namedLineElementWithoutEquationFourteen,
    equationFourteenTimeCoefficientValue]

structure ReducedFiniteMetricApproximationModel where
  finiteOrderMetricCoefficientValue : Int
  continuityConstantValue : Int
deriving DecidableEq

def sameFiniteApproximation
    (model : ReducedFiniteMetricApproximationModel) : Prop :=
  model.finiteOrderMetricCoefficientValue = 1

def firstFiniteMetricCandidate :
    ReducedFiniteMetricApproximationModel where
  finiteOrderMetricCoefficientValue := 1
  continuityConstantValue := 0

def secondFiniteMetricCandidate :
    ReducedFiniteMetricApproximationModel where
  finiteOrderMetricCoefficientValue := 1
  continuityConstantValue := 1

theorem finite_order_agreement_does_not_identify_an_exact_metric :
    sameFiniteApproximation firstFiniteMetricCandidate ∧
      sameFiniteApproximation secondFiniteMetricCandidate ∧
        firstFiniteMetricCandidate ≠ secondFiniteMetricCandidate := by
  norm_num [sameFiniteApproximation, firstFiniteMetricCandidate,
    secondFiniteMetricCandidate]

end Countermodels

end PointMassFramework

end PhysicsLogic.Papers.Schwarzschild1916
