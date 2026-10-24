import PhysicsLogic.Paradigm.EquivalencePrinciples
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Framework.BodyDependentSelfGravityResponse
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Nordtvedt's 1968 Massive-Body Equivalence Paper

This module parses the logic of Nordtvedt's original calculation of the
external acceleration of self-gravitating bodies in a general metric theory.

The paper assumes geodesic motion only for sufficiently small mass elements.
It then calculates the motion of composite massive systems.  The general
metric expansion, two-body reduction, virial reduction, and Brans-Dicke
coefficient calculation remain explicit proposition-valued hypotheses.  Lean
checks the deductions from those outputs while preserving the distinction
between test-body equivalence, stationary massive-body cancellation, and the
unresolved interpretation of oscillatory nonstationary terms.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Nordtvedt1968

open PhysicsLogic.Paradigm
open PhysicsLogic.Framework

universe u

inductive NordtvedtSelfGravityTheory where
  | bransDickeMassiveBody
deriving DecidableEq, Repr

inductive NordtvedtSelfGravityWorld where
  | selectedMassiveBodyInExternalField
deriving DecidableEq, Repr

/-- Nordtvedt's paper-local source of body-dependent gravitational response. -/
inductive NordtvedtSelfGravityDerivation where
  | generalMetricExpansionStationaryBoundSystemAverageAndBransDickeEvaluation
deriving DecidableEq, Repr

/-- The four metric coefficients entering Nordtvedt's first stationary
cancellation condition. -/
inductive StationaryMetricCoefficient where
  | beta
  | gamma
  | delta
  | lambda
deriving DecidableEq, Repr

/--
Journal p. 1022, equation (40), retained as the printed scalar coefficient
relation rather than a name-only Brans-Dicke cancellation failure:

`(8 delta - 4 beta - 3 gamma - lambda)_BD = -1 / (2 + omega)`.

The earlier equation (39a) says that this same combination must vanish for
stationary massive-body equivalence. The appendix calculation assigning the
individual coefficients remains imported physics; Lean checks the displayed
nonvanishing consequence of equation (40).
-/
structure EquationFortyCoefficientFormulaReadout where
  betaValue : Real
  gammaValue : Real
  deltaValue : Real
  lambdaValue : Real
  omegaValue : Real
  firstCancellationCombinationValue : Real

namespace EquationFortyCoefficientFormulaReadout

/-- Equation (40)'s Brans-Dicke denominator is defined. -/
def FormulaDomainAt
    (readout : EquationFortyCoefficientFormulaReadout) : Prop :=
  2 + readout.omegaValue ≠ 0

/-- Journal p. 1022, equation (39a)'s first cancellation combination. -/
def FirstCancellationCombinationAt
    (readout : EquationFortyCoefficientFormulaReadout) : Prop :=
  readout.firstCancellationCombinationValue =
    8 * readout.deltaValue - 4 * readout.betaValue -
      3 * readout.gammaValue - readout.lambdaValue

/-- Journal p. 1022, equation (40), for the Brans-Dicke coefficients. -/
def EquationFortyAt
    (readout : EquationFortyCoefficientFormulaReadout) : Prop :=
  readout.firstCancellationCombinationValue =
    -(1 / (2 + readout.omegaValue))

def SourceFormulaAt
    (readout : EquationFortyCoefficientFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.FirstCancellationCombinationAt /\
      readout.EquationFortyAt

def FirstCancellationCombinationNonzeroAt
    (readout : EquationFortyCoefficientFormulaReadout) : Prop :=
  readout.firstCancellationCombinationValue ≠ 0

/--
Because equation (40) has numerator `-1`, a defined Brans-Dicke denominator
cannot satisfy the zero condition required by equation (39a).
-/
theorem equation_forty_forces_nonzero_first_cancellation_combination
    (readout : EquationFortyCoefficientFormulaReadout)
    (formula : readout.SourceFormulaAt) :
    readout.FirstCancellationCombinationNonzeroAt := by
  rcases formula with
    ⟨denominatorNonzero, _combination, equationForty⟩
  intro zeroCombination
  have reciprocalZero :
      (1 : Real) / (2 + readout.omegaValue) = 0 := by
    apply neg_eq_zero.mp
    calc
      -(1 / (2 + readout.omegaValue)) =
          readout.firstCancellationCombinationValue :=
            equationForty.symm
      _ = 0 := zeroCombination
  exact (div_ne_zero (by norm_num) denominatorNonzero) reciprocalZero

/--
A defined, nonzero first cancellation combination is meaningful evidence for
a stationary anomaly, but it need not equal the particular Brans-Dicke
reciprocal printed in equation (40).
-/
def namedBransDickeCancellationFailure
    (readout : EquationFortyCoefficientFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.FirstCancellationCombinationAt /\
      readout.FirstCancellationCombinationNonzeroAt

noncomputable def wrongNamedEquationFortyReadout :
    EquationFortyCoefficientFormulaReadout where
  betaValue := 0
  gammaValue := 0
  deltaValue := 1 / 8
  lambdaValue := 0
  omegaValue := 0
  firstCancellationCombinationValue := 1

/--
A named Brans-Dicke cancellation failure can keep a nonzero combination while
falsifying the printed equation (40).
-/
theorem named_brans_dicke_failure_does_not_supply_equation_forty :
    namedBransDickeCancellationFailure wrongNamedEquationFortyReadout /\
      Not wrongNamedEquationFortyReadout.SourceFormulaAt := by
  constructor
  · norm_num [namedBransDickeCancellationFailure, FormulaDomainAt,
      FirstCancellationCombinationAt,
      FirstCancellationCombinationNonzeroAt,
      wrongNamedEquationFortyReadout]
    rfl
  · intro formula
    unfold SourceFormulaAt at formula
    rcases formula with ⟨_domain, _combination, equationForty⟩
    unfold EquationFortyAt at equationForty
    norm_num [wrongNamedEquationFortyReadout] at equationForty

end EquationFortyCoefficientFormulaReadout

/--
Journal p. 1017, equation (3), applied to the selected test body and massive
body in the same external field. The original equation is vector-valued:

`d^2 x / dt^2 = (m_g / m_i) g`.

The readout keeps all three spatial components as real-valued functions and
marks one nonzero field component used to compare the two accelerations. The
unit test-body ratio and the nonunit Brans-Dicke massive-body ratio are the
paper-local inputs from the geodesic calibration and journal p. 1022,
equation (40); Lean checks the displayed equation-(3) consequence without
reconstructing Nordtvedt's metric calculation.
-/
structure EquationThreeResponseFormulaReadout where
  selectedComponent : Fin 3
  testRatioValue : Real
  massiveBodyRatioValue : Real
  newtonianFieldComponentValueAt : Fin 3 -> Real
  testAccelerationComponentValueAt : Fin 3 -> Real
  massiveBodyAccelerationComponentValueAt : Fin 3 -> Real

namespace EquationThreeResponseFormulaReadout

/-- The selected external field has a component on which ratio differences
can be operationally compared. -/
def FormulaDomainAt
    (readout : EquationThreeResponseFormulaReadout) : Prop :=
  readout.newtonianFieldComponentValueAt readout.selectedComponent ≠ 0

/-- The small test body supplies the unit reference ratio. -/
def UnitTestRatioAt
    (readout : EquationThreeResponseFormulaReadout) : Prop :=
  readout.testRatioValue = 1

/-- Journal p. 1017, equation (3), for the selected test body. -/
def TestBodyEquationThreeAt
    (readout : EquationThreeResponseFormulaReadout) : Prop :=
  forall component : Fin 3,
    readout.testAccelerationComponentValueAt component =
      readout.testRatioValue *
        readout.newtonianFieldComponentValueAt component

/-- Journal p. 1017, equation (3), for the selected massive body. -/
def MassiveBodyEquationThreeAt
    (readout : EquationThreeResponseFormulaReadout) : Prop :=
  forall component : Fin 3,
    readout.massiveBodyAccelerationComponentValueAt component =
      readout.massiveBodyRatioValue *
        readout.newtonianFieldComponentValueAt component

/--
Journal p. 1022, equation (40), supplies a Brans-Dicke massive-body response
that is not the unit test-body response.
-/
def BransDickeNonunitRatioAt
    (readout : EquationThreeResponseFormulaReadout) : Prop :=
  readout.massiveBodyRatioValue ≠ 1

/--
The selected value-level equation-(3)/(40) package. It is intentionally a
paper-local componentwise shadow of the printed vector identity, not a
generic theorem about all metric theories.
-/
def SourceFormulaAt
    (readout : EquationThreeResponseFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.UnitTestRatioAt /\
      readout.TestBodyEquationThreeAt /\
        readout.MassiveBodyEquationThreeAt /\
          readout.BransDickeNonunitRatioAt

def SelectedAccelerationComponentsDifferAt
    (readout : EquationThreeResponseFormulaReadout) : Prop :=
  readout.testAccelerationComponentValueAt readout.selectedComponent ≠
    readout.massiveBodyAccelerationComponentValueAt readout.selectedComponent

/--
On a nonzero selected field component, equation (3) converts the nonunit
Brans-Dicke response into an actual acceleration difference.
-/
theorem source_formula_forces_distinct_selected_acceleration_components
    (readout : EquationThreeResponseFormulaReadout)
    (formula : readout.SourceFormulaAt) :
    readout.SelectedAccelerationComponentsDifferAt := by
  rcases formula with
    ⟨fieldNonzero, unitTestRatio, testEquation, massiveEquation,
      massiveNonunit⟩
  intro equalAcceleration
  apply massiveNonunit
  have equalProducts :
      readout.testRatioValue *
          readout.newtonianFieldComponentValueAt readout.selectedComponent =
        readout.massiveBodyRatioValue *
          readout.newtonianFieldComponentValueAt readout.selectedComponent := by
    calc
      readout.testRatioValue *
          readout.newtonianFieldComponentValueAt readout.selectedComponent =
          readout.testAccelerationComponentValueAt
            readout.selectedComponent := by
              symm
              exact testEquation readout.selectedComponent
      _ = readout.massiveBodyAccelerationComponentValueAt
            readout.selectedComponent := equalAcceleration
      _ = readout.massiveBodyRatioValue *
          readout.newtonianFieldComponentValueAt readout.selectedComponent :=
            massiveEquation readout.selectedComponent
  have equalRatios :
      readout.testRatioValue = readout.massiveBodyRatioValue :=
    mul_right_cancel₀ fieldNonzero equalProducts
  calc
    readout.massiveBodyRatioValue = readout.testRatioValue :=
      equalRatios.symm
    _ = 1 := unitTestRatio

/--
A nonzero field component, unit test-body response, nonunit massive-body
response, and the massive-body equation can all hold while the test-body
component equation is wrong. The remaining equation-(3) relation is a real
obligation, not a bridge label.
-/
def namedEquationThreeResponseBridge
    (readout : EquationThreeResponseFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.UnitTestRatioAt /\
      readout.MassiveBodyEquationThreeAt /\
        readout.BransDickeNonunitRatioAt

def wrongNamedEquationThreeReadout : EquationThreeResponseFormulaReadout where
  selectedComponent := 0
  testRatioValue := 1
  massiveBodyRatioValue := 2
  newtonianFieldComponentValueAt := fun _ => 1
  testAccelerationComponentValueAt := fun _ => 0
  massiveBodyAccelerationComponentValueAt := fun _ => 2

/--
A proposition merely named after equation (3) can keep an incorrect
test-body acceleration, so the source formula cannot be replaced by a label.
-/
theorem named_equation_three_bridge_does_not_supply_source_formula :
    namedEquationThreeResponseBridge wrongNamedEquationThreeReadout /\
      Not wrongNamedEquationThreeReadout.SourceFormulaAt := by
  constructor
  · norm_num [namedEquationThreeResponseBridge, FormulaDomainAt,
      UnitTestRatioAt, MassiveBodyEquationThreeAt,
      BransDickeNonunitRatioAt, wrongNamedEquationThreeReadout]
  · intro formula
    unfold SourceFormulaAt at formula
    rcases formula with
      ⟨_domain, _unit, testEquation, _massiveEquation, _nonunit⟩
    unfold TestBodyEquationThreeAt at testEquation
    have impossible := testEquation (0 : Fin 3)
    norm_num [wrongNamedEquationThreeReadout] at impossible

end EquationThreeResponseFormulaReadout

structure MassiveBodyTypes where
  Body : Type u
  Theory : Type u
  MetricExpansion : Type u
  CoefficientSet : Type u
  Regime : Type u
  ExternalField : Type u
  Motion : Type u
  Observable : Type u
  Value : Type u
  Trial : Type u
  FallResult : Type u
  Place : Type u

/--
Paper-local physical vocabulary.  The structure contains selected physical
data and proposition-valued relations, but no proof fields.
-/
structure MassiveBodyFramework (T : MassiveBodyTypes) where
  testBody : T.Body
  twoBodySystem : T.Body
  gaseousSphere : T.Body
  einsteinTheory : T.Theory
  bransDickeTheory : T.Theory
  generalMetric : T.MetricExpansion
  einsteinCoefficients : T.CoefficientSet
  bransDickeCoefficients : T.CoefficientSet
  weakSlowRegime : T.Regime
  externalField : T.ExternalField
  circularStationaryMotion : T.Motion
  inclinedCircularMotion : T.Motion
  equilibriumSphereMotion : T.Motion
  ellipticalMotion : T.Motion
  pulsatingSphereMotion : T.Motion
  massRatioObservable : T.Observable
  oscillatoryAccelerationObservable : T.Observable
  unitRatio : T.Value
  selectedBransDickeResponse : T.Value
  zeroAverage : T.Value
  selectedTrial : T.Trial
  selectedPlace : T.Place
  bransDickeOmegaValue : Real
  equationFortyCoefficientFormulaReadout :
    EquationFortyCoefficientFormulaReadout
  equationThreeResponseFormulaReadout :
    EquationThreeResponseFormulaReadout

  equivalence :
    EquivalencePrinciples.ExtendedFreeFallContext
      T.Body T.Trial T.FallResult T.Place

  geometricMetricTheory : T.Theory -> Prop
  weakFieldSlowMotionRegime : T.Regime -> Prop
  smallMassElement : T.Body -> Prop
  selfGravitatingBody : T.Body -> Prop
  stationaryInternalStructure : T.Body -> T.Motion -> Prop
  bodyMovesBy : T.Body -> T.Motion -> T.Regime -> Prop
  bodyPlacedInExternalField :
    T.Body -> T.ExternalField -> T.Regime -> Prop
  followsMetricGeodesic : T.Body -> T.Theory -> T.Regime -> Prop
  configurationOscillatesRelativeToExternalSource :
    T.Body -> T.Motion -> T.ExternalField -> T.Regime -> Prop
  testElementGeodesicsSettleMassiveBodyUniversality : T.Regime -> Prop

  metricExpansionApplies :
    T.MetricExpansion -> T.Theory -> T.Regime -> Prop
  coefficientsDescribeMetric :
    T.CoefficientSet -> T.MetricExpansion -> T.Theory -> T.Regime -> Prop
  satisfiesNewtonianLimit : T.CoefficientSet -> Prop
  satisfiesStationaryCancellationA : T.CoefficientSet -> Prop
  satisfiesStationaryCancellationB : T.CoefficientSet -> Prop
  stationaryMetricCoefficientValueAt :
    T.CoefficientSet -> StationaryMetricCoefficient -> Real
  stationaryCancellationACombinationValueAt :
    T.CoefficientSet -> Real

  coordinateTimeCalibratedAtInfinity : T.Regime -> Prop
  orbitalRadiusCalibratedByRoundTripLightTime : T.Body -> T.Regime -> Prop
  sourceMassCalibratedBySmallTestBody : T.ExternalField -> T.Regime -> Prop
  observableMeasuresMassRatio :
    T.Observable -> T.Body -> T.Theory -> T.Regime -> Prop
  previouslyConstrainedMetricData : T.CoefficientSet -> Prop
  newlyProbedMetricCombination : T.CoefficientSet -> Prop

  gravitationalToInertialRatio :
    T.Body -> T.Theory -> T.Value -> T.Regime -> Prop
  responseRatioValueAt : T.Value -> Real
  newtonianExternalFieldComponentValueAt :
    T.ExternalField -> Fin 3 -> Real
  externalAccelerationComponentValueAt :
    T.Body -> T.ExternalField -> Fin 3 -> Real
  internalSelfGravityAffectsInertialMassAt :
    T.Body -> T.Theory -> T.Regime -> Prop
  gravitationalResponseCalculatedAt :
    T.Value -> T.Body -> T.Theory -> T.ExternalField -> T.Regime -> Prop
  responseValuesDistinguishedAt :
    T.Value -> T.Value -> T.Regime -> Prop
  anomalousAccelerationAttributedToResponseDifferenceAt :
    T.Value -> T.Value -> T.Observable -> T.Body -> T.Body ->
      T.ExternalField -> T.Regime -> Prop
  anomalousInverseSquareAcceleration :
    T.Body -> T.Theory -> T.Motion -> T.ExternalField -> T.Regime -> Prop
  oscillatoryAnomalousAcceleration :
    T.Body -> T.Theory -> T.Motion -> T.ExternalField ->
      T.Observable -> T.Regime -> Prop
  periodAverageOfObservable :
    T.Observable -> T.Motion -> T.Value -> T.Regime -> Prop
  coordinateIndependentEffectEstablished :
    T.Observable -> T.Motion -> T.Regime -> Prop

  virialEquilibriumUsed : T.Body -> T.Motion -> T.Regime -> Prop
  massiveBodyRatioTested :
    T.Observable -> T.Body -> T.Theory -> T.Regime -> Prop
  unitRatioImpliesSelectedFreeFallAgreement :
    T.Body -> T.Body -> T.Theory -> T.Regime -> Prop

namespace MassiveBodyFramework

variable {T : MassiveBodyTypes}

def PaperScope (framework : MassiveBodyFramework T) : Prop :=
  framework.geometricMetricTheory framework.einsteinTheory /\
    framework.geometricMetricTheory framework.bransDickeTheory /\
    framework.weakFieldSlowMotionRegime framework.weakSlowRegime /\
    framework.smallMassElement framework.testBody /\
    framework.selfGravitatingBody framework.twoBodySystem /\
    framework.selfGravitatingBody framework.gaseousSphere /\
    framework.bodyPlacedInExternalField
      framework.testBody framework.externalField framework.weakSlowRegime /\
    framework.bodyPlacedInExternalField
      framework.twoBodySystem framework.externalField framework.weakSlowRegime /\
    framework.bodyPlacedInExternalField
      framework.gaseousSphere framework.externalField framework.weakSlowRegime

def TestElementGeodesicPrinciple
    (framework : MassiveBodyFramework T) : Prop :=
  framework.smallMassElement framework.testBody ->
    forall theory,
      framework.geometricMetricTheory theory ->
        framework.followsMetricGeodesic
          framework.testBody theory framework.weakSlowRegime

/--
The paper's immediate test-particle equivalence statement interpreted as the
unit gravitational-to-inertial ratio used to calibrate massive-body motion.
-/
def TestElementGeodesicRealizesUnitRatio
    (framework : MassiveBodyFramework T) : Prop :=
  framework.followsMetricGeodesic
      framework.testBody framework.einsteinTheory framework.weakSlowRegime →
    framework.gravitationalToInertialRatio
      framework.testBody framework.einsteinTheory
        framework.unitRatio framework.weakSlowRegime

/--
The opening geodesic premise does not itself answer Nordtvedt's separate
massive-body question.
-/
def MassiveBodyQuestionAssessment
    (framework : MassiveBodyFramework T) : Prop :=
  Not (framework.testElementGeodesicsSettleMassiveBodyUniversality
    framework.weakSlowRegime)

/--
The paper opens the massive-body question rather than building its answer into
the geodesic premise for test elements.
-/
def MassiveBodyQuestionRemainsOpen
    (framework : MassiveBodyFramework T) : Prop :=
  (forall theory,
      framework.geometricMetricTheory theory ->
        framework.followsMetricGeodesic
          framework.testBody theory framework.weakSlowRegime) /\
    Not (framework.testElementGeodesicsSettleMassiveBodyUniversality
      framework.weakSlowRegime)

theorem geodesic_test_element_scope_keeps_massive_body_question_open
    (framework : MassiveBodyFramework T)
    (scope : framework.PaperScope)
    (geodesic : framework.TestElementGeodesicPrinciple)
    (notSettled : framework.MassiveBodyQuestionAssessment) :
    framework.MassiveBodyQuestionRemainsOpen := by
  exact ⟨geodesic scope.2.2.2.1, notSettled⟩

def OperationalRatioSetup
    (framework : MassiveBodyFramework T) : Prop :=
  framework.coordinateTimeCalibratedAtInfinity framework.weakSlowRegime /\
    framework.orbitalRadiusCalibratedByRoundTripLightTime
      framework.twoBodySystem framework.weakSlowRegime /\
    framework.sourceMassCalibratedBySmallTestBody
      framework.externalField framework.weakSlowRegime /\
    framework.observableMeasuresMassRatio
      framework.massRatioObservable framework.twoBodySystem
        framework.einsteinTheory framework.weakSlowRegime

def GeneralMetricCalculation
    (framework : MassiveBodyFramework T) : Prop :=
  framework.PaperScope ->
    framework.OperationalRatioSetup ->
      framework.metricExpansionApplies
          framework.generalMetric framework.einsteinTheory
            framework.weakSlowRegime /\
        framework.metricExpansionApplies
          framework.generalMetric framework.bransDickeTheory
            framework.weakSlowRegime /\
        framework.coefficientsDescribeMetric
          framework.einsteinCoefficients framework.generalMetric
            framework.einsteinTheory framework.weakSlowRegime /\
        framework.satisfiesNewtonianLimit framework.einsteinCoefficients /\
        framework.previouslyConstrainedMetricData
          framework.einsteinCoefficients /\
        framework.newlyProbedMetricCombination
          framework.einsteinCoefficients

theorem operational_mass_ratio_calibration_probes_new_metric_combination
    (framework : MassiveBodyFramework T)
    (scope : framework.PaperScope)
    (setup : framework.OperationalRatioSetup)
    (calculation : framework.GeneralMetricCalculation) :
    framework.metricExpansionApplies
        framework.generalMetric framework.einsteinTheory
          framework.weakSlowRegime /\
      framework.metricExpansionApplies
        framework.generalMetric framework.bransDickeTheory
          framework.weakSlowRegime /\
      framework.coefficientsDescribeMetric
        framework.einsteinCoefficients framework.generalMetric
          framework.einsteinTheory framework.weakSlowRegime /\
      framework.previouslyConstrainedMetricData
        framework.einsteinCoefficients /\
      framework.newlyProbedMetricCombination
        framework.einsteinCoefficients := by
  have result := calculation scope setup
  exact
    ⟨result.1, result.2.1, result.2.2.1,
      result.2.2.2.2.1, result.2.2.2.2.2⟩

def BransDickeCoefficientCalculation
    (framework : MassiveBodyFramework T) : Prop :=
  framework.metricExpansionApplies
      framework.generalMetric framework.bransDickeTheory
        framework.weakSlowRegime ->
    framework.coefficientsDescribeMetric
        framework.bransDickeCoefficients framework.generalMetric
          framework.bransDickeTheory framework.weakSlowRegime /\
      framework.satisfiesNewtonianLimit framework.bransDickeCoefficients /\
      Not (framework.satisfiesStationaryCancellationA
        framework.bransDickeCoefficients
      )

/--
The printed equation-(40) readout is attached to the exact selected
Brans-Dicke coefficient set and theory parameter. The four coefficient maps
keep the literal combination tied to the physical coefficients rather than
letting an unrelated real tuple satisfy the formula.
-/
def EquationFortyFormulaReadoutRepresentsSelectedPhysicsAt
    (framework : MassiveBodyFramework T) : Prop :=
  let readout := framework.equationFortyCoefficientFormulaReadout
  readout.betaValue =
      framework.stationaryMetricCoefficientValueAt
        framework.bransDickeCoefficients .beta /\
    readout.gammaValue =
      framework.stationaryMetricCoefficientValueAt
        framework.bransDickeCoefficients .gamma /\
      readout.deltaValue =
        framework.stationaryMetricCoefficientValueAt
          framework.bransDickeCoefficients .delta /\
        readout.lambdaValue =
          framework.stationaryMetricCoefficientValueAt
            framework.bransDickeCoefficients .lambda /\
          readout.omegaValue = framework.bransDickeOmegaValue /\
            readout.firstCancellationCombinationValue =
              framework.stationaryCancellationACombinationValueAt
                framework.bransDickeCoefficients

/-- The selected Brans-Dicke coefficient calculation retains equations
(39a) and (40) as value-level logic. -/
def SelectedEquationFortyCoefficientFormulaAt
    (framework : MassiveBodyFramework T) : Prop :=
  framework.EquationFortyFormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.equationFortyCoefficientFormulaReadout.SourceFormulaAt

theorem selected_equation_forty_formula_retains_printed_combination
    (framework : MassiveBodyFramework T)
    (formula : framework.SelectedEquationFortyCoefficientFormulaAt) :
    framework.equationFortyCoefficientFormulaReadout
      |>.FirstCancellationCombinationAt :=
  formula.2.2.1

theorem selected_equation_forty_formula_forces_nonzero_combination
    (framework : MassiveBodyFramework T)
    (formula : framework.SelectedEquationFortyCoefficientFormulaAt) :
    framework.equationFortyCoefficientFormulaReadout
      |>.FirstCancellationCombinationNonzeroAt :=
  framework.equationFortyCoefficientFormulaReadout
    |>.equation_forty_forces_nonzero_first_cancellation_combination
      formula.2

/--
The paper-local semantic bridge from the nonzero displayed coefficient
combination to failure of equation (39a)'s stationary cancellation condition.
The numerical equation and this physical identification remain separate.
-/
def EquationFortyFailureBridge
    (framework : MassiveBodyFramework T) : Prop :=
  (framework.equationFortyCoefficientFormulaReadout
      |>.FirstCancellationCombinationNonzeroAt) ->
    Not (framework.satisfiesStationaryCancellationA
      framework.bransDickeCoefficients)

theorem selected_equation_forty_formula_establishes_cancellation_failure
    (framework : MassiveBodyFramework T)
    (formula : framework.SelectedEquationFortyCoefficientFormulaAt)
    (bridge : framework.EquationFortyFailureBridge) :
    Not (framework.satisfiesStationaryCancellationA
      framework.bransDickeCoefficients) :=
  bridge
    (framework.selected_equation_forty_formula_forces_nonzero_combination
      formula)

theorem appendix_calculation_exposes_brans_dicke_cancellation_failure
    (framework : MassiveBodyFramework T)
    (metricApplies :
      framework.metricExpansionApplies
        framework.generalMetric framework.bransDickeTheory
          framework.weakSlowRegime)
    (calculation : framework.BransDickeCoefficientCalculation)
    (equationFortyFormula :
      framework.SelectedEquationFortyCoefficientFormulaAt)
    (equationFortyBridge : framework.EquationFortyFailureBridge) :
    framework.coefficientsDescribeMetric
        framework.bransDickeCoefficients framework.generalMetric
          framework.bransDickeTheory framework.weakSlowRegime /\
      Not (framework.satisfiesStationaryCancellationA
        framework.bransDickeCoefficients) := by
  let result := calculation metricApplies
  exact
    ⟨result.1,
      framework.selected_equation_forty_formula_establishes_cancellation_failure
        equationFortyFormula equationFortyBridge⟩

def StationaryTwoBodySetup
    (framework : MassiveBodyFramework T) : Prop :=
  framework.selfGravitatingBody framework.twoBodySystem /\
    framework.stationaryInternalStructure
      framework.twoBodySystem framework.circularStationaryMotion /\
    framework.bodyMovesBy
      framework.twoBodySystem framework.circularStationaryMotion
        framework.weakSlowRegime /\
    framework.bodyPlacedInExternalField
      framework.twoBodySystem framework.externalField framework.weakSlowRegime

/--
Exact logical output of the section-V calculation.  The displayed metric
coefficient combinations are represented by the two cancellation predicates.
-/
def StationaryTwoBodyAccelerationCalculation
    (framework : MassiveBodyFramework T) : Prop :=
  framework.StationaryTwoBodySetup ->
    framework.coefficientsDescribeMetric
        framework.einsteinCoefficients framework.generalMetric
          framework.einsteinTheory framework.weakSlowRegime ->
    framework.coefficientsDescribeMetric
        framework.bransDickeCoefficients framework.generalMetric
          framework.bransDickeTheory framework.weakSlowRegime ->
    framework.satisfiesStationaryCancellationA
        framework.einsteinCoefficients /\
      framework.satisfiesStationaryCancellationB
        framework.einsteinCoefficients /\
      (framework.satisfiesStationaryCancellationA
          framework.einsteinCoefficients ->
        framework.satisfiesStationaryCancellationB
            framework.einsteinCoefficients ->
          framework.gravitationalToInertialRatio
            framework.twoBodySystem framework.einsteinTheory
              framework.unitRatio framework.weakSlowRegime) /\
      (Not (framework.satisfiesStationaryCancellationA
          framework.bransDickeCoefficients) ->
        framework.anomalousInverseSquareAcceleration
          framework.twoBodySystem framework.bransDickeTheory
            framework.circularStationaryMotion framework.externalField
              framework.weakSlowRegime)

theorem stationary_two_body_calculation_separates_einstein_cancellation_from_brans_dicke_anomaly
    (framework : MassiveBodyFramework T)
    (setup : framework.StationaryTwoBodySetup)
    (einsteinMetric :
      framework.coefficientsDescribeMetric
        framework.einsteinCoefficients framework.generalMetric
          framework.einsteinTheory framework.weakSlowRegime)
    (bransDickeMetric :
      framework.coefficientsDescribeMetric
        framework.bransDickeCoefficients framework.generalMetric
          framework.bransDickeTheory framework.weakSlowRegime)
    (bransDickeFailure :
      Not (framework.satisfiesStationaryCancellationA
        framework.bransDickeCoefficients))
    (calculation : framework.StationaryTwoBodyAccelerationCalculation) :
    framework.gravitationalToInertialRatio
        framework.twoBodySystem framework.einsteinTheory
          framework.unitRatio framework.weakSlowRegime /\
      framework.anomalousInverseSquareAcceleration
        framework.twoBodySystem framework.bransDickeTheory
          framework.circularStationaryMotion framework.externalField
            framework.weakSlowRegime := by
  have result := calculation setup einsteinMetric bransDickeMetric
  exact ⟨result.2.2.1 result.1 result.2.1,
    result.2.2.2 bransDickeFailure⟩

def BransDickeSelfGravityResponseSetup
    (framework : MassiveBodyFramework T) : Prop :=
  framework.weakFieldSlowMotionRegime framework.weakSlowRegime ∧
    framework.smallMassElement framework.testBody ∧
      framework.bodyPlacedInExternalField
        framework.testBody framework.externalField
          framework.weakSlowRegime ∧
        framework.followsMetricGeodesic
          framework.testBody framework.bransDickeTheory
            framework.weakSlowRegime ∧
          framework.StationaryTwoBodySetup ∧
            framework.internalSelfGravityAffectsInertialMassAt
              framework.twoBodySystem framework.bransDickeTheory
                framework.weakSlowRegime

/--
The paper's test-particle/massive-body comparison occupies one actual
external-field trial.  Distinctness and both physical classifications are
kept explicit rather than inferred from the names of the selected bodies.

Source: journal p. 1017, introduction and eqs. (2)-(3).
-/
def BransDickeExtendedFreeFallScope
    (framework : MassiveBodyFramework T) : Prop :=
  framework.testBody ≠ framework.twoBodySystem ∧
    framework.equivalence.testBody framework.testBody ∧
      framework.equivalence.selfGravitatingBody framework.twoBodySystem ∧
        framework.equivalence.trialAt
          framework.selectedTrial framework.selectedPlace

/--
The real-valued equation-(3) readout is attached to the exact selected test
body, self-gravitating binary, external field, unit response, and
Brans-Dicke response. This prevents an unrelated tuple of real numbers from
standing in for Nordtvedt's selected comparison.
-/
def EquationThreeFormulaReadoutRepresentsSelectedPhysicsAt
    (framework : MassiveBodyFramework T) : Prop :=
  let readout := framework.equationThreeResponseFormulaReadout
  readout.testRatioValue =
      framework.responseRatioValueAt framework.unitRatio /\
    readout.massiveBodyRatioValue =
      framework.responseRatioValueAt framework.selectedBransDickeResponse /\
      readout.newtonianFieldComponentValueAt =
        framework.newtonianExternalFieldComponentValueAt
          framework.externalField /\
        readout.testAccelerationComponentValueAt =
          framework.externalAccelerationComponentValueAt
            framework.testBody framework.externalField /\
          readout.massiveBodyAccelerationComponentValueAt =
            framework.externalAccelerationComponentValueAt
              framework.twoBodySystem framework.externalField

/-- The selected test/massive-body comparison retains equation (3) together
with the p. 1022 nonunit-response content as value-level logic. -/
def SelectedEquationThreeResponseFormulaAt
    (framework : MassiveBodyFramework T) : Prop :=
  framework.EquationThreeFormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.equationThreeResponseFormulaReadout.SourceFormulaAt

theorem selected_equation_three_formula_retains_both_acceleration_equations
    (framework : MassiveBodyFramework T)
    (formula : framework.SelectedEquationThreeResponseFormulaAt) :
    framework.equationThreeResponseFormulaReadout.TestBodyEquationThreeAt /\
      framework.equationThreeResponseFormulaReadout.MassiveBodyEquationThreeAt :=
  ⟨formula.2.2.2.1, formula.2.2.2.2.1⟩

theorem selected_equation_three_formula_forces_selected_acceleration_difference
    (framework : MassiveBodyFramework T)
    (formula : framework.SelectedEquationThreeResponseFormulaAt) :
    framework.equationThreeResponseFormulaReadout
      |>.SelectedAccelerationComponentsDifferAt :=
  framework.equationThreeResponseFormulaReadout
    |>.source_formula_forces_distinct_selected_acceleration_components
      formula.2

def BransDickeBodyResponseCalculation
    (framework : MassiveBodyFramework T) : Prop :=
  framework.followsMetricGeodesic
      framework.testBody framework.bransDickeTheory
        framework.weakSlowRegime →
    framework.anomalousInverseSquareAcceleration
        framework.twoBodySystem framework.bransDickeTheory
          framework.circularStationaryMotion framework.externalField
            framework.weakSlowRegime →
      framework.gravitationalResponseCalculatedAt
        framework.unitRatio framework.testBody framework.bransDickeTheory
          framework.externalField framework.weakSlowRegime ∧
        framework.gravitationalResponseCalculatedAt
          framework.selectedBransDickeResponse framework.twoBodySystem
            framework.bransDickeTheory framework.externalField
              framework.weakSlowRegime ∧
        framework.responseValuesDistinguishedAt
          framework.unitRatio framework.selectedBransDickeResponse
            framework.weakSlowRegime

/--
Equation (3) identifies the measured external acceleration with the
gravitational-to-inertial response ratio.  This bridge records the exact
logical output needed to turn the two distinguished calculated responses
into unequal free-fall results in the selected trial.

Source: journal p. 1017, eq. (3), together with p. 1022, eq. (40).
-/
def BransDickeResponseDifferenceRealizesSelectedFreeFallDifference
    (framework : MassiveBodyFramework T) : Prop :=
  framework.gravitationalResponseCalculatedAt
      framework.unitRatio framework.testBody framework.bransDickeTheory
        framework.externalField framework.weakSlowRegime →
    framework.gravitationalResponseCalculatedAt
        framework.selectedBransDickeResponse framework.twoBodySystem
          framework.bransDickeTheory framework.externalField
            framework.weakSlowRegime →
      framework.responseValuesDistinguishedAt
          framework.unitRatio framework.selectedBransDickeResponse
            framework.weakSlowRegime →
        framework.SelectedEquationThreeResponseFormulaAt →
          (framework.equationThreeResponseFormulaReadout
              |>.SelectedAccelerationComponentsDifferAt) →
            framework.equivalence.freeFallResult
                framework.testBody framework.selectedTrial ≠
              framework.equivalence.freeFallResult
                framework.twoBodySystem framework.selectedTrial

def BransDickeResponseInterpretation
    (framework : MassiveBodyFramework T) : Prop :=
  framework.anomalousInverseSquareAcceleration
      framework.twoBodySystem framework.bransDickeTheory
        framework.circularStationaryMotion framework.externalField
          framework.weakSlowRegime ->
    framework.anomalousAccelerationAttributedToResponseDifferenceAt
      framework.unitRatio framework.selectedBransDickeResponse
        framework.massRatioObservable framework.testBody
          framework.twoBodySystem framework.externalField
            framework.weakSlowRegime

/--
Nordtvedt's stationary Brans-Dicke calculation supplies an actual
test-particle/massive-body free-fall mismatch, not merely a named anomaly.
The response calculation and equation-(3) bridge remain explicit theorem
hypotheses.

Source: journal p. 1017 and p. 1022, especially eqs. (3) and (40).
-/
theorem stationary_brans_dicke_response_realizes_extended_free_fall_violation
    (framework : MassiveBodyFramework T)
    (setup : framework.BransDickeSelfGravityResponseSetup)
    (freeFallScope : framework.BransDickeExtendedFreeFallScope)
    (einsteinMetric :
      framework.coefficientsDescribeMetric
        framework.einsteinCoefficients framework.generalMetric
          framework.einsteinTheory framework.weakSlowRegime)
    (bransDickeMetric :
      framework.coefficientsDescribeMetric
        framework.bransDickeCoefficients framework.generalMetric
          framework.bransDickeTheory framework.weakSlowRegime)
    (bransDickeFailure :
      Not (framework.satisfiesStationaryCancellationA
        framework.bransDickeCoefficients))
    (stationaryCalculation :
      framework.StationaryTwoBodyAccelerationCalculation)
    (responseCalculation : framework.BransDickeBodyResponseCalculation)
    (equationThreeFormula :
      framework.SelectedEquationThreeResponseFormulaAt)
    (freeFallBridge :
      framework.BransDickeResponseDifferenceRealizesSelectedFreeFallDifference) :
    framework.equivalence.ExtendedFreeFallViolation := by
  have stationaryResult :=
    framework
      |>.stationary_two_body_calculation_separates_einstein_cancellation_from_brans_dicke_anomaly
        setup.2.2.2.2.1 einsteinMetric bransDickeMetric
          bransDickeFailure stationaryCalculation
  have responses :=
    responseCalculation setup.2.2.2.1 stationaryResult.2
  have accelerationDifference :=
    framework
      |>.selected_equation_three_formula_forces_selected_acceleration_difference
        equationThreeFormula
  exact
    ⟨framework.testBody, framework.twoBodySystem,
      framework.selectedTrial, framework.selectedPlace,
      freeFallScope.1, freeFallScope.2.1, freeFallScope.2.2.1,
      freeFallScope.2.2.2,
      freeFallBridge responses.1 responses.2.1 responses.2.2
        equationThreeFormula accelerationDifference⟩

theorem stationary_brans_dicke_response_refutes_strong_equivalence
    (framework : MassiveBodyFramework T)
    {NExperiment NFrame NPlace NResult : Type u}
    {GExperiment GFrame GPlace GResult : Type u}
    (nongravitational :
      EquivalencePrinciples.LocalNongravitationalExperimentContext
        NExperiment NFrame NPlace NResult)
    (gravitational :
      EquivalencePrinciples.LocalGravitationalExperimentContext
        GExperiment GFrame GPlace GResult)
    (violation : framework.equivalence.ExtendedFreeFallViolation) :
    ¬EquivalencePrinciples.StrongEquivalencePrinciple
      framework.equivalence nongravitational gravitational :=
  EquivalencePrinciples.extended_free_fall_violation_refutes_strong_equivalence
    framework.equivalence nongravitational gravitational violation

/--
The exact equivalence-principle status established by the stationary
Brans-Dicke route.  The witnessed mismatch supplies its own cross-class
comparison scope and excludes both the universal and nonvacuous extended
free-fall clauses.  A separate generic theorem carries that failure to any
explicitly supplied strong-equivalence composition.  The paper-local status
does not invent or assess the independent local-experiment context.

Source: journal p. 1017 and p. 1022, especially eqs. (3) and (40).
-/
def BransDickeMassiveBodyEquivalenceFailure
    (framework : MassiveBodyFramework T) : Prop :=
  framework.equivalence.ExtendedFreeFallViolation ∧
    framework.equivalence.ExtendedFreeFallComparisonScope ∧
      ¬framework.equivalence.UniversalFreeFallIncludingSelfGravity ∧
        ¬framework.equivalence.NonvacuousUniversalFreeFallIncludingSelfGravity

theorem witnessed_brans_dicke_mismatch_establishes_massive_body_equivalence_failure
    (framework : MassiveBodyFramework T)
    (violation : framework.equivalence.ExtendedFreeFallViolation) :
    framework.BransDickeMassiveBodyEquivalenceFailure :=
  ⟨violation,
    EquivalencePrinciples.extended_free_fall_violation_supplies_comparison_scope
      framework.equivalence violation,
    EquivalencePrinciples.extended_free_fall_violation_refutes_universal_free_fall_including_self_gravity
      framework.equivalence violation,
    EquivalencePrinciples.extended_free_fall_violation_refutes_nonvacuous_universal_free_fall_including_self_gravity
      framework.equivalence violation⟩

def EquilibriumGasSphereSetup
    (framework : MassiveBodyFramework T) : Prop :=
  framework.selfGravitatingBody framework.gaseousSphere /\
    framework.stationaryInternalStructure
      framework.gaseousSphere framework.equilibriumSphereMotion /\
    framework.bodyMovesBy
      framework.gaseousSphere framework.equilibriumSphereMotion
        framework.weakSlowRegime /\
    framework.virialEquilibriumUsed
      framework.gaseousSphere framework.equilibriumSphereMotion
        framework.weakSlowRegime

def GasSphereVirialCalculation
    (framework : MassiveBodyFramework T) : Prop :=
  framework.EquilibriumGasSphereSetup ->
    framework.coefficientsDescribeMetric
        framework.einsteinCoefficients framework.generalMetric
          framework.einsteinTheory framework.weakSlowRegime ->
    framework.coefficientsDescribeMetric
        framework.bransDickeCoefficients framework.generalMetric
          framework.bransDickeTheory framework.weakSlowRegime ->
    framework.satisfiesStationaryCancellationA
        framework.einsteinCoefficients ->
    framework.satisfiesStationaryCancellationB
        framework.einsteinCoefficients ->
    Not (framework.satisfiesStationaryCancellationA
        framework.bransDickeCoefficients) ->
      framework.massiveBodyRatioTested
          framework.massRatioObservable framework.gaseousSphere
            framework.einsteinTheory framework.weakSlowRegime /\
        framework.gravitationalToInertialRatio
          framework.gaseousSphere framework.einsteinTheory
            framework.unitRatio framework.weakSlowRegime /\
        framework.anomalousInverseSquareAcceleration
          framework.gaseousSphere framework.bransDickeTheory
            framework.equilibriumSphereMotion framework.externalField
              framework.weakSlowRegime

theorem virial_reduction_yields_theory_discriminating_massive_sphere_test
    (framework : MassiveBodyFramework T)
    (setup : framework.EquilibriumGasSphereSetup)
    (einsteinMetric :
      framework.coefficientsDescribeMetric
        framework.einsteinCoefficients framework.generalMetric
          framework.einsteinTheory framework.weakSlowRegime)
    (bransDickeMetric :
      framework.coefficientsDescribeMetric
        framework.bransDickeCoefficients framework.generalMetric
          framework.bransDickeTheory framework.weakSlowRegime)
    (einsteinA :
      framework.satisfiesStationaryCancellationA
        framework.einsteinCoefficients)
    (einsteinB :
      framework.satisfiesStationaryCancellationB
        framework.einsteinCoefficients)
    (bransDickeFailure :
      Not (framework.satisfiesStationaryCancellationA
        framework.bransDickeCoefficients))
    (calculation : framework.GasSphereVirialCalculation) :
    framework.massiveBodyRatioTested
        framework.massRatioObservable framework.gaseousSphere
          framework.einsteinTheory framework.weakSlowRegime /\
      framework.gravitationalToInertialRatio
        framework.gaseousSphere framework.einsteinTheory
          framework.unitRatio framework.weakSlowRegime /\
      framework.anomalousInverseSquareAcceleration
        framework.gaseousSphere framework.bransDickeTheory
          framework.equilibriumSphereMotion framework.externalField
            framework.weakSlowRegime :=
  calculation setup einsteinMetric bransDickeMetric
    einsteinA einsteinB bransDickeFailure

def SelectedTestAndMassiveFreeFallBridge
    (framework : MassiveBodyFramework T) : Prop :=
  framework.gravitationalToInertialRatio
      framework.testBody framework.einsteinTheory
        framework.unitRatio framework.weakSlowRegime →
    framework.gravitationalToInertialRatio
      framework.twoBodySystem framework.einsteinTheory
        framework.unitRatio framework.weakSlowRegime ->
      framework.gravitationalToInertialRatio
        framework.gaseousSphere framework.einsteinTheory
          framework.unitRatio framework.weakSlowRegime ->
        framework.unitRatioImpliesSelectedFreeFallAgreement
          framework.testBody framework.twoBodySystem
            framework.einsteinTheory framework.weakSlowRegime ->
          framework.unitRatioImpliesSelectedFreeFallAgreement
            framework.testBody framework.gaseousSphere
              framework.einsteinTheory framework.weakSlowRegime ->
            framework.equivalence.freeFallResult
                framework.testBody framework.selectedTrial =
              framework.equivalence.freeFallResult
                framework.twoBodySystem framework.selectedTrial ∧
              framework.equivalence.freeFallResult
                  framework.testBody framework.selectedTrial =
                framework.equivalence.freeFallResult
                  framework.gaseousSphere framework.selectedTrial

def TestTwoBodyFreeFallBridge
    (framework : MassiveBodyFramework T) : Prop :=
  framework.unitRatioImpliesSelectedFreeFallAgreement
    framework.testBody framework.twoBodySystem
      framework.einsteinTheory framework.weakSlowRegime

def TestSphereFreeFallBridge
    (framework : MassiveBodyFramework T) : Prop :=
  framework.unitRatioImpliesSelectedFreeFallAgreement
    framework.testBody framework.gaseousSphere
      framework.einsteinTheory framework.weakSlowRegime

theorem stationary_einstein_results_realize_selected_test_and_massive_free_fall_comparisons
    (framework : MassiveBodyFramework T)
    (testGeodesic :
      framework.followsMetricGeodesic
        framework.testBody framework.einsteinTheory framework.weakSlowRegime)
    (testRatioBridge : framework.TestElementGeodesicRealizesUnitRatio)
    (twoBody :
      framework.gravitationalToInertialRatio
        framework.twoBodySystem framework.einsteinTheory
          framework.unitRatio framework.weakSlowRegime)
    (sphere :
      framework.gravitationalToInertialRatio
        framework.gaseousSphere framework.einsteinTheory
          framework.unitRatio framework.weakSlowRegime)
    (testTwoBodyAgreement : framework.TestTwoBodyFreeFallBridge)
    (testSphereAgreement : framework.TestSphereFreeFallBridge)
    (bridge : framework.SelectedTestAndMassiveFreeFallBridge) :
    framework.equivalence.freeFallResult
        framework.testBody framework.selectedTrial =
      framework.equivalence.freeFallResult
        framework.twoBodySystem framework.selectedTrial ∧
      framework.equivalence.freeFallResult
          framework.testBody framework.selectedTrial =
        framework.equivalence.freeFallResult
          framework.gaseousSphere framework.selectedTrial :=
  bridge (testRatioBridge testGeodesic) twoBody sphere
    testTwoBodyAgreement testSphereAgreement

def NonstationarySetup
    (framework : MassiveBodyFramework T) : Prop :=
  framework.bodyMovesBy
      framework.twoBodySystem framework.inclinedCircularMotion
        framework.weakSlowRegime /\
    framework.bodyMovesBy
      framework.twoBodySystem framework.ellipticalMotion
        framework.weakSlowRegime /\
    framework.bodyMovesBy
      framework.gaseousSphere framework.pulsatingSphereMotion
        framework.weakSlowRegime /\
    framework.configurationOscillatesRelativeToExternalSource
      framework.twoBodySystem framework.inclinedCircularMotion
        framework.externalField framework.weakSlowRegime /\
    framework.configurationOscillatesRelativeToExternalSource
      framework.twoBodySystem framework.ellipticalMotion
        framework.externalField framework.weakSlowRegime /\
    framework.configurationOscillatesRelativeToExternalSource
      framework.gaseousSphere framework.pulsatingSphereMotion
        framework.externalField framework.weakSlowRegime

def OscillatoryZeroAverageResult
    (framework : MassiveBodyFramework T) : Prop :=
  framework.oscillatoryAnomalousAcceleration
      framework.twoBodySystem framework.einsteinTheory
        framework.inclinedCircularMotion framework.externalField
          framework.oscillatoryAccelerationObservable
            framework.weakSlowRegime /\
    framework.oscillatoryAnomalousAcceleration
      framework.twoBodySystem framework.einsteinTheory
        framework.ellipticalMotion framework.externalField
          framework.oscillatoryAccelerationObservable
            framework.weakSlowRegime /\
    framework.oscillatoryAnomalousAcceleration
      framework.gaseousSphere framework.einsteinTheory
        framework.pulsatingSphereMotion framework.externalField
          framework.oscillatoryAccelerationObservable
            framework.weakSlowRegime /\
    framework.periodAverageOfObservable
      framework.oscillatoryAccelerationObservable
        framework.inclinedCircularMotion framework.zeroAverage
          framework.weakSlowRegime /\
    framework.periodAverageOfObservable
      framework.oscillatoryAccelerationObservable
        framework.ellipticalMotion framework.zeroAverage
          framework.weakSlowRegime /\
    framework.periodAverageOfObservable
      framework.oscillatoryAccelerationObservable
        framework.pulsatingSphereMotion framework.zeroAverage
          framework.weakSlowRegime

def NonstationaryAccelerationCalculation
    (framework : MassiveBodyFramework T) : Prop :=
  framework.PaperScope ->
    framework.NonstationarySetup ->
      framework.OscillatoryZeroAverageResult

def CoordinateInterpretationRemainsOpen
    (framework : MassiveBodyFramework T) : Prop :=
  Not (framework.coordinateIndependentEffectEstablished
      framework.oscillatoryAccelerationObservable
        framework.inclinedCircularMotion framework.weakSlowRegime) /\
    Not (framework.coordinateIndependentEffectEstablished
      framework.oscillatoryAccelerationObservable
        framework.ellipticalMotion framework.weakSlowRegime) /\
    Not (framework.coordinateIndependentEffectEstablished
      framework.oscillatoryAccelerationObservable
        framework.pulsatingSphereMotion framework.weakSlowRegime)

theorem nonstationary_systems_retain_oscillatory_terms_with_zero_period_average
    (framework : MassiveBodyFramework T)
    (scope : framework.PaperScope)
    (setup : framework.NonstationarySetup)
    (calculation : framework.NonstationaryAccelerationCalculation) :
    framework.oscillatoryAnomalousAcceleration
        framework.twoBodySystem framework.einsteinTheory
          framework.inclinedCircularMotion framework.externalField
            framework.oscillatoryAccelerationObservable
              framework.weakSlowRegime /\
      framework.oscillatoryAnomalousAcceleration
        framework.twoBodySystem framework.einsteinTheory
          framework.ellipticalMotion framework.externalField
            framework.oscillatoryAccelerationObservable
              framework.weakSlowRegime /\
      framework.oscillatoryAnomalousAcceleration
        framework.gaseousSphere framework.einsteinTheory
          framework.pulsatingSphereMotion framework.externalField
            framework.oscillatoryAccelerationObservable
              framework.weakSlowRegime /\
      framework.periodAverageOfObservable
        framework.oscillatoryAccelerationObservable
          framework.inclinedCircularMotion framework.zeroAverage
            framework.weakSlowRegime /\
      framework.periodAverageOfObservable
        framework.oscillatoryAccelerationObservable
          framework.ellipticalMotion framework.zeroAverage
            framework.weakSlowRegime /\
      framework.periodAverageOfObservable
        framework.oscillatoryAccelerationObservable
          framework.pulsatingSphereMotion framework.zeroAverage
            framework.weakSlowRegime :=
  calculation scope setup

theorem oscillatory_result_retains_coordinate_interpretation_obligation
    (framework : MassiveBodyFramework T)
    (result : framework.OscillatoryZeroAverageResult)
    (unresolved : framework.CoordinateInterpretationRemainsOpen) :
    framework.periodAverageOfObservable
        framework.oscillatoryAccelerationObservable
          framework.inclinedCircularMotion framework.zeroAverage
            framework.weakSlowRegime /\
      framework.periodAverageOfObservable
        framework.oscillatoryAccelerationObservable
          framework.ellipticalMotion framework.zeroAverage
            framework.weakSlowRegime /\
      framework.periodAverageOfObservable
        framework.oscillatoryAccelerationObservable
          framework.pulsatingSphereMotion framework.zeroAverage
            framework.weakSlowRegime /\
      framework.CoordinateInterpretationRemainsOpen :=
  ⟨result.2.2.2.1, result.2.2.2.2.1,
    result.2.2.2.2.2, unresolved⟩

theorem oscillatory_terms_retain_coordinate_interpretation_obligation
    (framework : MassiveBodyFramework T)
    (scope : framework.PaperScope)
    (setup : framework.NonstationarySetup)
    (calculation : framework.NonstationaryAccelerationCalculation)
    (unresolved : framework.CoordinateInterpretationRemainsOpen) :
    framework.periodAverageOfObservable
        framework.oscillatoryAccelerationObservable
          framework.inclinedCircularMotion framework.zeroAverage
            framework.weakSlowRegime /\
    framework.periodAverageOfObservable
        framework.oscillatoryAccelerationObservable
          framework.ellipticalMotion framework.zeroAverage
            framework.weakSlowRegime /\
      framework.periodAverageOfObservable
        framework.oscillatoryAccelerationObservable
          framework.pulsatingSphereMotion framework.zeroAverage
            framework.weakSlowRegime /\
      framework.CoordinateInterpretationRemainsOpen := by
  exact
    framework.oscillatory_result_retains_coordinate_interpretation_obligation
      (calculation scope setup) unresolved

namespace Countermodels

structure ResponseFreeFallReadout where
  testResponseRatioValue : Real
  massiveBodyResponseRatioValue : Real
  selectedExternalFieldValue : Real
  testFreeFallResultValue : Real
  massiveBodyFreeFallResultValue : Real

def ResponseFreeFallReadout.DistinctCalculatedResponses
    (readout : ResponseFreeFallReadout) : Prop :=
  readout.selectedExternalFieldValue ≠ 0 /\
    readout.testResponseRatioValue ≠ readout.massiveBodyResponseRatioValue

def ResponseFreeFallReadout.DistinctFreeFallResults
    (readout : ResponseFreeFallReadout) : Prop :=
  readout.testFreeFallResultValue ≠ readout.massiveBodyFreeFallResultValue

def availableWithoutEquationThreeBridge : ResponseFreeFallReadout where
  testResponseRatioValue := 1
  massiveBodyResponseRatioValue := 2
  selectedExternalFieldValue := 1
  testFreeFallResultValue := 0
  massiveBodyFreeFallResultValue := 0

/--
Distinct response ratios do not by themselves identify unequal external
free-fall results; Nordtvedt's equation-(3) bridge is a separate premise.
-/
theorem response_difference_does_not_supply_free_fall_difference_without_equation_three_bridge :
    availableWithoutEquationThreeBridge.DistinctCalculatedResponses /\
      ¬availableWithoutEquationThreeBridge.DistinctFreeFallResults := by
  norm_num [ResponseFreeFallReadout.DistinctCalculatedResponses,
    ResponseFreeFallReadout.DistinctFreeFallResults,
    availableWithoutEquationThreeBridge]

end Countermodels

def toBodyDependentSelfGravityContext
    (framework : MassiveBodyFramework T) :
    BodyDependentSelfGravityContext
      T.Body T.ExternalField T.Value T.Observable T.Regime where
  selectedComparisonBody := framework.testBody
  selectedBody := framework.twoBodySystem
  selectedExternalField := framework.externalField
  selectedComparisonResponse := framework.unitRatio
  selectedResponse := framework.selectedBransDickeResponse
  selectedEffect := framework.massRatioObservable
  selectedRegime := framework.weakSlowRegime
  validity :=
    { validAt := fun selection regime =>
        selection =
            (framework.testBody,
              framework.twoBodySystem, framework.externalField) ∧
          regime = framework.weakSlowRegime ∧
          framework.weakFieldSlowMotionRegime regime }
  comparisonBodyAdmissibleAt := fun body regime =>
    body = framework.testBody ∧
      regime = framework.weakSlowRegime ∧
        framework.smallMassElement body
  selectedBodySelfGravitatingAt := fun body regime =>
    body = framework.twoBodySystem ∧
      regime = framework.weakSlowRegime ∧
        framework.selfGravitatingBody body
  bodiesShareExternalGravitationalSettingAt :=
    fun comparison selected field regime =>
      comparison = framework.testBody ∧
        selected = framework.twoBodySystem ∧
          field = framework.externalField ∧
            regime = framework.weakSlowRegime ∧
              framework.bodyPlacedInExternalField
                comparison field regime ∧
                framework.bodyPlacedInExternalField
                  selected field regime
  internalSelfGravityAffectsInertialMassAt := fun body field regime =>
    body = framework.twoBodySystem ∧
      field = framework.externalField ∧
        regime = framework.weakSlowRegime ∧
          framework.internalSelfGravityAffectsInertialMassAt
            body framework.bransDickeTheory regime
  gravitationalResponseCalculatedAt := fun response body field regime =>
    field = framework.externalField ∧
      regime = framework.weakSlowRegime ∧
        framework.gravitationalResponseCalculatedAt
          response body framework.bransDickeTheory field regime
  responseDescriptorsDistinguishedAt := fun first second regime =>
    first = framework.unitRatio ∧
      second = framework.selectedBransDickeResponse ∧
        framework.responseValuesDistinguishedAt first second regime
  bodyDependentGravitationalEffectCalculatedAt :=
    fun effect comparison selected field regime =>
      effect = framework.massRatioObservable ∧
        comparison = framework.testBody ∧
          selected = framework.twoBodySystem ∧
            field = framework.externalField ∧
              framework.anomalousInverseSquareAcceleration
                selected framework.bransDickeTheory
                  framework.circularStationaryMotion field regime
  effectAttributedToResponseDifferenceAt :=
    fun comparisonResponse selectedResponse effect comparison selected field regime =>
      framework.anomalousAccelerationAttributedToResponseDifferenceAt
        comparisonResponse selectedResponse effect comparison selected
          field regime

def sharedBodyDependentSelfGravityModel
    (framework : MassiveBodyFramework T) :
    BodyDependentSelfGravityModel
      T.Body T.ExternalField T.Value T.Observable T.Regime :=
  framework.toBodyDependentSelfGravityContext.selectedModel

theorem body_dependent_self_gravity_model_retains_paper_semantics
    (framework : MassiveBodyFramework T) :
    framework.toBodyDependentSelfGravityContext
      |>.SelectedBodyDependentSelfGravitySemanticsAt
        framework.sharedBodyDependentSelfGravityModel :=
  rfl

def toBodyDependentSelfGravityInterpretation
    (framework : MassiveBodyFramework T) :
    BodyDependentSelfGravityInterpretation
      NordtvedtSelfGravityTheory NordtvedtSelfGravityWorld
        T.Body T.ExternalField T.Value T.Observable T.Regime where
  theoryUsesSelfGravityModel := fun theory model =>
    theory = .bransDickeMassiveBody ∧
      model = framework.sharedBodyDependentSelfGravityModel ∧
        (framework.toBodyDependentSelfGravityContext
          |>.SelectedBodyDependentSelfGravitySemanticsAt model)
  selfGravityModelRepresentsWorld := fun model world =>
    world = .selectedMassiveBodyInExternalField ∧
      model = framework.sharedBodyDependentSelfGravityModel ∧
        (framework.toBodyDependentSelfGravityContext
          |>.SelectedBodyDependentSelfGravitySemanticsAt model)
  theoryClaim := fun _theory model claim =>
    framework.toBodyDependentSelfGravityContext.claimHoldsAt model claim
  physicalClaim := fun _world model claim =>
    framework.toBodyDependentSelfGravityContext.claimHoldsAt model claim

theorem stationary_brans_dicke_result_makes_shared_response_route_applicable
    (framework : MassiveBodyFramework T)
    (setup : framework.BransDickeSelfGravityResponseSetup)
    (einsteinMetric :
      framework.coefficientsDescribeMetric
        framework.einsteinCoefficients framework.generalMetric
          framework.einsteinTheory framework.weakSlowRegime)
    (bransDickeMetric :
      framework.coefficientsDescribeMetric
        framework.bransDickeCoefficients framework.generalMetric
          framework.bransDickeTheory framework.weakSlowRegime)
    (bransDickeFailure :
      Not (framework.satisfiesStationaryCancellationA
        framework.bransDickeCoefficients))
    (stationaryCalculation :
      framework.StationaryTwoBodyAccelerationCalculation)
    (responseCalculation : framework.BransDickeBodyResponseCalculation)
    (interpretation : framework.BransDickeResponseInterpretation) :
    framework.toBodyDependentSelfGravityContext
      |>.BodyDependentSelfGravityRouteApplicableAt
        framework.sharedBodyDependentSelfGravityModel := by
  let context := framework.toBodyDependentSelfGravityContext
  have stationaryResult :=
    framework
      |>.stationary_two_body_calculation_separates_einstein_cancellation_from_brans_dicke_anomaly
        setup.2.2.2.2.1 einsteinMetric bransDickeMetric
          bransDickeFailure stationaryCalculation
  have anomaly := stationaryResult.2
  have responses := responseCalculation setup.2.2.2.1 anomaly
  have sharedSetup :
      context.CommonFieldSetupAt
        framework.sharedBodyDependentSelfGravityModel := by
    exact
      ⟨framework.body_dependent_self_gravity_model_retains_paper_semantics,
        ⟨rfl, rfl, setup.1⟩,
        ⟨rfl, rfl, setup.2.1⟩,
        ⟨rfl, rfl, setup.2.2.2.2.1.1⟩,
        ⟨rfl, rfl, rfl, rfl, setup.2.2.1,
          setup.2.2.2.2.1.2.2.2⟩,
        ⟨rfl, rfl, rfl, setup.2.2.2.2.2⟩⟩
  have sharedResponseCalculation :
      context.ResponseCalculationAt
        framework.sharedBodyDependentSelfGravityModel := by
    intro _
    exact
      ⟨⟨rfl, rfl, responses.1⟩,
        ⟨rfl, rfl, responses.2.1⟩,
        ⟨rfl, rfl, responses.2.2⟩⟩
  have sharedEffectCalculation :
      context.EffectCalculationAt
        framework.sharedBodyDependentSelfGravityModel := by
    intro _ _ _ _
    exact ⟨rfl, rfl, rfl, rfl, anomaly⟩
  have sharedInterpretation :
      context.ResponseDifferenceInterpretationAt
        framework.sharedBodyDependentSelfGravityModel := by
    intro _ _ _ _ effectCalculated
    exact interpretation effectCalculated.2.2.2.2
  exact
    ⟨sharedSetup, sharedResponseCalculation,
      sharedEffectCalculation, sharedInterpretation⟩

/-!
Nordtvedt's source route starts from the geometrical weak-field scope and
operational mass-ratio calibration, expands the general metric, evaluates the
Brans-Dicke coefficients, averages the stationary two-body response, and
interprets the resulting ratio difference. The relation stores no proof.
-/
def nordtvedtSelfGravityDerivationObtains
    (framework : MassiveBodyFramework T) :
    NordtvedtSelfGravityDerivation -> Prop
  | .generalMetricExpansionStationaryBoundSystemAverageAndBransDickeEvaluation =>
      framework.PaperScope ∧
        framework.OperationalRatioSetup ∧
          framework.GeneralMetricCalculation ∧
            framework.BransDickeCoefficientCalculation ∧
              framework.SelectedEquationFortyCoefficientFormulaAt ∧
                framework.EquationFortyFailureBridge ∧
                  framework.BransDickeSelfGravityResponseSetup ∧
                    framework.BransDickeExtendedFreeFallScope ∧
                      framework.StationaryTwoBodyAccelerationCalculation ∧
                        framework.BransDickeBodyResponseCalculation ∧
                          framework.BransDickeResponseInterpretation

/-!
The original metric-expansion and stationary-bound-system premises realize a
source-sensitive mechanism without accepting an established shared response
or an ordinary mechanistic explanation.
-/
theorem
    metric_expansion_and_stationary_bound_system_average_realize_source_mechanistic_self_gravity_explanation
    (framework : MassiveBodyFramework T)
    (scope : framework.PaperScope)
    (operationalSetup : framework.OperationalRatioSetup)
    (generalMetricCalculation : framework.GeneralMetricCalculation)
    (bransDickeCoefficientCalculation :
      framework.BransDickeCoefficientCalculation)
    (equationFortyFormula :
      framework.SelectedEquationFortyCoefficientFormulaAt)
    (equationFortyBridge : framework.EquationFortyFailureBridge)
    (responseSetup : framework.BransDickeSelfGravityResponseSetup)
    (freeFallScope : framework.BransDickeExtendedFreeFallScope)
    (stationaryCalculation :
      framework.StationaryTwoBodyAccelerationCalculation)
    (responseCalculation : framework.BransDickeBodyResponseCalculation)
    (interpretation : framework.BransDickeResponseInterpretation)
    (distinctResponseWitness :
      framework.unitRatio ≠ framework.selectedBransDickeResponse) :
    framework.sharedBodyDependentSelfGravityModel
      |>.DirectSourceMechanisticBodyDependentSelfGravityExplanationAt
        .generalMetricExpansionStationaryBoundSystemAverageAndBransDickeEvaluation
          framework.nordtvedtSelfGravityDerivationObtains := by
  have metricResult := generalMetricCalculation scope operationalSetup
  have bransDickeResult :=
    bransDickeCoefficientCalculation metricResult.2.1
  have bransDickeFailure :=
    framework.selected_equation_forty_formula_establishes_cancellation_failure
      equationFortyFormula equationFortyBridge
  have route :=
    framework.stationary_brans_dicke_result_makes_shared_response_route_applicable
      responseSetup metricResult.2.2.1 bransDickeResult.1
        bransDickeFailure stationaryCalculation responseCalculation
          interpretation
  have sourceRealized :
      framework.nordtvedtSelfGravityDerivationObtains
        .generalMetricExpansionStationaryBoundSystemAverageAndBransDickeEvaluation :=
    ⟨scope, operationalSetup, generalMetricCalculation,
      bransDickeCoefficientCalculation, equationFortyFormula,
      equationFortyBridge, responseSetup, freeFallScope,
      stationaryCalculation, responseCalculation, interpretation⟩
  have distinctBody :
      framework.sharedBodyDependentSelfGravityModel.comparisonBody ≠
        framework.sharedBodyDependentSelfGravityModel.selectedBody := by
    simpa [sharedBodyDependentSelfGravityModel,
      BodyDependentSelfGravityContext.selectedModel,
      BodyDependentSelfGravityContext.calculationModelAt,
      toBodyDependentSelfGravityContext] using freeFallScope.1
  have distinctResponse :
      framework.sharedBodyDependentSelfGravityModel.comparisonResponse ≠
        framework.sharedBodyDependentSelfGravityModel.selectedResponse := by
    simpa [sharedBodyDependentSelfGravityModel,
      BodyDependentSelfGravityContext.selectedModel,
      BodyDependentSelfGravityContext.calculationModelAt,
      toBodyDependentSelfGravityContext] using distinctResponseWitness
  exact
    framework.toBodyDependentSelfGravityContext
      |>.source_derivation_and_applicable_route_realize_source_mechanistic_body_dependent_self_gravity_explanation
        .generalMetricExpansionStationaryBoundSystemAverageAndBransDickeEvaluation
          framework.nordtvedtSelfGravityDerivationObtains sourceRealized route
            distinctBody distinctResponse

theorem stationary_brans_dicke_result_establishes_shared_response
    (framework : MassiveBodyFramework T)
    (setup : framework.BransDickeSelfGravityResponseSetup)
    (einsteinMetric :
      framework.coefficientsDescribeMetric
        framework.einsteinCoefficients framework.generalMetric
          framework.einsteinTheory framework.weakSlowRegime)
    (bransDickeMetric :
      framework.coefficientsDescribeMetric
        framework.bransDickeCoefficients framework.generalMetric
          framework.bransDickeTheory framework.weakSlowRegime)
    (bransDickeFailure :
      Not (framework.satisfiesStationaryCancellationA
        framework.bransDickeCoefficients))
    (stationaryCalculation :
      framework.StationaryTwoBodyAccelerationCalculation)
    (responseCalculation : framework.BransDickeBodyResponseCalculation)
    (interpretation : framework.BransDickeResponseInterpretation)
    (distinctBodyWitness :
      framework.testBody ≠ framework.twoBodySystem)
    (distinctResponseWitness :
      framework.unitRatio ≠ framework.selectedBransDickeResponse) :
    framework.toBodyDependentSelfGravityContext
      |>.EstablishedBodyDependentSelfGravityResponseAt
        framework.sharedBodyDependentSelfGravityModel := by
  apply
    framework.toBodyDependentSelfGravityContext
      |>.applicable_route_establishes_body_dependent_self_gravity_response
        (framework
          |>.stationary_brans_dicke_result_makes_shared_response_route_applicable
            setup einsteinMetric bransDickeMetric bransDickeFailure
              stationaryCalculation responseCalculation interpretation)
  · simpa [sharedBodyDependentSelfGravityModel,
      BodyDependentSelfGravityContext.selectedModel,
      BodyDependentSelfGravityContext.calculationModelAt,
      toBodyDependentSelfGravityContext] using distinctBodyWitness
  · simpa [sharedBodyDependentSelfGravityModel,
      BodyDependentSelfGravityContext.selectedModel,
      BodyDependentSelfGravityContext.calculationModelAt,
      toBodyDependentSelfGravityContext] using distinctResponseWitness

/--
Original Physical Review pp. 1017 and 1022, especially eqs. (3) and (40):
the geodesic test body and stationary self-gravitating body have distinct
calculated responses in one external field, and the anomalous inverse-square
effect is attributed to that difference. Body and response noncollapse are
explicit obligations rather than consequences of relation names.
-/
theorem stationary_brans_dicke_result_exhibits_nonvacuous_shared_response
    (framework : MassiveBodyFramework T)
    (setup : framework.BransDickeSelfGravityResponseSetup)
    (einsteinMetric :
      framework.coefficientsDescribeMetric
        framework.einsteinCoefficients framework.generalMetric
          framework.einsteinTheory framework.weakSlowRegime)
    (bransDickeMetric :
      framework.coefficientsDescribeMetric
        framework.bransDickeCoefficients framework.generalMetric
          framework.bransDickeTheory framework.weakSlowRegime)
    (bransDickeFailure :
      Not (framework.satisfiesStationaryCancellationA
        framework.bransDickeCoefficients))
    (stationaryCalculation :
      framework.StationaryTwoBodyAccelerationCalculation)
    (responseCalculation : framework.BransDickeBodyResponseCalculation)
    (interpretation : framework.BransDickeResponseInterpretation)
    (distinctBodyWitness :
      framework.testBody ≠ framework.twoBodySystem)
    (distinctResponseWitness :
      framework.unitRatio ≠ framework.selectedBransDickeResponse) :
    framework.sharedBodyDependentSelfGravityModel
      |>.NonvacuousBodyDependentSelfGravityResponseAt := by
  exact
    (framework.stationary_brans_dicke_result_establishes_shared_response
      setup einsteinMetric bransDickeMetric bransDickeFailure
        stationaryCalculation responseCalculation interpretation
          distinctBodyWitness distinctResponseWitness).2

/--
Nordtvedt's calculated Brans-Dicke response difference mechanistically
explains the selected anomalous inverse-square acceleration. This conclusion
retains Nordtvedt's own bodies, response ratio, field, effect, and regime.
-/
theorem stationary_brans_dicke_result_realizes_mechanistic_self_gravity_explanation
    (framework : MassiveBodyFramework T)
    (setup : framework.BransDickeSelfGravityResponseSetup)
    (einsteinMetric :
      framework.coefficientsDescribeMetric
        framework.einsteinCoefficients framework.generalMetric
          framework.einsteinTheory framework.weakSlowRegime)
    (bransDickeMetric :
      framework.coefficientsDescribeMetric
        framework.bransDickeCoefficients framework.generalMetric
          framework.bransDickeTheory framework.weakSlowRegime)
    (bransDickeFailure :
      Not (framework.satisfiesStationaryCancellationA
        framework.bransDickeCoefficients))
    (stationaryCalculation :
      framework.StationaryTwoBodyAccelerationCalculation)
    (responseCalculation : framework.BransDickeBodyResponseCalculation)
    (interpretation : framework.BransDickeResponseInterpretation)
    (distinctBodyWitness :
      framework.testBody ≠ framework.twoBodySystem)
    (distinctResponseWitness :
      framework.unitRatio ≠ framework.selectedBransDickeResponse) :
    framework.sharedBodyDependentSelfGravityModel
      |>.DirectMechanisticBodyDependentSelfGravityExplanationAt := by
  exact
    framework.toBodyDependentSelfGravityContext
      |>.established_response_realizes_mechanistic_explanation
        (framework.stationary_brans_dicke_result_establishes_shared_response
          setup einsteinMetric bransDickeMetric bransDickeFailure
            stationaryCalculation responseCalculation interpretation
              distinctBodyWitness distinctResponseWitness)

theorem nordtvedt_self_gravity_model_inputs_establish_theory_model_grounding
    (framework : MassiveBodyFramework T)
    (setup : framework.BransDickeSelfGravityResponseSetup)
    (distinctBodyWitness :
      framework.testBody ≠ framework.twoBodySystem) :
    framework.toBodyDependentSelfGravityContext
      |>.TheoryModelGroundingAt
        framework.toBodyDependentSelfGravityInterpretation
          .bransDickeMassiveBody
            .selectedMassiveBodyInExternalField
              framework.sharedBodyDependentSelfGravityModel := by
  let context := framework.toBodyDependentSelfGravityContext
  have sharedSetup :
      context.CommonFieldSetupAt
        framework.sharedBodyDependentSelfGravityModel := by
    exact
      ⟨framework.body_dependent_self_gravity_model_retains_paper_semantics,
        ⟨rfl, rfl, setup.1⟩,
        ⟨rfl, rfl, setup.2.1⟩,
        ⟨rfl, rfl, setup.2.2.2.2.1.1⟩,
        ⟨rfl, rfl, rfl, rfl, setup.2.2.1,
          setup.2.2.2.2.1.2.2.2⟩,
        ⟨rfl, rfl, rfl, setup.2.2.2.2.2⟩⟩
  have sharedBodyWitness :
      framework.sharedBodyDependentSelfGravityModel.comparisonBody ≠
        framework.sharedBodyDependentSelfGravityModel.selectedBody := by
    simpa [sharedBodyDependentSelfGravityModel,
      BodyDependentSelfGravityContext.selectedModel,
      BodyDependentSelfGravityContext.calculationModelAt,
      toBodyDependentSelfGravityContext] using distinctBodyWitness
  apply
    framework.toBodyDependentSelfGravityContext
      |>.theory_model_inputs_establish_grounding
        framework.toBodyDependentSelfGravityInterpretation
  · exact ⟨sharedSetup, sharedBodyWitness⟩
  · exact
      ⟨rfl, rfl,
        framework.body_dependent_self_gravity_model_retains_paper_semantics⟩
  · exact
      ⟨rfl, rfl,
        framework.body_dependent_self_gravity_model_retains_paper_semantics⟩
  · intro _claim modelClaim
    exact modelClaim
  · intro _claim modelClaim
    exact modelClaim

theorem stationary_brans_dicke_result_establishes_grounded_shared_response
    (framework : MassiveBodyFramework T)
    (setup : framework.BransDickeSelfGravityResponseSetup)
    (einsteinMetric :
      framework.coefficientsDescribeMetric
        framework.einsteinCoefficients framework.generalMetric
          framework.einsteinTheory framework.weakSlowRegime)
    (bransDickeMetric :
      framework.coefficientsDescribeMetric
        framework.bransDickeCoefficients framework.generalMetric
          framework.bransDickeTheory framework.weakSlowRegime)
    (bransDickeFailure :
      Not (framework.satisfiesStationaryCancellationA
        framework.bransDickeCoefficients))
    (stationaryCalculation :
      framework.StationaryTwoBodyAccelerationCalculation)
    (responseCalculation : framework.BransDickeBodyResponseCalculation)
    (interpretation : framework.BransDickeResponseInterpretation)
    (distinctBodyWitness :
      framework.testBody ≠ framework.twoBodySystem)
    (distinctResponseWitness :
      framework.unitRatio ≠ framework.selectedBransDickeResponse) :
    framework.toBodyDependentSelfGravityContext
      |>.TheoryModelGroundedBodyDependentSelfGravityResponseAt
        framework.toBodyDependentSelfGravityInterpretation
          .bransDickeMassiveBody
            .selectedMassiveBodyInExternalField
              framework.sharedBodyDependentSelfGravityModel := by
  have established :=
    framework.stationary_brans_dicke_result_establishes_shared_response
      setup einsteinMetric bransDickeMetric bransDickeFailure
        stationaryCalculation responseCalculation interpretation
          distinctBodyWitness distinctResponseWitness
  exact
    framework.toBodyDependentSelfGravityContext
      |>.established_response_and_grounding_establish_grounded_response
        established
        (framework.nordtvedt_self_gravity_model_inputs_establish_theory_model_grounding
          setup distinctBodyWitness)

theorem grounded_nordtvedt_response_transfers_every_shared_claim
    (framework : MassiveBodyFramework T)
    (grounded :
      framework.toBodyDependentSelfGravityContext
        |>.TheoryModelGroundedBodyDependentSelfGravityResponseAt
          framework.toBodyDependentSelfGravityInterpretation
            .bransDickeMassiveBody
              .selectedMassiveBodyInExternalField
                framework.sharedBodyDependentSelfGravityModel) :
    ∀ claim : BodyDependentSelfGravityClaim,
      (framework.toBodyDependentSelfGravityContext.toTheoryModelContext
        framework.toBodyDependentSelfGravityInterpretation
        |>.theoryEntails
          (BodyDependentSelfGravityContext.theoryAt
            NordtvedtSelfGravityTheory.bransDickeMassiveBody
              framework.sharedBodyDependentSelfGravityModel)
          claim ()) ∧
        (framework.toBodyDependentSelfGravityContext.toTheoryModelContext
          framework.toBodyDependentSelfGravityInterpretation
          |>.trueIn
            (BodyDependentSelfGravityContext.worldAt
              NordtvedtSelfGravityWorld.selectedMassiveBodyInExternalField
                framework.sharedBodyDependentSelfGravityModel)
            claim ()) :=
  framework.toBodyDependentSelfGravityContext
    |>.grounded_response_transfers_all_claims_to_theory_and_world
      grounded

end MassiveBodyFramework

end PhysicsLogic.Papers.Nordtvedt1968
