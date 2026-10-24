import PhysicsLogic.Papers.Nordtvedt1968.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Nordtvedt 1968

The complete ledgers preserve weak-field test-body scope, the actual
Brans-Dicke coefficient relation in equation (40), the distinct vector
acceleration bridge in equation (3), stationary massive-body response,
the equilibrium-sphere comparison, and the unresolved coordinate reading
of oscillatory nonstationary terms.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Nordtvedt1968

open PhysicsLogic.Framework
open PhysicsLogic.Logic

namespace Fidelity

open PhysicsLogic.Framework.BodyDependentSelfGravityContext.Countermodels
open EquationFortyCoefficientFormulaReadout
open EquationThreeResponseFormulaReadout
open MassiveBodyFramework.Countermodels

def massiveQuestionDependencySteps : List StepId :=
  [.deriveMassiveQuestion, .stateScope, .stateTestGeodesic,
    .stateMassiveQuestionAssessment]

def metricProbeDependencySteps : List StepId :=
  [.deriveMetricProbe, .stateScope, .stateOperationalSetup,
    .supplyMetricCalculation]

def bransDickeFailureDependencySteps : List StepId :=
  [.deriveBransDickeFailure, .deriveMetricProbe, .stateScope,
    .stateOperationalSetup, .supplyMetricCalculation,
    .supplyBransDickeCalculation, .stateEquationFortyFormula,
    .stateEquationFortyFailureBridge]

def stationaryComparisonDependencySteps : List StepId :=
  [.deriveStationaryComparison, .deriveMetricProbe, .stateScope,
    .stateOperationalSetup, .supplyMetricCalculation, .deriveBransDickeFailure,
    .supplyBransDickeCalculation, .stateEquationFortyFormula,
    .stateEquationFortyFailureBridge, .stateTwoBodySetup,
    .supplyTwoBodyCalculation]

def bransDickeEquivalenceViolationDependencySteps : List StepId :=
  [.deriveBransDickeEquivalenceViolation, .deriveMetricProbe, .stateScope,
    .stateOperationalSetup, .supplyMetricCalculation, .deriveBransDickeFailure,
    .supplyBransDickeCalculation, .stateEquationFortyFormula,
    .stateEquationFortyFailureBridge, .supplyTwoBodyCalculation,
    .stateBransDickeResponseSetup, .stateBransDickeFreeFallScope,
    .supplyBransDickeResponseCalculation, .stateEquationThreeFormula,
    .stateBransDickeResponseBridge]

def sphereComparisonDependencySteps : List StepId :=
  [.deriveSphereComparison, .deriveMetricProbe, .stateScope,
    .stateOperationalSetup, .supplyMetricCalculation, .deriveBransDickeFailure,
    .supplyBransDickeCalculation, .stateEquationFortyFormula,
    .stateEquationFortyFailureBridge, .stateTwoBodySetup,
    .supplyTwoBodyCalculation, .stateSphereSetup, .supplySphereCalculation]

def selectedFreeFallAgreementDependencySteps : List StepId :=
  [.deriveSelectedFreeFallAgreement, .stateScope, .stateTestGeodesic,
    .deriveStationaryComparison, .deriveMetricProbe, .stateOperationalSetup,
    .supplyMetricCalculation, .deriveBransDickeFailure,
    .supplyBransDickeCalculation, .stateEquationFortyFormula,
    .stateEquationFortyFailureBridge, .stateTwoBodySetup,
    .supplyTwoBodyCalculation, .deriveSphereComparison, .stateSphereSetup,
    .supplySphereCalculation, .stateTestUnitRatioBridge,
    .stateTestTwoBodyFreeFallBridge, .stateTestSphereFreeFallBridge,
    .stateSelectedFreeFallBridge]

def oscillatoryResultDependencySteps : List StepId :=
  [.deriveOscillatoryResult, .stateScope, .stateNonstationarySetup,
    .supplyNonstationaryCalculation]

def coordinateScopeDependencySteps : List StepId :=
  [.retainCoordinateScope, .deriveOscillatoryResult, .stateScope,
    .stateNonstationarySetup, .supplyNonstationaryCalculation,
    .stateCoordinateAssessment]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .scope, expectedSteps := [.stateScope] },
   { claim := .testGeodesic, expectedSteps := [.stateTestGeodesic] },
   { claim := .massiveQuestionAssessment, expectedSteps := [.stateMassiveQuestionAssessment] },
   { claim := .massiveQuestion, expectedSteps := massiveQuestionDependencySteps },
   { claim := .operationalSetup, expectedSteps := [.stateOperationalSetup] },
   { claim := .metricCalculation, expectedSteps := [.supplyMetricCalculation] },
   { claim := .metricProbe, expectedSteps := metricProbeDependencySteps },
   { claim := .bransDickeCalculation, expectedSteps := [.supplyBransDickeCalculation] },
   { claim := .equationFortyFormula, expectedSteps := [.stateEquationFortyFormula] },
   { claim := .equationFortyBridge, expectedSteps := [.stateEquationFortyFailureBridge] },
   { claim := .bransDickeFailure, expectedSteps := bransDickeFailureDependencySteps },
   { claim := .twoBodySetup, expectedSteps := [.stateTwoBodySetup] },
   { claim := .twoBodyCalculation, expectedSteps := [.supplyTwoBodyCalculation] },
   { claim := .stationaryComparison, expectedSteps := stationaryComparisonDependencySteps },
   { claim := .bransDickeResponseSetup, expectedSteps := [.stateBransDickeResponseSetup] },
   { claim := .bransDickeFreeFallScope, expectedSteps := [.stateBransDickeFreeFallScope] },
   { claim := .bransDickeResponseCalculation, expectedSteps := [.supplyBransDickeResponseCalculation] },
   { claim := .equationThreeFormula, expectedSteps := [.stateEquationThreeFormula] },
   { claim := .bransDickeResponseBridge, expectedSteps := [.stateBransDickeResponseBridge] },
   { claim := .bransDickeEquivalenceViolation, expectedSteps := bransDickeEquivalenceViolationDependencySteps },
   { claim := .sphereSetup, expectedSteps := [.stateSphereSetup] },
   { claim := .sphereCalculation, expectedSteps := [.supplySphereCalculation] },
   { claim := .sphereComparison, expectedSteps := sphereComparisonDependencySteps },
   { claim := .testUnitRatioBridge, expectedSteps := [.stateTestUnitRatioBridge] },
   { claim := .testTwoBodyBridge, expectedSteps := [.stateTestTwoBodyFreeFallBridge] },
   { claim := .testSphereBridge, expectedSteps := [.stateTestSphereFreeFallBridge] },
   { claim := .selectedFreeFallBridge, expectedSteps := [.stateSelectedFreeFallBridge] },
   { claim := .selectedFreeFallAgreement, expectedSteps := selectedFreeFallAgreementDependencySteps },
   { claim := .nonstationarySetup, expectedSteps := [.stateNonstationarySetup] },
   { claim := .nonstationaryCalculation, expectedSteps := [.supplyNonstationaryCalculation] },
   { claim := .oscillatoryResult, expectedSteps := oscillatoryResultDependencySteps },
   { claim := .coordinateAssessment, expectedSteps := [.stateCoordinateAssessment] },
   { claim := .coordinateScope, expectedSteps := coordinateScopeDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .scope,
     expectedStatuses := [.controlledApproximation] },
   { claim := .testGeodesic,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .massiveQuestionAssessment,
     expectedStatuses := [.openObligation] },
   { claim := .massiveQuestion,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
                           .physicalPrinciple, .openObligation] },
   { claim := .operationalSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .metricCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .metricProbe,
     expectedStatuses := [.interpretiveInference, .controlledApproximation,
                           .physicalPrinciple] },
   { claim := .bransDickeCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .equationFortyFormula,
     expectedStatuses := [.paperDerivation] },
   { claim := .equationFortyBridge,
     expectedStatuses := [.interpretiveInference] },
   { claim := .bransDickeFailure,
     expectedStatuses := [.paperDerivation, .interpretiveInference,
                           .controlledApproximation, .physicalPrinciple] },
   { claim := .twoBodySetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .twoBodyCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .stationaryComparison,
     expectedStatuses := [.paperDerivation, .interpretiveInference,
                           .controlledApproximation, .physicalPrinciple] },
   { claim := .bransDickeResponseSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .bransDickeFreeFallScope,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .bransDickeResponseCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .equationThreeFormula,
     expectedStatuses := [.paperDerivation] },
   { claim := .bransDickeResponseBridge,
     expectedStatuses := [.interpretiveInference] },
   { claim := .bransDickeEquivalenceViolation,
     expectedStatuses := [.interpretiveInference, .controlledApproximation,
                           .physicalPrinciple, .paperDerivation] },
   { claim := .sphereSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .sphereCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .sphereComparison,
     expectedStatuses := [.paperDerivation, .interpretiveInference,
                           .controlledApproximation, .physicalPrinciple] },
   { claim := .testUnitRatioBridge,
     expectedStatuses := [.interpretiveInference] },
   { claim := .testTwoBodyBridge,
     expectedStatuses := [.interpretiveInference] },
   { claim := .testSphereBridge,
     expectedStatuses := [.interpretiveInference] },
   { claim := .selectedFreeFallBridge,
     expectedStatuses := [.interpretiveInference] },
   { claim := .selectedFreeFallAgreement,
     expectedStatuses := [.interpretiveInference, .controlledApproximation,
                           .physicalPrinciple, .paperDerivation] },
   { claim := .nonstationarySetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .nonstationaryCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .oscillatoryResult,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
                           .physicalPrinciple] },
   { claim := .coordinateAssessment,
     expectedStatuses := [.openObligation] },
   { claim := .coordinateScope,
     expectedStatuses := [.openObligation, .paperDerivation,
                           .controlledApproximation, .physicalPrinciple] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .scope,
     expectedRoutes := [] },
   { route := .metricProbe,
     expectedRoutes := [.scope] },
   { route := .bransDickeAppendix,
     expectedRoutes := [.metricProbe] },
   { route := .stationaryTwoBody,
     expectedRoutes := [.scope, .metricProbe, .bransDickeAppendix] },
   { route := .bransDickeMassiveBodyViolation,
     expectedRoutes := [.scope, .stationaryTwoBody] },
   { route := .equilibriumSphere,
     expectedRoutes := [.metricProbe, .bransDickeAppendix, .stationaryTwoBody] },
   { route := .nonstationarySystems,
     expectedRoutes := [.scope] }]

inductive BoundaryId where
  | namedBransDickeFailureNotEquationForty
  | namedResponseBridgeNotEquationThree
  | responseDifferenceNotFreeFallDifference
  | testBodyEquivalenceNotMassiveBodyEquivalence
  | testBodyEquivalenceNotEqualMassiveBodyAcceleration
  | einsteinCancellationNotBransDickeSelfGravityResponse
  | zeroExternalFieldNotNordtvedtAccelerationEffect
  | vanishingBindingEnergyNotMassiveBodySelfGravityResponse
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedBransDickeFailureNotEquationForty =>
      PaperFidelity.Separates
        (namedBransDickeCancellationFailure wrongNamedEquationFortyReadout)
        wrongNamedEquationFortyReadout.SourceFormulaAt
  | .namedResponseBridgeNotEquationThree =>
      PaperFidelity.Separates
        (namedEquationThreeResponseBridge wrongNamedEquationThreeReadout)
        wrongNamedEquationThreeReadout.SourceFormulaAt
  | .responseDifferenceNotFreeFallDifference =>
      PaperFidelity.Separates
        availableWithoutEquationThreeBridge.DistinctCalculatedResponses
        availableWithoutEquationThreeBridge.DistinctFreeFallResults
  | .testBodyEquivalenceNotMassiveBodyEquivalence =>
      PaperFidelity.Separates
        (PhysicalNordtvedtMetricResponseAt physicalNordtvedtReadout ∧
          physicalNordtvedtReadout.testBodyMassRatio = 1)
        (physicalNordtvedtReadout.massiveBodyMassRatio = 1)
  | .testBodyEquivalenceNotEqualMassiveBodyAcceleration =>
      PaperFidelity.Separates
        (PhysicalNordtvedtMetricResponseAt physicalNordtvedtReadout ∧
          physicalNordtvedtReadout.testBodyMassRatio = 1)
        (physicalNordtvedtReadout.testBodyAcceleration =
          physicalNordtvedtReadout.massiveBodyAcceleration)
  | .einsteinCancellationNotBransDickeSelfGravityResponse =>
      PaperFidelity.Separates
        (physicalNordtvedtEinsteinCancellation.metricCancellationCombination = 0 ∧
          physicalNordtvedtEinsteinCancellation.massiveBodyMassRatio = 1 ∧
            physicalNordtvedtEinsteinCancellation.testBodyAcceleration =
              physicalNordtvedtEinsteinCancellation.massiveBodyAcceleration)
        (PhysicalNordtvedtMetricResponseAt physicalNordtvedtEinsteinCancellation)
  | .zeroExternalFieldNotNordtvedtAccelerationEffect =>
      PaperFidelity.Separates
        (physicalNordtvedtZeroExternalField.externalFieldComponent = 0 ∧
          physicalNordtvedtZeroExternalField.testBodyMassRatio = 1 ∧
            physicalNordtvedtZeroExternalField.massiveBodyMassRatio ≠ 1 ∧
              0 < physicalNordtvedtZeroExternalField.gravitationalBindingEnergyFraction)
        (PhysicalNordtvedtMetricResponseAt physicalNordtvedtZeroExternalField)
  | .vanishingBindingEnergyNotMassiveBodySelfGravityResponse =>
      PaperFidelity.Separates
        (physicalNordtvedtNoBindingEnergy.gravitationalBindingEnergyFraction = 0 ∧
          physicalNordtvedtNoBindingEnergy.metricCancellationCombination =
              -(1 / (2 + physicalNordtvedtNoBindingEnergy.bransDickeOmega)) ∧
            physicalNordtvedtNoBindingEnergy.externalFieldComponent ≠ 0)
        (PhysicalNordtvedtMetricResponseAt physicalNordtvedtNoBindingEnergy)

set_option maxRecDepth 500000 in
set_option maxHeartbeats 350000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedBransDickeFailureNotEquationForty =>
      exact named_brans_dicke_failure_does_not_supply_equation_forty
  | namedResponseBridgeNotEquationThree =>
      exact named_equation_three_bridge_does_not_supply_source_formula
  | responseDifferenceNotFreeFallDifference =>
      exact
        response_difference_does_not_supply_free_fall_difference_without_equation_three_bridge
  | testBodyEquivalenceNotMassiveBodyEquivalence =>
      have witness :=
        test_body_equivalence_does_not_force_massive_body_equivalence
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2.1⟩
  | testBodyEquivalenceNotEqualMassiveBodyAcceleration =>
      have witness :=
        test_body_equivalence_does_not_force_massive_body_equivalence
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2.2.1⟩
  | einsteinCancellationNotBransDickeSelfGravityResponse =>
      have witness :=
        test_body_equivalence_does_not_force_massive_body_equivalence
      refine ⟨?_, witness.2.2.2.2.1⟩
      norm_num [physicalNordtvedtEinsteinCancellation,
        physicalNordtvedtReadout]
  | zeroExternalFieldNotNordtvedtAccelerationEffect =>
      have witness :=
        test_body_equivalence_does_not_force_massive_body_equivalence
      refine ⟨?_, witness.2.2.2.2.2.1⟩
      norm_num [physicalNordtvedtZeroExternalField,
        physicalNordtvedtReadout]
  | vanishingBindingEnergyNotMassiveBodySelfGravityResponse =>
      have witness :=
        test_body_equivalence_does_not_force_massive_body_equivalence
      refine ⟨?_, witness.2.2.2.2.2.2⟩
      norm_num [physicalNordtvedtNoBindingEnergy,
        physicalNordtvedtReadout]

theorem fidelity_certificate
    {T : MassiveBodyTypes}
    (context : SemanticContext T)
    (scope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scope)
    (metric : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .metricProbe)
    (appendix : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .bransDickeAppendix)
    (stationary : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .stationaryTwoBody)
    (violation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .bransDickeMassiveBodyViolation)
    (sphere : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .equilibriumSphere)
    (nonstationary : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .nonstationarySystems) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | scope => exact scope
  | metricProbe => exact metric
  | bransDickeAppendix => exact appendix
  | stationaryTwoBody => exact stationary
  | bransDickeMassiveBodyViolation => exact violation
  | equilibriumSphere => exact sphere
  | nonstationarySystems => exact nonstationary

end Fidelity

end PhysicsLogic.Papers.Nordtvedt1968
