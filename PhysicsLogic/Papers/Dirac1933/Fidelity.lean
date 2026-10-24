import PhysicsLogic.Papers.Dirac1933.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Dirac1933

All original source claims preserve ordered contact transformation, finite and infinitesimal action phases, intermediate composition, distinct finite-small and zero-parameter stationary-phase regimes, field-region scope, and qualified probability readings.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Dirac1933

open PhysicsLogic.Logic

namespace Fidelity

open Framework.Countermodels

def contactResultDependencySteps : List StepId :=
  [.deriveContactAnalogy, .stateContactSetup, .supplyContactCalculation, .supplyContactBridge]

def actionResultDependencySteps : List StepId :=
  [.deriveActionPhase, .deriveContactAnalogy, .stateContactSetup, .supplyContactCalculation,
   .supplyContactBridge, .stateActionSetup, .supplyActionCalculation]

def compositionResultDependencySteps : List StepId :=
  [.deriveComposition, .deriveActionPhase, .deriveContactAnalogy, .stateContactSetup,
   .supplyContactCalculation, .supplyContactBridge, .stateActionSetup,
   .supplyActionCalculation, .stateCompositionSetup, .supplyCompositionCalculation]

def finiteSmallClassicalResultDependencySteps : List StepId :=
  [.deriveFiniteSmallClassicalResult, .deriveComposition, .deriveActionPhase,
   .deriveContactAnalogy, .stateContactSetup, .supplyContactCalculation, .supplyContactBridge,
   .stateActionSetup, .supplyActionCalculation, .stateCompositionSetup,
   .supplyCompositionCalculation, .stateFiniteSmallClassicalSetup,
   .supplyFiniteSmallClassicalCalculation, .supplyFiniteSmallClassicalBridge]

def classicalResultDependencySteps : List StepId :=
  [.deriveClassicalLimit, .deriveComposition, .deriveActionPhase, .deriveContactAnalogy,
   .stateContactSetup, .supplyContactCalculation, .supplyContactBridge, .stateActionSetup,
   .supplyActionCalculation, .stateCompositionSetup, .supplyCompositionCalculation,
   .stateClassicalSetup, .supplyStationaryCalculation, .supplyStationaryBridge]

def fieldResultDependencySteps : List StepId :=
  [.deriveFieldGeneralization, .stateFieldSetup, .supplyFieldCalculation]

def probabilityResultDependencySteps : List StepId :=
  [.deriveProbabilityInterpretations, .deriveContactAnalogy, .stateContactSetup,
   .supplyContactCalculation, .supplyContactBridge, .deriveFieldGeneralization,
   .stateFieldSetup, .supplyFieldCalculation, .stateProbabilitySetup,
   .supplyProbabilityCalculation, .supplyProbabilityBridge]

def completeResultDependencySteps : List StepId :=
  [.combineCompleteResult, .deriveContactAnalogy, .stateContactSetup,
   .supplyContactCalculation, .supplyContactBridge, .deriveActionPhase, .stateActionSetup,
   .supplyActionCalculation, .deriveComposition, .stateCompositionSetup,
   .supplyCompositionCalculation, .deriveFiniteSmallClassicalResult,
   .stateFiniteSmallClassicalSetup, .supplyFiniteSmallClassicalCalculation,
   .supplyFiniteSmallClassicalBridge, .deriveClassicalLimit, .stateClassicalSetup,
   .supplyStationaryCalculation, .supplyStationaryBridge, .deriveFieldGeneralization,
   .stateFieldSetup, .supplyFieldCalculation, .deriveProbabilityInterpretations,
   .stateProbabilitySetup, .supplyProbabilityCalculation, .supplyProbabilityBridge]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .contactSetup, expectedSteps := [.stateContactSetup] },
   { claim := .contactCalculation, expectedSteps := [.supplyContactCalculation] },
   { claim := .contactBridge, expectedSteps := [.supplyContactBridge] },
   { claim := .contactResult, expectedSteps := contactResultDependencySteps },
   { claim := .actionSetup, expectedSteps := [.stateActionSetup] },
   { claim := .actionCalculation, expectedSteps := [.supplyActionCalculation] },
   { claim := .actionResult, expectedSteps := actionResultDependencySteps },
   { claim := .compositionSetup, expectedSteps := [.stateCompositionSetup] },
   { claim := .compositionCalculation, expectedSteps := [.supplyCompositionCalculation] },
   { claim := .compositionResult, expectedSteps := compositionResultDependencySteps },
   { claim := .finiteSmallClassicalSetup, expectedSteps := [.stateFiniteSmallClassicalSetup] },
   { claim := .finiteSmallClassicalCalculation, expectedSteps := [.supplyFiniteSmallClassicalCalculation] },
   { claim := .finiteSmallClassicalBridge, expectedSteps := [.supplyFiniteSmallClassicalBridge] },
   { claim := .finiteSmallClassicalResult, expectedSteps := finiteSmallClassicalResultDependencySteps },
   { claim := .classicalSetup, expectedSteps := [.stateClassicalSetup] },
   { claim := .stationaryCalculation, expectedSteps := [.supplyStationaryCalculation] },
   { claim := .stationaryBridge, expectedSteps := [.supplyStationaryBridge] },
   { claim := .classicalResult, expectedSteps := classicalResultDependencySteps },
   { claim := .fieldSetup, expectedSteps := [.stateFieldSetup] },
   { claim := .fieldCalculation, expectedSteps := [.supplyFieldCalculation] },
   { claim := .fieldResult, expectedSteps := fieldResultDependencySteps },
   { claim := .probabilitySetup, expectedSteps := [.stateProbabilitySetup] },
   { claim := .probabilityCalculation, expectedSteps := [.supplyProbabilityCalculation] },
   { claim := .probabilityBridge, expectedSteps := [.supplyProbabilityBridge] },
   { claim := .probabilityResult, expectedSteps := probabilityResultDependencySteps },
   { claim := .completeResult, expectedSteps := completeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .contactSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .contactCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .contactBridge,
     expectedStatuses := [.interpretiveInference] },
   { claim := .contactResult,
     expectedStatuses := [.interpretiveInference, .physicalPrinciple, .paperDerivation] },
   { claim := .actionSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .actionCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .actionResult,
     expectedStatuses := [.interpretiveInference, .physicalPrinciple, .paperDerivation] },
   { claim := .compositionSetup,
     expectedStatuses := [.definition] },
   { claim := .compositionCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .compositionResult,
     expectedStatuses := [.paperDerivation, .interpretiveInference, .physicalPrinciple, .definition] },
   { claim := .finiteSmallClassicalSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .finiteSmallClassicalCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .finiteSmallClassicalBridge,
     expectedStatuses := [.interpretiveInference] },
   { claim := .finiteSmallClassicalResult,
     expectedStatuses := [.controlledApproximation, .paperDerivation, .interpretiveInference, .physicalPrinciple, .definition] },
   { claim := .classicalSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .stationaryCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .stationaryBridge,
     expectedStatuses := [.interpretiveInference] },
   { claim := .classicalResult,
     expectedStatuses := [.paperDerivation, .interpretiveInference, .physicalPrinciple, .definition, .controlledApproximation] },
   { claim := .fieldSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .fieldCalculation,
     expectedStatuses := [.authorExpectation] },
   { claim := .fieldResult,
     expectedStatuses := [.authorExpectation, .physicalPrinciple] },
   { claim := .probabilitySetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .probabilityCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .probabilityBridge,
     expectedStatuses := [.interpretiveInference] },
   { claim := .probabilityResult,
     expectedStatuses := [.paperDerivation, .interpretiveInference, .physicalPrinciple, .authorExpectation] },
   { claim := .completeResult,
     expectedStatuses := [.paperDerivation, .interpretiveInference, .physicalPrinciple, .definition, .controlledApproximation, .authorExpectation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .contactTransformation, expectedRoutes := [] },
   { route := .actionPhase, expectedRoutes := [.contactTransformation] },
   { route := .transformationComposition, expectedRoutes := [.actionPhase] },
   { route := .finiteSmallClassicalApproximation, expectedRoutes := [.transformationComposition] },
   { route := .classicalLimit, expectedRoutes := [.transformationComposition] },
   { route := .fieldGeneralization, expectedRoutes := [] },
   { route := .probabilityInterpretation, expectedRoutes := [.contactTransformation, .fieldGeneralization] },
   { route := .completeAssessment, expectedRoutes := [.contactTransformation, .actionPhase, .transformationComposition, .finiteSmallClassicalApproximation, .classicalLimit, .fieldGeneralization, .probabilityInterpretation] }]

inductive BoundaryId where
  | phaseFormNotOrderedMomentumDerivatives
  | localActionPhaseNotIntermediateComposition
  | finiteActionPhaseNotInfinitesimalEndpointForm
  | stationaryActionNotQuantumPhaseCancellation
  | finiteSmallPlanckApproximationNotZeroLimit
  | fieldActionPhaseNotExpectedScope
  | generalRelativeProbabilityNotConditionalReading
  | technicalActionRouteNotTheoryWorldGrounding
  | theoryWorldGroundingNotTechnicalActionRoute
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .phaseFormNotOrderedMomentumDerivatives =>
      PaperFidelity.Separates
        (HasTransformationPhaseAt phaseWithoutOrderedDerivatives)
        (HasOrderedMomentumDerivativesAt phaseWithoutOrderedDerivatives)
  | .localActionPhaseNotIntermediateComposition =>
      PaperFidelity.Separates
        (diracPhaseWithoutCompositionReadout.HasLocalActionPhaseAt)
        (diracPhaseWithoutCompositionReadout.HasIntermediateCompositionAt)
  | .finiteActionPhaseNotInfinitesimalEndpointForm =>
      PaperFidelity.Separates
        (HasFiniteActionPhaseAt finitePhaseWithoutEndpointForm)
        (HasInfinitesimalEndpointLagrangianPhaseAt finitePhaseWithoutEndpointForm)
  | .stationaryActionNotQuantumPhaseCancellation =>
      PaperFidelity.Separates
        (HasStationaryActionAt stationaryActionWithoutCancellation)
        (HasQuantumPhaseCancellationAt stationaryActionWithoutCancellation)
  | .finiteSmallPlanckApproximationNotZeroLimit =>
      PaperFidelity.Separates
        (diracFiniteSmallActionPhaseReadout.HasFiniteSmallStationaryPhaseAt)
        (diracFiniteSmallActionPhaseReadout.HasZeroParameterStationaryActionAt)
  | .fieldActionPhaseNotExpectedScope =>
      PaperFidelity.Separates
        (HasFieldActionPhaseAt fieldPhaseOnSeparatedSurfaces)
        (HasExpectedNonTransformationScopeAt fieldPhaseOnSeparatedSurfaces)
  | .generalRelativeProbabilityNotConditionalReading =>
      PaperFidelity.Separates
        (HasGeneralizedRelativeProbabilityAt arbitraryBoundaryProbabilityReadout)
        (HasConditionalTimeOrderedProbabilityAt arbitraryBoundaryProbabilityReadout)
  | .technicalActionRouteNotTheoryWorldGrounding =>
      PaperFidelity.Separates
        (HasCompleteTechnicalRouteAt technicalRouteWithoutGrounding)
        (HasTheoryWorldGroundingAt technicalRouteWithoutGrounding)
  | .theoryWorldGroundingNotTechnicalActionRoute =>
      PaperFidelity.Separates
        (HasTheoryWorldGroundingAt groundingWithoutTechnicalRoute)
        (HasCompleteTechnicalRouteAt groundingWithoutTechnicalRoute)

set_option maxRecDepth 1400000 in
set_option maxHeartbeats 1100000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | phaseFormNotOrderedMomentumDerivatives =>
      exact phase_form_alone_does_not_supply_contact_transformation_calculation
  | localActionPhaseNotIntermediateComposition =>
      exact action_phase_does_not_by_itself_supply_composition_integral
  | finiteActionPhaseNotInfinitesimalEndpointForm =>
      exact finite_action_phase_does_not_supply_infinitesimal_endpoint_form
  | stationaryActionNotQuantumPhaseCancellation =>
      exact stationary_action_does_not_reconstruct_quantum_phase_cancellation
  | finiteSmallPlanckApproximationNotZeroLimit =>
      have witness := finite_small_planck_approximation_does_not_supply_zero_limit_action_principle
      exact ⟨witness.2.1, witness.2.2.1⟩
  | fieldActionPhaseNotExpectedScope =>
      exact field_action_phase_does_not_supply_expected_nontransformation_scope
  | generalRelativeProbabilityNotConditionalReading =>
      exact generalized_boundary_function_does_not_always_have_conditional_reading
  | technicalActionRouteNotTheoryWorldGrounding =>
      exact technical_completion_does_not_supply_theory_world_grounding
  | theoryWorldGroundingNotTechnicalActionRoute =>
      exact theory_world_grounding_does_not_reconstruct_technical_route

theorem fidelity_certificate
    {T : DiracTypes}
    (context : SemanticContext T)
    (contactTransformation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .contactTransformation)
    (actionPhase : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .actionPhase)
    (transformationComposition : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .transformationComposition)
    (finiteSmallClassicalApproximation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteSmallClassicalApproximation)
    (classicalLimit : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .classicalLimit)
    (fieldGeneralization : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .fieldGeneralization)
    (probabilityInterpretation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .probabilityInterpretation)
    (completeAssessment : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | contactTransformation => exact contactTransformation
  | actionPhase => exact actionPhase
  | transformationComposition => exact transformationComposition
  | finiteSmallClassicalApproximation => exact finiteSmallClassicalApproximation
  | classicalLimit => exact classicalLimit
  | fieldGeneralization => exact fieldGeneralization
  | probabilityInterpretation => exact probabilityInterpretation
  | completeAssessment => exact completeAssessment

end Fidelity

end PhysicsLogic.Papers.Dirac1933

