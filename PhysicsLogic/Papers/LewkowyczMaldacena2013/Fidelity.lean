import PhysicsLogic.Papers.LewkowyczMaldacena2013.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for LewkowyczMaldacena2013

Integer replica traces, controlled analytic continuation, near-defect Einstein equations, trace-only minimality, scalar example, classical cone area formula, boundary entanglement bridge, and unresolved Lorentzian/higher-derivative extensions remain independent.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.LewkowyczMaldacena2013

open PhysicsLogic.Logic

namespace Fidelity

open ReplicaGravityFramework.Countermodels

def densityEntropyDependencySteps : List StepId :=
  [.deriveDensityMatrixEntropy, .prepareEuclideanDensityMatrix,
   .constructIntegerReplicas, .stateReplicaEntropyContinuation,
   .supplyReplicaEntropyCalculation]

def scalarSetupDependencySteps : List StepId :=
  [.deriveScalarSetup, .deriveDensityMatrixEntropy,
   .prepareEuclideanDensityMatrix, .constructIntegerReplicas,
   .stateReplicaEntropyContinuation, .supplyReplicaEntropyCalculation,
   .stateScalarLocalSetup]

def scalarAgreementDependencySteps : List StepId :=
  [.deriveScalarAgreement, .deriveScalarSetup, .deriveDensityMatrixEntropy,
   .prepareEuclideanDensityMatrix, .constructIntegerReplicas,
   .stateReplicaEntropyContinuation, .supplyReplicaEntropyCalculation,
   .stateScalarLocalSetup, .supplyScalarCalculation]

def fixedSurfaceDependencySteps : List StepId :=
  [.deriveReplicaFixedSurface, .constructIntegerReplicas,
   .stateReplicaFixedSurfaceLocalSetup]

def minimalSurfaceDependencySteps : List StepId :=
  [.deriveMinimalSurface, .deriveReplicaFixedSurface, .constructIntegerReplicas,
   .stateReplicaFixedSurfaceLocalSetup, .stateContinuationAssumptions,
   .stateNearDefectEinsteinEquations, .supplyEinsteinCalculation]

def gravityAreaEntropyDependencySteps : List StepId :=
  [.deriveGravityAreaEntropy, .stateContinuationAssumptions,
   .deriveMinimalSurface, .deriveReplicaFixedSurface, .constructIntegerReplicas,
   .stateReplicaFixedSurfaceLocalSetup, .stateNearDefectEinsteinEquations,
   .supplyEinsteinCalculation, .supplyConeCalculation]

def holographicEntropyDependencySteps : List StepId :=
  [.deriveHolographicEntropy, .deriveMinimalSurface, .deriveReplicaFixedSurface,
   .constructIntegerReplicas, .stateReplicaFixedSurfaceLocalSetup,
   .stateContinuationAssumptions, .stateNearDefectEinsteinEquations,
   .supplyEinsteinCalculation, .deriveGravityAreaEntropy, .supplyConeCalculation,
   .translateBoundarySubregion, .stateAdsCftEntropyBridge,
   .stateAdsCftOutputLocalData]

def reflectionInterpretationDependencySteps : List StepId :=
  [.deriveReflectionInterpretation, .stateReflectionSetup, .stateReflectionBridge]

def scopeConclusionDependencySteps : List StepId :=
  [.retainQualifiedScope, .deriveMinimalSurface, .deriveReplicaFixedSurface,
   .constructIntegerReplicas, .stateReplicaFixedSurfaceLocalSetup,
   .stateContinuationAssumptions, .stateNearDefectEinsteinEquations,
   .supplyEinsteinCalculation, .deriveHolographicEntropy,
   .deriveGravityAreaEntropy, .supplyConeCalculation, .translateBoundarySubregion,
   .stateAdsCftEntropyBridge, .stateAdsCftOutputLocalData, .stateScopeAssessment]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .densitySetup, expectedSteps := [.prepareEuclideanDensityMatrix] },
   { claim := .integerReplicas, expectedSteps := [.constructIntegerReplicas] },
   { claim := .replicaContinuation, expectedSteps := [.stateReplicaEntropyContinuation] },
   { claim := .replicaEntropyCalculation, expectedSteps := [.supplyReplicaEntropyCalculation] },
   { claim := .densityEntropy, expectedSteps := densityEntropyDependencySteps },
   { claim := .scalarLocalSetup, expectedSteps := [.stateScalarLocalSetup] },
   { claim := .scalarSetup, expectedSteps := scalarSetupDependencySteps },
   { claim := .scalarCalculation, expectedSteps := [.supplyScalarCalculation] },
   { claim := .scalarAgreement, expectedSteps := scalarAgreementDependencySteps },
   { claim := .fixedSurfaceLocalSetup, expectedSteps := [.stateReplicaFixedSurfaceLocalSetup] },
   { claim := .fixedSurface, expectedSteps := fixedSurfaceDependencySteps },
   { claim := .continuationAssumptions, expectedSteps := [.stateContinuationAssumptions] },
   { claim := .einsteinEquations, expectedSteps := [.stateNearDefectEinsteinEquations] },
   { claim := .einsteinCalculation, expectedSteps := [.supplyEinsteinCalculation] },
   { claim := .minimalSurface, expectedSteps := minimalSurfaceDependencySteps },
   { claim := .coneCalculation, expectedSteps := [.supplyConeCalculation] },
   { claim := .gravityAreaEntropy, expectedSteps := gravityAreaEntropyDependencySteps },
   { claim := .adsCftSetup, expectedSteps := [.translateBoundarySubregion] },
   { claim := .adsCftBridge, expectedSteps := [.stateAdsCftEntropyBridge] },
   { claim := .adsCftOutputLocalData, expectedSteps := [.stateAdsCftOutputLocalData] },
   { claim := .holographicEntropy, expectedSteps := holographicEntropyDependencySteps },
   { claim := .reflectionSetup, expectedSteps := [.stateReflectionSetup] },
   { claim := .reflectionBridge, expectedSteps := [.stateReflectionBridge] },
   { claim := .reflectionInterpretation, expectedSteps := reflectionInterpretationDependencySteps },
   { claim := .scopeAssessment, expectedSteps := [.stateScopeAssessment] },
   { claim := .scopeConclusion, expectedSteps := scopeConclusionDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .densitySetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .integerReplicas, expectedStatuses := [.paperDerivation] },
   { claim := .replicaContinuation, expectedStatuses := [.controlledApproximation] },
   { claim := .replicaEntropyCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .densityEntropy, expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .scalarLocalSetup, expectedStatuses := [.controlledApproximation] },
   { claim := .scalarSetup, expectedStatuses := [.controlledApproximation, .paperDerivation, .physicalPrinciple] },
   { claim := .scalarCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .scalarAgreement, expectedStatuses := [.paperDerivation, .controlledApproximation, .physicalPrinciple] },
   { claim := .fixedSurfaceLocalSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .fixedSurface, expectedStatuses := [.physicalPrinciple, .paperDerivation] },
   { claim := .continuationAssumptions, expectedStatuses := [.controlledApproximation] },
   { claim := .einsteinEquations, expectedStatuses := [.importedResult] },
   { claim := .einsteinCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .minimalSurface, expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation,
       .importedResult] },
   { claim := .coneCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .gravityAreaEntropy, expectedStatuses := [.paperDerivation, .controlledApproximation, .physicalPrinciple,
       .importedResult] },
   { claim := .adsCftSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .adsCftBridge, expectedStatuses := [.interpretiveInference] },
   { claim := .adsCftOutputLocalData, expectedStatuses := [.physicalPrinciple] },
   { claim := .holographicEntropy, expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation,
       .importedResult, .interpretiveInference] },
   { claim := .reflectionSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .reflectionBridge, expectedStatuses := [.interpretiveInference] },
   { claim := .reflectionInterpretation, expectedStatuses := [.interpretiveInference, .physicalPrinciple] },
   { claim := .scopeAssessment, expectedStatuses := [.openObligation] },
   { claim := .scopeConclusion, expectedStatuses := [.openObligation, .paperDerivation, .physicalPrinciple,
       .controlledApproximation, .importedResult, .interpretiveInference] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .euclideanDensityMatrix, expectedRoutes := [] },
   { route := .replicaConstruction, expectedRoutes := [.euclideanDensityMatrix] },
   { route := .scalarExample, expectedRoutes := [.replicaConstruction] },
   { route := .integerReplicaGeometry, expectedRoutes := [.replicaConstruction] },
   { route := .minimalSurfaceCondition, expectedRoutes := [.integerReplicaGeometry] },
   { route := .coneAreaEntropy, expectedRoutes := [.minimalSurfaceCondition] },
   { route := .adsCftEntanglement, expectedRoutes := [.coneAreaEntropy] },
   { route := .reflectionInterpretation, expectedRoutes := [] },
   { route := .scope, expectedRoutes := [.adsCftEntanglement] }]

inductive BoundaryId where
  | integerReplicasNotAnalyticContinuation
  | fixedSurfaceNotEinsteinControl
  | fixedSurfaceNotMinimality
  | minimalTracesNotFullExtrinsicFlatness
  | scalarExampleNotGeneralContinuation
  | classicalAreaNotBoundaryEntanglement
  | classicalAreaNotHigherDerivativeRule
  | classicalAreaNotLorentzianExtension
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .integerReplicasNotAnalyticContinuation =>
      PaperFidelity.Separates
        (integerReplicasWithoutControlledContinuation.HasIntegerReplicaTraceData)
        (integerReplicasWithoutControlledContinuation.HasControlledAnalyticContinuation)
  | .fixedSurfaceNotEinsteinControl =>
      PaperFidelity.Separates
        (fixedSurfaceWithoutEinsteinControl.HasReplicaSymmetricFixedSurface)
        (fixedSurfaceWithoutEinsteinControl.HasNearDefectEinsteinControl)
  | .fixedSurfaceNotMinimality =>
      PaperFidelity.Separates
        (fixedSurfaceWithoutEinsteinControl.HasReplicaSymmetricFixedSurface)
        (fixedSurfaceWithoutEinsteinControl.HasMinimalSurface)
  | .minimalTracesNotFullExtrinsicFlatness =>
      PaperFidelity.Separates
        (minimalSurfaceWithNonzeroShear.HasMinimalSurface)
        (minimalSurfaceWithNonzeroShear.HasVanishingFullExtrinsicCurvature)
  | .scalarExampleNotGeneralContinuation =>
      PaperFidelity.Separates
        (scalarAgreementWithoutGeneralContinuation.HasCalculatedScalarAreaAgreement)
        (scalarAgreementWithoutGeneralContinuation.HasGeneralContinuationJustification)
  | .classicalAreaNotBoundaryEntanglement =>
      PaperFidelity.Separates
        (classicalConeWithoutFurtherBridges.HasClassicalConeAreaEntropy)
        (classicalConeWithoutFurtherBridges.HasBoundaryEntanglementDerivation)
  | .classicalAreaNotHigherDerivativeRule =>
      PaperFidelity.Separates
        (classicalConeWithoutFurtherBridges.HasClassicalConeAreaEntropy)
        (classicalConeWithoutFurtherBridges.HasHigherDerivativeEntropyRule)
  | .classicalAreaNotLorentzianExtension =>
      PaperFidelity.Separates
        (classicalConeWithoutFurtherBridges.HasClassicalConeAreaEntropy)
        (classicalConeWithoutFurtherBridges.HasCovariantLorentzianExtension)

set_option maxRecDepth 3000000 in
set_option maxHeartbeats 2500000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | integerReplicasNotAnalyticContinuation =>
      exact integer_replica_traces_do_not_supply_analytic_continuation
  | fixedSurfaceNotEinsteinControl =>
      exact replica_fixed_surface_does_not_supply_einstein_equations
  | fixedSurfaceNotMinimality =>
      exact replica_fixed_surface_without_einstein_control_is_not_minimal
  | minimalTracesNotFullExtrinsicFlatness =>
      exact vanishing_curvature_traces_do_not_make_the_surface_totally_geodesic
  | scalarExampleNotGeneralContinuation =>
      exact scalar_example_agreement_does_not_justify_general_continuation
  | classicalAreaNotBoundaryEntanglement =>
      exact classical_area_entropy_does_not_supply_boundary_entanglement_bridge
  | classicalAreaNotHigherDerivativeRule =>
      exact classical_area_entropy_does_not_establish_higher_derivative_rule
  | classicalAreaNotLorentzianExtension =>
      exact classical_area_entropy_does_not_establish_lorentzian_extension

theorem fidelity_certificate
    {T : LMTypes}
    (context : SemanticContext T)
    (euclideanDensityMatrix : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .euclideanDensityMatrix)
    (replicaConstruction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .replicaConstruction)
    (scalarExample : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scalarExample)
    (integerReplicaGeometry : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .integerReplicaGeometry)
    (minimalSurfaceCondition : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .minimalSurfaceCondition)
    (coneAreaEntropy : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .coneAreaEntropy)
    (adsCftEntanglement : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .adsCftEntanglement)
    (reflectionInterpretation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .reflectionInterpretation)
    (scope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scope)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | euclideanDensityMatrix => exact euclideanDensityMatrix
  | replicaConstruction => exact replicaConstruction
  | scalarExample => exact scalarExample
  | integerReplicaGeometry => exact integerReplicaGeometry
  | minimalSurfaceCondition => exact minimalSurfaceCondition
  | coneAreaEntropy => exact coneAreaEntropy
  | adsCftEntanglement => exact adsCftEntanglement
  | reflectionInterpretation => exact reflectionInterpretation
  | scope => exact scope

end Fidelity

end PhysicsLogic.Papers.LewkowyczMaldacena2013
