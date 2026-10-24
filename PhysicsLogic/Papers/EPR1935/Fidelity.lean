import PhysicsLogic.Papers.EPR1935.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Einstein-Podolsky-Rosen 1935

The independently reviewed ledgers distinguish the sufficient reality
criterion, empirical correctness versus completeness, noncommuting
single-system alternatives, the printed two-system conditional-wavefunction
calculations, remote certainty and non-disturbance, the separately assumed
same-reality transfer, the completeness reductio, the objection route, and
the author's unconstructed alternative-theory expectation.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.EPR1935

open PhysicsLogic.Logic

namespace Fidelity

def singleSystemAlternativeDependencySteps : List StepId :=
  [.deriveAlternative, .supplySingleSystemCalculation,
    .supplySingleSystemObstructionCalculation]

def conditionalWavefunctionCalculationDependencySteps : List StepId :=
  [.supplyConditionalCalculation]

def sharedRemotePredictionDependencySteps : List StepId :=
  [.realizeSharedPrediction, .stateSeparatedSetup,
    .deriveRemoteCorrelations, .supplyConditionalCalculation,
    .supplyConcretePairCalculation, .statePredictionPrinciple,
    .stateNonDisturbancePrinciple]

def commonRemoteRealityDependencySteps : List StepId :=
  [.deriveCommonRemoteReality, .supplyConditionalCalculation,
    .stateSameRealityTransferPrinciple]

def wavefunctionIncompletenessDependencySteps : List StepId :=
  [.deriveIncompleteness, .stateRealityCriterion, .stateSeparatedSetup,
    .supplyConditionalCalculation, .supplyConcretePairCalculation,
    .statePredictionPrinciple, .stateNonDisturbancePrinciple,
    .deriveCommonRemoteReality, .stateSameRealityTransferPrinciple,
    .supplyObstructionCalculation]

def simultaneousMeasurementObjectionDependencySteps : List StepId :=
  [.rejectObjection, .deriveDistantChoiceDependence,
    .realizeSharedPrediction, .stateSeparatedSetup,
    .deriveRemoteCorrelations, .supplyConditionalCalculation,
    .supplyConcretePairCalculation, .statePredictionPrinciple,
    .stateNonDisturbancePrinciple, .supplyDependenceCalculation,
    .stateRealityIndependence]

def unsuppliedAlternativeTheoryDependencySteps : List StepId :=
  [.retainNoTheorySupplied, .stateTheoryAssessment]

def expectedAlternativeTheoryDependencySteps : List StepId :=
  [.retainTheoryExpectation, .stateTheoryAssessment]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .alternativeResult,
     expectedSteps := singleSystemAlternativeDependencySteps },
   { claim := .conditionalCalculation,
     expectedSteps := conditionalWavefunctionCalculationDependencySteps },
   { claim := .sharedPredictionResult,
     expectedSteps := sharedRemotePredictionDependencySteps },
   { claim := .commonRealityBridge,
     expectedSteps := commonRemoteRealityDependencySteps },
   { claim := .incompletenessResult,
     expectedSteps := wavefunctionIncompletenessDependencySteps },
   { claim := .objectionResult,
     expectedSteps := simultaneousMeasurementObjectionDependencySteps },
   { claim := .noTheorySupplied,
     expectedSteps := unsuppliedAlternativeTheoryDependencySteps },
   { claim := .theoryExpected,
     expectedSteps := expectedAlternativeTheoryDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .alternativeResult,
     expectedStatuses := [.paperDerivation, .importedResult] },
   { claim := .conditionalCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .sharedPredictionResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .commonRealityBridge,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .incompletenessResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .objectionResult,
     expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple] },
   { claim := .noTheorySupplied,
     expectedStatuses := [.openObligation, .authorExpectation] },
   { claim := .theoryExpected,
     expectedStatuses := [.authorExpectation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .criteria, expectedRoutes := [] },
   { route := .singleSystemAlternative, expectedRoutes := [] },
   { route := .separatedConditionalStates, expectedRoutes := [] },
   { route := .remotePrediction,
     expectedRoutes := [.separatedConditionalStates] },
   { route := .commonRemoteReality,
     expectedRoutes := [.separatedConditionalStates] },
   { route := .incompleteness,
     expectedRoutes := [.criteria, .remotePrediction,
       .commonRemoteReality] },
   { route := .simultaneousMeasurementObjection,
     expectedRoutes := [.remotePrediction] },
   { route := .alternativeTheoryScope, expectedRoutes := [] }]

inductive BoundaryId where
  | namedConditionalOutputNotPrintedWavefunctionFormulas
  | printedWavefunctionEquationsNotDistributionalSemantics
  | printedWavefunctionEquationsNotDeltaSifting
  | printedWavefunctionEquationsNotNonzeroJointDistribution
  | nonzeroPlanckScaleNotPositivePhysicalPlanckConstant
  | deltaSiftingNotNonzeroJointDistribution
  | nonzeroJointDistributionNotDeltaSifting
  | distributionalDeclarationNotNonnormalizableIdealization
  | idealDistributionNotFiniteResolutionRegularization
  | finiteResolutionAssertionNotOriginalIdealizationScope
  | predictionCertaintyNotPhysicalNonDisturbance
  | predictionCertaintyNotPhysicalAdmissibility
  | oneRepresentedQuantityNotDescriptionCompleteness
  | noncommutationNotExclusionOfSimultaneousReality
  | absentInteractionNotRemoteCorrelation
  | correlationCalculationNotPredictionReadout
  | predictionReadoutNotNonDisturbanceBridge
  | completedRemotePredictionNotTheoryWorldGrounding
deriving DecidableEq, Repr

open CompletenessFramework.Countermodels
open PhysicsLogic.Framework.RemoteCorrelationPredictionContext.Countermodels

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedConditionalOutputNotPrintedWavefunctionFormulas =>
      PaperFidelity.Separates
        (NamedConditionalWavefunctionOutputAt
          wrongNamedConditionalWavefunctionReadout)
        wrongNamedConditionalWavefunctionReadout.SourceFormulaAt
  | .printedWavefunctionEquationsNotDistributionalSemantics =>
      PaperFidelity.Separates
        zeroDistributionPrintedWavefunctionReadout.PrintedWavefunctionEquationsAt
        zeroDistributionPrintedWavefunctionReadout.DistributionalContinuumSemanticsAt
  | .printedWavefunctionEquationsNotDeltaSifting =>
      PaperFidelity.Separates
        zeroDistributionPrintedWavefunctionReadout.PrintedWavefunctionEquationsAt
        zeroDistributionPrintedWavefunctionReadout.DiracDeltaSiftingAt
  | .printedWavefunctionEquationsNotNonzeroJointDistribution =>
      PaperFidelity.Separates
        zeroDistributionPrintedWavefunctionReadout.PrintedWavefunctionEquationsAt
        zeroDistributionPrintedWavefunctionReadout.JointContinuumDistributionNontrivialAt
  | .nonzeroPlanckScaleNotPositivePhysicalPlanckConstant =>
      PaperFidelity.Separates
        (negativePlanckConstantReadout.planckConstantValue ≠ 0)
        negativePlanckConstantReadout.FormulaDomainAt
  | .deltaSiftingNotNonzeroJointDistribution =>
      PaperFidelity.Separates
        erasedJointDistributionReadout.DiracDeltaSiftingAt
        erasedJointDistributionReadout.JointContinuumDistributionNontrivialAt
  | .nonzeroJointDistributionNotDeltaSifting =>
      PaperFidelity.Separates
        erasedDeltaActionReadout.JointContinuumDistributionNontrivialAt
        erasedDeltaActionReadout.DiracDeltaSiftingAt
  | .distributionalDeclarationNotNonnormalizableIdealization =>
      PaperFidelity.Separates
        (falselyNormalizedIdealStateReadout.distributionalContinuumStateUsed = true)
        falselyNormalizedIdealStateReadout.DistributionalIdealizationScopeAt
  | .idealDistributionNotFiniteResolutionRegularization =>
      PaperFidelity.Separates
        physicalDistributionalContinuumReadout.DistributionalIdealizationScopeAt
        (physicalDistributionalContinuumReadout.finiteResolutionRegularizationSupplied =
          true)
  | .finiteResolutionAssertionNotOriginalIdealizationScope =>
      PaperFidelity.Separates
        (falselyRegularizedIdealStateReadout.finiteResolutionRegularizationSupplied =
          true)
        falselyRegularizedIdealStateReadout.DistributionalIdealizationScopeAt
  | .predictionCertaintyNotPhysicalNonDisturbance =>
      PaperFidelity.Separates
        (certaintyWithoutNonDisturbance.predictableWithCertainty () () ())
        (certaintyWithoutNonDisturbance.leavesUndisturbed () () ())
  | .predictionCertaintyNotPhysicalAdmissibility =>
      PaperFidelity.Separates
        (certaintyWithoutNonDisturbance.predictableWithCertainty () () ())
        (certaintyWithoutNonDisturbance.physicallyAdmissible () ())
  | .oneRepresentedQuantityNotDescriptionCompleteness =>
      PaperFidelity.Separates
        (oneQuantityOnly.representedBy () false ())
        (oneQuantityOnly.CompleteAt () ())
  | .noncommutationNotExclusionOfSimultaneousReality =>
      PaperFidelity.Separates
        (quantitiesDoNotCommute noncommutingWithTwoRealityAssignments)
        (¬quantitiesAreSimultaneouslyReal
          noncommutingWithTwoRealityAssignments)
  | .absentInteractionNotRemoteCorrelation =>
      PaperFidelity.Separates
        (noLongerInteracting separatedWithoutCorrelation)
        (remoteCorrelationAvailable separatedWithoutCorrelation)
  | .correlationCalculationNotPredictionReadout =>
      PaperFidelity.Separates
        (correlationWithoutPredictionBridge.Setup ∧
          correlationWithoutPredictionBridge.CorrelationCalculation)
        correlationWithoutPredictionBridge.PredictionReadoutBridge
  | .predictionReadoutNotNonDisturbanceBridge =>
      PaperFidelity.Separates
        predictionWithoutNonDisturbance.PredictionReadoutBridge
        predictionWithoutNonDisturbance.NonDisturbanceBridge
  | .completedRemotePredictionNotTheoryWorldGrounding =>
      PaperFidelity.Separates
        completedTechnicalContext.EstablishedRemoteCorrelationPrediction
        (completedTechnicalContext.TheoryModelGrounding
          theoryRejectsNonDisturbance .selected .selected)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedConditionalOutputNotPrintedWavefunctionFormulas =>
      exact named_conditional_wavefunction_output_does_not_retain_source_formulas
  | printedWavefunctionEquationsNotDistributionalSemantics =>
      obtain ⟨printed, _delta, _deltaAction, _jointAction, notSemantics⟩ :=
        printed_equations_allow_zero_delta_action_and_zero_joint_distribution
      exact ⟨printed, notSemantics⟩
  | printedWavefunctionEquationsNotDeltaSifting =>
      obtain ⟨printed, _delta, deltaAction, _jointAction, _notSemantics⟩ :=
        printed_equations_allow_zero_delta_action_and_zero_joint_distribution
      refine ⟨printed, ?_⟩
      intro sifting
      have vanishing := deltaAction 0 (fun _ => (1 : Complex))
      have evaluation := sifting 0 (fun _ => (1 : Complex))
      rw [vanishing] at evaluation
      norm_num at evaluation
  | printedWavefunctionEquationsNotNonzeroJointDistribution =>
      obtain ⟨printed, _delta, _deltaAction, jointAction, _notSemantics⟩ :=
        printed_equations_allow_zero_delta_action_and_zero_joint_distribution
      refine ⟨printed, ?_⟩
      intro nonzero
      exact nonzero
        (jointAction
          zeroDistributionPrintedWavefunctionReadout.selectedJointDistributionTestFunction)
  | nonzeroPlanckScaleNotPositivePhysicalPlanckConstant =>
      exact nonzero_planck_scale_need_not_be_physically_positive
  | deltaSiftingNotNonzeroJointDistribution =>
      exact delta_sifting_does_not_supply_nonzero_joint_distribution
  | nonzeroJointDistributionNotDeltaSifting =>
      exact nonzero_joint_distribution_does_not_supply_delta_sifting
  | distributionalDeclarationNotNonnormalizableIdealization =>
      exact distributional_state_declaration_does_not_imply_nonnormalizability
  | idealDistributionNotFiniteResolutionRegularization =>
      exact
        ideal_distributional_state_does_not_supply_finite_resolution_regularization
  | finiteResolutionAssertionNotOriginalIdealizationScope =>
      exact asserted_finite_resolution_regularization_changes_source_scope
  | predictionCertaintyNotPhysicalNonDisturbance =>
      obtain ⟨certainty, notDisturbed, _notAdmissible⟩ :=
        certainty_alone_does_not_apply_the_reality_criterion
      exact ⟨certainty, notDisturbed⟩
  | predictionCertaintyNotPhysicalAdmissibility =>
      obtain ⟨certainty, _notDisturbed, notAdmissible⟩ :=
        certainty_alone_does_not_apply_the_reality_criterion
      exact ⟨certainty, notAdmissible⟩
  | oneRepresentedQuantityNotDescriptionCompleteness =>
      exact representing_one_quantity_does_not_make_description_complete
  | noncommutationNotExclusionOfSimultaneousReality =>
      obtain ⟨noncommuting, simultaneouslyReal⟩ :=
        noncommutation_alone_does_not_exclude_simultaneous_reality
      exact ⟨noncommuting, fun notReal => notReal simultaneouslyReal⟩
  | absentInteractionNotRemoteCorrelation =>
      exact absence_of_interaction_does_not_by_itself_supply_correlation
  | correlationCalculationNotPredictionReadout =>
      obtain ⟨setup, correlation, notPrediction⟩ :=
        a_correlation_calculation_does_not_supply_prediction_readout
      exact ⟨⟨setup, correlation⟩, notPrediction⟩
  | predictionReadoutNotNonDisturbanceBridge =>
      exact certainty_does_not_supply_non_disturbance
  | completedRemotePredictionNotTheoryWorldGrounding =>
      exact completed_remote_prediction_does_not_supply_theory_model_grounding

theorem fidelity_certificate
    {T : EPRTypes}
    (context : SemanticContext T)
    (criteria : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .criteria)
    (single : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .singleSystemAlternative)
    (separated : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .separatedConditionalStates)
    (prediction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .remotePrediction)
    (commonReality : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .commonRemoteReality)
    (incompleteness : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .incompleteness)
    (objection : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .simultaneousMeasurementObjection)
    (alternativeTheory : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .alternativeTheoryScope) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | criteria => exact criteria
  | singleSystemAlternative => exact single
  | separatedConditionalStates => exact separated
  | remotePrediction => exact prediction
  | commonRemoteReality => exact commonReality
  | incompleteness => exact incompleteness
  | simultaneousMeasurementObjection => exact objection
  | alternativeTheoryScope => exact alternativeTheory

end Fidelity

end PhysicsLogic.Papers.EPR1935
