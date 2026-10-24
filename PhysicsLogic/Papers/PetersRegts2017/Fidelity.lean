import PhysicsLogic.Papers.PetersRegts2017.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for PetersRegts2017

Hard-core real contraction, complex tubes, internal recurrence invariance, final-root cancellation, strict univariate domains, multivariate product counterexamples, threshold endpoints, and approximation bridges remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.PetersRegts2017

open PhysicsLogic.Logic

namespace Fidelity

open HardCoreZeroFramework.Countermodels

def ratioResultDependencySteps : List StepId :=
  [.deriveRatioResult, .stateModelSetup, .stateWitnessVertexMembership,
   .supplyRatioCalculation]

def angularResultDependencySteps : List StepId :=
  [.deriveAngularResult, .stateModelSetup, .stateWitnessVertexMembership,
   .supplyRatioCalculation, .stateAngularSetup, .supplyAngularInvariant,
   .supplyAngularFinalBound, .supplyAngularFinal]

def treeResultDependencySteps : List StepId :=
  [.deriveTreeResult, .stateThresholdSetup, .supplyTreeCalculation]

def optimalityResultDependencySteps : List StepId :=
  [.deriveOptimalityResult, .deriveTreeResult, .stateThresholdSetup,
   .supplyTreeCalculation, .importBifurcationInput, .supplyBoundaryCalculation]

def coordinateResultDependencySteps : List StepId :=
  [.deriveCoordinateResult, .stateThresholdSetup, .supplyCoordinateCalculation]

def contractionResultDependencySteps : List StepId :=
  [.deriveContractionResult, .deriveCoordinateResult, .stateThresholdSetup,
   .supplyCoordinateCalculation, .supplyContractionCalculation]

def domainResultDependencySteps : List StepId :=
  [.deriveDomainResult, .deriveContractionResult, .deriveCoordinateResult,
   .stateThresholdSetup, .supplyCoordinateCalculation, .supplyContractionCalculation,
   .supplyDomainConstruction]

def weitzResultDependencySteps : List StepId :=
  [.deriveWeitzResult, .supplyWeitzCalculation]

def tubeResultDependencySteps : List StepId :=
  [.deriveTubeResult, .supplyRatioCalculation, .deriveDomainResult,
   .deriveContractionResult, .deriveCoordinateResult, .stateThresholdSetup,
   .supplyCoordinateCalculation, .supplyContractionCalculation,
   .supplyDomainConstruction, .deriveWeitzResult, .supplyWeitzCalculation,
   .supplyEmptyBase, .supplyRecurrenceControl, .supplyCancellationCalculation,
   .supplyInductionStep]

def sokalResultDependencySteps : List StepId :=
  [.deriveSokalResult, .deriveTubeResult, .supplyRatioCalculation,
   .deriveDomainResult, .deriveContractionResult, .deriveCoordinateResult,
   .stateThresholdSetup, .supplyCoordinateCalculation, .supplyContractionCalculation,
   .supplyDomainConstruction, .deriveWeitzResult, .supplyWeitzCalculation,
   .supplyEmptyBase, .supplyRecurrenceControl, .supplyCancellationCalculation,
   .supplyInductionStep, .supplyUnivariateConstruction]

def algorithmResultDependencySteps : List StepId :=
  [.deriveAlgorithmResult, .deriveSokalResult, .deriveTubeResult,
   .supplyRatioCalculation, .deriveDomainResult, .deriveContractionResult,
   .deriveCoordinateResult, .stateThresholdSetup, .supplyCoordinateCalculation,
   .supplyContractionCalculation, .supplyDomainConstruction, .deriveWeitzResult,
   .supplyWeitzCalculation, .supplyEmptyBase, .supplyRecurrenceControl,
   .supplyCancellationCalculation, .supplyInductionStep,
   .supplyUnivariateConstruction, .importInterpolationBridge]

def counterexampleResultDependencySteps : List StepId :=
  [.deriveCounterexampleResult, .deriveSokalResult, .deriveTubeResult,
   .supplyRatioCalculation, .deriveDomainResult, .deriveContractionResult,
   .deriveCoordinateResult, .stateThresholdSetup, .supplyCoordinateCalculation,
   .supplyContractionCalculation, .supplyDomainConstruction, .deriveWeitzResult,
   .supplyWeitzCalculation, .supplyEmptyBase, .supplyRecurrenceControl,
   .supplyCancellationCalculation, .supplyInductionStep,
   .supplyUnivariateConstruction, .supplyCounterexampleCalculation,
   .supplyCounterexampleExclusionBridge]

def scopeResultDependencySteps : List StepId :=
  [.deriveScopeResult, .stateScopeAssessment]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .modelSetup, expectedSteps := [.stateModelSetup] },
   { claim := .vertexMembership, expectedSteps := [.stateWitnessVertexMembership] },
   { claim := .ratioCalculation, expectedSteps := [.supplyRatioCalculation] },
   { claim := .ratioResult, expectedSteps := ratioResultDependencySteps },
   { claim := .angularSetup, expectedSteps := [.stateAngularSetup] },
   { claim := .angularInvariant, expectedSteps := [.supplyAngularInvariant] },
   { claim := .angularFinalBound, expectedSteps := [.supplyAngularFinalBound] },
   { claim := .angularFinal, expectedSteps := [.supplyAngularFinal] },
   { claim := .angularResult, expectedSteps := angularResultDependencySteps },
   { claim := .thresholdSetup, expectedSteps := [.stateThresholdSetup] },
   { claim := .treeCalculation, expectedSteps := [.supplyTreeCalculation] },
   { claim := .treeResult, expectedSteps := treeResultDependencySteps },
   { claim := .bifurcationInput, expectedSteps := [.importBifurcationInput] },
   { claim := .boundaryCalculation, expectedSteps := [.supplyBoundaryCalculation] },
   { claim := .optimalityResult, expectedSteps := optimalityResultDependencySteps },
   { claim := .coordinateCalculation, expectedSteps := [.supplyCoordinateCalculation] },
   { claim := .coordinateResult, expectedSteps := coordinateResultDependencySteps },
   { claim := .contractionCalculation, expectedSteps := [.supplyContractionCalculation] },
   { claim := .contractionResult, expectedSteps := contractionResultDependencySteps },
   { claim := .domainCalculation, expectedSteps := [.supplyDomainConstruction] },
   { claim := .domainResult, expectedSteps := domainResultDependencySteps },
   { claim := .weitzCalculation, expectedSteps := [.supplyWeitzCalculation] },
   { claim := .weitzResult, expectedSteps := weitzResultDependencySteps },
   { claim := .baseCalculation, expectedSteps := [.supplyEmptyBase] },
   { claim := .recurrenceControl, expectedSteps := [.supplyRecurrenceControl] },
   { claim := .cancellationCalculation, expectedSteps := [.supplyCancellationCalculation] },
   { claim := .inductionStep, expectedSteps := [.supplyInductionStep] },
   { claim := .tubeResult, expectedSteps := tubeResultDependencySteps },
   { claim := .univariateConstruction, expectedSteps := [.supplyUnivariateConstruction] },
   { claim := .sokalResult, expectedSteps := sokalResultDependencySteps },
   { claim := .interpolationBridge, expectedSteps := [.importInterpolationBridge] },
   { claim := .algorithmResult, expectedSteps := algorithmResultDependencySteps },
   { claim := .counterexampleCalculation, expectedSteps := [.supplyCounterexampleCalculation] },
   { claim := .counterexampleExclusionBridge, expectedSteps := [.supplyCounterexampleExclusionBridge] },
   { claim := .counterexampleResult, expectedSteps := counterexampleResultDependencySteps },
   { claim := .scopeAssessment, expectedSteps := [.stateScopeAssessment] },
   { claim := .scopeResult, expectedSteps := scopeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .modelSetup, expectedStatuses := [.definition] },
   { claim := .vertexMembership, expectedStatuses := [.definition] },
   { claim := .ratioCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .ratioResult, expectedStatuses := [.paperDerivation, .definition] },
   { claim := .angularSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .angularInvariant, expectedStatuses := [.paperDerivation] },
   { claim := .angularFinalBound, expectedStatuses := [.paperDerivation] },
   { claim := .angularFinal, expectedStatuses := [.paperDerivation] },
   { claim := .angularResult, expectedStatuses := [.paperDerivation, .definition, .physicalPrinciple] },
   { claim := .thresholdSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .treeCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .treeResult, expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .bifurcationInput, expectedStatuses := [.importedResult] },
   { claim := .boundaryCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .optimalityResult, expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult] },
   { claim := .coordinateCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .coordinateResult, expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .contractionCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .contractionResult, expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .domainCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .domainResult, expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .weitzCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .weitzResult, expectedStatuses := [.paperDerivation] },
   { claim := .baseCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .recurrenceControl, expectedStatuses := [.paperDerivation] },
   { claim := .cancellationCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .inductionStep, expectedStatuses := [.paperDerivation] },
   { claim := .tubeResult, expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .univariateConstruction, expectedStatuses := [.paperDerivation] },
   { claim := .sokalResult, expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .interpolationBridge, expectedStatuses := [.importedResult] },
   { claim := .algorithmResult, expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult] },
   { claim := .counterexampleCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .counterexampleExclusionBridge, expectedStatuses := [.paperDerivation] },
   { claim := .counterexampleResult, expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .scopeAssessment, expectedStatuses := [.physicalPrinciple] },
   { claim := .scopeResult, expectedStatuses := [.paperDerivation, .physicalPrinciple] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .modelAndRatio, expectedRoutes := [] },
   { route := .angularWarmup, expectedRoutes := [.modelAndRatio] },
   { route := .regularTreeAndOptimality, expectedRoutes := [] },
   { route := .explicitCoordinateContraction, expectedRoutes := [.regularTreeAndOptimality] },
   { route := .complexInvariantDomain, expectedRoutes := [.explicitCoordinateContraction] },
   { route := .finiteGraphInduction, expectedRoutes := [.modelAndRatio, .complexInvariantDomain] },
   { route := .univariateAndAlgorithmicConsequences, expectedRoutes := [.finiteGraphInduction] },
   { route := .multivariateLimitationAndScope, expectedRoutes := [.univariateAndAlgorithmicConsequences] }]

inductive BoundaryId where
  | independentSetSumNotUnconstrainedOccupationSum
  | constantActivityNonvanishingNotMultivariateNonvanishing
  | finiteConfigurationSumNotUncontrolledNonvanishing
  | realContractionNotComplexTube
  | internalRecurrenceNotFinalRootExclusion
  | univariateDomainNotMultivariateProductNonvanishing
  | strictDomainNotThresholdEndpoint
  | zeroFreeDomainNotApproximationAlgorithm
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .independentSetSumNotUnconstrainedOccupationSum =>
      PaperFidelity.Separates
        SourceIndependentSetConfigurationSumAvailable
        SourceAdjacentOccupationRestrictionErased
  | .constantActivityNonvanishingNotMultivariateNonvanishing =>
      PaperFidelity.Separates
        SourceConstantActivityPartitionNonvanishing
        SourceMultivariateAssignmentPartitionNonvanishing
  | .finiteConfigurationSumNotUncontrolledNonvanishing =>
      PaperFidelity.Separates
        SourceFiniteHardCoreConfigurationSumExists
        SourceUncontrolledActivityPartitionNonvanishing
  | .realContractionNotComplexTube =>
      PaperFidelity.Separates
        (realContractionWithoutComplexTube.HasUniformRealContraction)
        (realContractionWithoutComplexTube.HasComplexTubeContraction)
  | .internalRecurrenceNotFinalRootExclusion =>
      PaperFidelity.Separates
        (internalInvarianceWithoutFinalExclusion.HasInternalRecurrenceInvariance)
        (internalInvarianceWithoutFinalExclusion.HasFinalRootCancellationExclusion)
  | .univariateDomainNotMultivariateProductNonvanishing =>
      PaperFidelity.Separates
        (separationModel.HasStrictUnivariateZeroFreeDomain ∧ separationModel.HasLiteralMultivariateCounterexample)
        (separationModel.HasLiteralMultivariateProductNonvanishing)
  | .strictDomainNotThresholdEndpoint =>
      PaperFidelity.Separates
        (separationModel.HasStrictUnivariateZeroFreeDomain ∧ separationModel.HasNearbyThresholdZero)
        (separationModel.HasThresholdEndpointNeighborhood)
  | .zeroFreeDomainNotApproximationAlgorithm =>
      PaperFidelity.Separates
        (separationModel.HasStrictUnivariateZeroFreeDomain)
        (separationModel.HasDeterministicApproximation)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 1700000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | independentSetSumNotUnconstrainedOccupationSum =>
      exact independent_set_sum_is_not_unrestricted_binary_configuration_sum
  | constantActivityNonvanishingNotMultivariateNonvanishing =>
      exact constant_activity_sum_does_not_control_arbitrary_multivariate_sum
  | finiteConfigurationSumNotUncontrolledNonvanishing =>
      exact finite_independent_set_sum_does_not_imply_uncontrolled_nonvanishing
  | realContractionNotComplexTube =>
      exact real_contraction_does_not_supply_complex_tube_control
  | internalRecurrenceNotFinalRootExclusion =>
      exact internal_invariance_does_not_supply_final_root_exclusion
  | univariateDomainNotMultivariateProductNonvanishing =>
      exact by have w := univariate_domain_does_not_imply_literal_multivariate_product_domain; exact ⟨⟨w.1, w.2.1⟩, w.2.2⟩
  | strictDomainNotThresholdEndpoint =>
      exact by have w := strict_threshold_interval_does_not_include_the_endpoint; exact ⟨⟨w.1, w.2.1⟩, w.2.2⟩
  | zeroFreeDomainNotApproximationAlgorithm =>
      exact zero_free_domain_alone_does_not_supply_approximation_algorithm

theorem fidelity_certificate
    {T : HardCoreZeroTypes}
    (context : SemanticContext T)
    (modelAndRatio : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .modelAndRatio)
    (angularWarmup : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .angularWarmup)
    (regularTreeAndOptimality : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .regularTreeAndOptimality)
    (explicitCoordinateContraction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .explicitCoordinateContraction)
    (complexInvariantDomain : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .complexInvariantDomain)
    (finiteGraphInduction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteGraphInduction)
    (univariateAndAlgorithmicConsequences : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .univariateAndAlgorithmicConsequences)
    (multivariateLimitationAndScope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .multivariateLimitationAndScope)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | modelAndRatio => exact modelAndRatio
  | angularWarmup => exact angularWarmup
  | regularTreeAndOptimality => exact regularTreeAndOptimality
  | explicitCoordinateContraction => exact explicitCoordinateContraction
  | complexInvariantDomain => exact complexInvariantDomain
  | finiteGraphInduction => exact finiteGraphInduction
  | univariateAndAlgorithmicConsequences => exact univariateAndAlgorithmicConsequences
  | multivariateLimitationAndScope => exact multivariateLimitationAndScope

end Fidelity

end PhysicsLogic.Papers.PetersRegts2017
