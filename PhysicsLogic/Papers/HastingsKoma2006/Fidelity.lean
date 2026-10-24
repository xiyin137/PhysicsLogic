import PhysicsLogic.Papers.HastingsKoma2006.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for HastingsKoma2006

All original source claims preserve interaction-tail-controlled Lieb-Robinson propagation, spectral filtering and spectral gap, printed corrected bosonic clustering, distinct fermionic and corrected bosonic channels, self-similarity, ground-state degeneracy growth, and thermodynamic extensions.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.HastingsKoma2006

open PhysicsLogic.Logic

namespace Fidelity

open PaperFramework.Countermodels
open PhysicsLogic.Framework.QuantumGroundSector

def powerLawPropagationDependencySteps : List StepId :=
  [.derivePowerLawPropagation, .statePowerLawSetup, .supplyPowerLawSupportChain,
   .supplyPowerLawCalculation, .supplyPowerLawInterpretation]

def exponentialPropagationDependencySteps : List StepId :=
  [.deriveExponentialPropagation, .stateExponentialSetup, .supplyExponentialSupportChain,
   .supplyExponentialCalculation, .supplyPropagationInterpretation]

def spectralFilteringDependencySteps : List StepId :=
  [.deriveSpectralFiltering, .stateFilteringSetup, .supplySpectralDecomposition,
   .supplyGaussianFilterLemma, .supplyFilteringCalculation]

def thermodynamicTransferDependencySteps : List StepId :=
  [.transferThermodynamicLimit, .stateFiniteVolumeSetup, .supplyFiniteVolumeTransfer]

def bosonicClusteringDependencySteps : List StepId :=
  [.deriveBosonicClustering, .stateBosonicSetup, .supplyRealTimeIntegral,
   .supplyDecayOptimization, .transferThermodynamicLimit, .stateFiniteVolumeSetup,
   .supplyFiniteVolumeTransfer, .supplyBosonicCalculation]

def fermionicDecayDependencySteps : List StepId :=
  [.deriveFermionicDecay, .stateFermionicSetup, .supplyFermionicRealTimeIntegral,
   .supplyFermionicDecayOptimization, .supplyFermionicCalculation, .supplyProjectionIdentity,
   .supplyFermionicBridge]

def selfSimilarityStrengtheningDependencySteps : List StepId :=
  [.deriveSelfSimilarityStrengthening, .stateSelfSimilaritySetup, .supplySelfSimilarityMatrix,
   .supplySelfSimilarityBridge]

def uOneModelUpgradeDependencySteps : List StepId :=
  [.deriveUOneModelUpgrade, .stateUOneSetup, .supplyImportedUOneDecay,
   .supplyTranslationSelfSimilarity, .deriveBosonicClustering, .stateBosonicSetup,
   .supplyRealTimeIntegral, .supplyDecayOptimization, .transferThermodynamicLimit,
   .stateFiniteVolumeSetup, .supplyFiniteVolumeTransfer, .supplyBosonicCalculation,
   .supplyUOneUpgradeCalculation]

def infiniteDegeneracyExtensionDependencySteps : List StepId :=
  [.deriveInfiniteDegeneracyExtension, .stateInfiniteDegeneracySetup,
   .supplyInfiniteDegeneracyMatrix, .supplyInfiniteDegeneracyCalculation]

def completeResultDependencySteps : List StepId :=
  [.assembleCompleteResult, .derivePowerLawPropagation, .statePowerLawSetup,
   .supplyPowerLawSupportChain, .supplyPowerLawCalculation, .supplyPowerLawInterpretation,
   .deriveExponentialPropagation, .stateExponentialSetup, .supplyExponentialSupportChain,
   .supplyExponentialCalculation, .supplyPropagationInterpretation, .deriveSpectralFiltering,
   .stateFilteringSetup, .supplySpectralDecomposition, .supplyGaussianFilterLemma,
   .supplyFilteringCalculation, .deriveBosonicClustering, .stateBosonicSetup,
   .supplyRealTimeIntegral, .supplyDecayOptimization, .transferThermodynamicLimit,
   .stateFiniteVolumeSetup, .supplyFiniteVolumeTransfer, .supplyBosonicCalculation,
   .deriveFermionicDecay, .stateFermionicSetup, .supplyFermionicRealTimeIntegral,
   .supplyFermionicDecayOptimization, .supplyFermionicCalculation, .supplyProjectionIdentity,
   .supplyFermionicBridge, .deriveSelfSimilarityStrengthening, .stateSelfSimilaritySetup,
   .supplySelfSimilarityMatrix, .supplySelfSimilarityBridge, .deriveUOneModelUpgrade,
   .stateUOneSetup, .supplyImportedUOneDecay, .supplyTranslationSelfSimilarity,
   .supplyUOneUpgradeCalculation, .deriveInfiniteDegeneracyExtension,
   .stateInfiniteDegeneracySetup, .supplyInfiniteDegeneracyMatrix,
   .supplyInfiniteDegeneracyCalculation, .recordPaperScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .powerLawSetup, expectedSteps := [.statePowerLawSetup] },
   { claim := .powerLawSupportChain, expectedSteps := [.supplyPowerLawSupportChain] },
   { claim := .powerLawCalculation, expectedSteps := [.supplyPowerLawCalculation] },
   { claim := .powerLawInterpretation, expectedSteps := [.supplyPowerLawInterpretation] },
   { claim := .powerLawPropagation, expectedSteps := powerLawPropagationDependencySteps },
   { claim := .exponentialSetup, expectedSteps := [.stateExponentialSetup] },
   { claim := .exponentialSupportChain, expectedSteps := [.supplyExponentialSupportChain] },
   { claim := .exponentialCalculation, expectedSteps := [.supplyExponentialCalculation] },
   { claim := .propagationInterpretation, expectedSteps := [.supplyPropagationInterpretation] },
   { claim := .exponentialPropagation, expectedSteps := exponentialPropagationDependencySteps },
   { claim := .filteringSetup, expectedSteps := [.stateFilteringSetup] },
   { claim := .spectralDecomposition, expectedSteps := [.supplySpectralDecomposition] },
   { claim := .gaussianFilterLemma, expectedSteps := [.supplyGaussianFilterLemma] },
   { claim := .filteringCalculation, expectedSteps := [.supplyFilteringCalculation] },
   { claim := .spectralFiltering, expectedSteps := spectralFilteringDependencySteps },
   { claim := .bosonicSetup, expectedSteps := [.stateBosonicSetup] },
   { claim := .realTimeIntegral, expectedSteps := [.supplyRealTimeIntegral] },
   { claim := .decayOptimization, expectedSteps := [.supplyDecayOptimization] },
   { claim := .finiteVolumeSetup, expectedSteps := [.stateFiniteVolumeSetup] },
   { claim := .finiteVolumeTransfer, expectedSteps := [.supplyFiniteVolumeTransfer] },
   { claim := .thermodynamicTransfer, expectedSteps := thermodynamicTransferDependencySteps },
   { claim := .bosonicCalculation, expectedSteps := [.supplyBosonicCalculation] },
   { claim := .bosonicClustering, expectedSteps := bosonicClusteringDependencySteps },
   { claim := .fermionicSetup, expectedSteps := [.stateFermionicSetup] },
   { claim := .fermionicRealTimeIntegral, expectedSteps := [.supplyFermionicRealTimeIntegral] },
   { claim := .fermionicDecayOptimization, expectedSteps := [.supplyFermionicDecayOptimization] },
   { claim := .fermionicCalculation, expectedSteps := [.supplyFermionicCalculation] },
   { claim := .projectionIdentity, expectedSteps := [.supplyProjectionIdentity] },
   { claim := .fermionicBridge, expectedSteps := [.supplyFermionicBridge] },
   { claim := .fermionicDecay, expectedSteps := fermionicDecayDependencySteps },
   { claim := .selfSimilaritySetup, expectedSteps := [.stateSelfSimilaritySetup] },
   { claim := .selfSimilarityMatrix, expectedSteps := [.supplySelfSimilarityMatrix] },
   { claim := .selfSimilarityBridge, expectedSteps := [.supplySelfSimilarityBridge] },
   { claim := .selfSimilarityStrengthening, expectedSteps := selfSimilarityStrengtheningDependencySteps },
   { claim := .uOneSetup, expectedSteps := [.stateUOneSetup] },
   { claim := .importedUOneDecay, expectedSteps := [.supplyImportedUOneDecay] },
   { claim := .translationSelfSimilarity, expectedSteps := [.supplyTranslationSelfSimilarity] },
   { claim := .uOneUpgradeCalculation, expectedSteps := [.supplyUOneUpgradeCalculation] },
   { claim := .uOneModelUpgrade, expectedSteps := uOneModelUpgradeDependencySteps },
   { claim := .infiniteDegeneracySetup, expectedSteps := [.stateInfiniteDegeneracySetup] },
   { claim := .infiniteDegeneracyMatrix, expectedSteps := [.supplyInfiniteDegeneracyMatrix] },
   { claim := .infiniteDegeneracyCalculation, expectedSteps := [.supplyInfiniteDegeneracyCalculation] },
   { claim := .infiniteDegeneracyExtension, expectedSteps := infiniteDegeneracyExtensionDependencySteps },
   { claim := .paperScope, expectedSteps := [.recordPaperScope] },
   { claim := .completeResult, expectedSteps := completeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .powerLawSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .powerLawSupportChain,
     expectedStatuses := [.paperDerivation] },
   { claim := .powerLawCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .powerLawInterpretation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .powerLawPropagation,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation, .interpretiveInference] },
   { claim := .exponentialSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .exponentialSupportChain,
     expectedStatuses := [.paperDerivation] },
   { claim := .exponentialCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .propagationInterpretation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .exponentialPropagation,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation, .interpretiveInference] },
   { claim := .filteringSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .spectralDecomposition,
     expectedStatuses := [.paperDerivation] },
   { claim := .gaussianFilterLemma,
     expectedStatuses := [.paperDerivation] },
   { claim := .filteringCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .spectralFiltering,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation] },
   { claim := .bosonicSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .realTimeIntegral,
     expectedStatuses := [.paperDerivation] },
   { claim := .decayOptimization,
     expectedStatuses := [.paperDerivation] },
   { claim := .finiteVolumeSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .finiteVolumeTransfer,
     expectedStatuses := [.paperDerivation] },
   { claim := .thermodynamicTransfer,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .bosonicCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .bosonicClustering,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation] },
   { claim := .fermionicSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .fermionicRealTimeIntegral,
     expectedStatuses := [.paperDerivation] },
   { claim := .fermionicDecayOptimization,
     expectedStatuses := [.paperDerivation] },
   { claim := .fermionicCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .projectionIdentity,
     expectedStatuses := [.paperDerivation] },
   { claim := .fermionicBridge,
     expectedStatuses := [.paperDerivation] },
   { claim := .fermionicDecay,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation] },
   { claim := .selfSimilaritySetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .selfSimilarityMatrix,
     expectedStatuses := [.paperDerivation] },
   { claim := .selfSimilarityBridge,
     expectedStatuses := [.paperDerivation] },
   { claim := .selfSimilarityStrengthening,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation] },
   { claim := .uOneSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .importedUOneDecay,
     expectedStatuses := [.importedResult] },
   { claim := .translationSelfSimilarity,
     expectedStatuses := [.interpretiveInference] },
   { claim := .uOneUpgradeCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .uOneModelUpgrade,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .importedResult, .interpretiveInference, .paperDerivation] },
   { claim := .infiniteDegeneracySetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .infiniteDegeneracyMatrix,
     expectedStatuses := [.paperDerivation] },
   { claim := .infiniteDegeneracyCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .infiniteDegeneracyExtension,
     expectedStatuses := [.logicalRule, .controlledApproximation, .paperDerivation] },
   { claim := .paperScope,
     expectedStatuses := [.paperDerivation] },
   { claim := .completeResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation, .interpretiveInference, .importedResult, .controlledApproximation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .powerLawPropagation, expectedRoutes := [] },
   { route := .exponentialPropagation, expectedRoutes := [] },
   { route := .spectralFiltering, expectedRoutes := [] },
   { route := .bosonicCorrectedClustering, expectedRoutes := [.powerLawPropagation, .exponentialPropagation, .spectralFiltering] },
   { route := .fermionicCorrelationDecay, expectedRoutes := [.powerLawPropagation, .exponentialPropagation, .spectralFiltering] },
   { route := .selfSimilarityStrengthening, expectedRoutes := [.bosonicCorrectedClustering] },
   { route := .uOneModelUpgrade, expectedRoutes := [.bosonicCorrectedClustering] },
   { route := .infiniteDegeneracyExtension, expectedRoutes := [.bosonicCorrectedClustering] },
   { route := .completeScopedResult, expectedRoutes := [.powerLawPropagation, .exponentialPropagation, .spectralFiltering, .bosonicCorrectedClustering, .fermionicCorrelationDecay, .selfSimilarityStrengthening, .uOneModelUpgrade, .infiniteDegeneracyExtension] }]

inductive BoundaryId where
  | namedCorrectedClusteringNotPrintedBound
  | spectralGapNotControlledInteractionDecay
  | propagationBoundNotSpectralFilter
  | correctedBosonicClusteringNotRawDecay
  | actualGroundVectorNotTraceIdentity
  | uniformQuasiDegeneracyNotExactFiniteDegeneracy
  | actualFiniteBandNotExactKernel
  | uniformlyGappedIsingCorrectionNotRawDecay
  | stretchedDecayNotExponentialUpgrade
  | finiteDegeneracyNotDistantSelfSimilarity
  | finiteVolumeDegeneracyNotControlledGrowth
  | exponentialClusteringNotSpectralGap
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedCorrectedClusteringNotPrintedBound =>
      PaperFidelity.Separates
        (CorrectedBosonicClusteringFormulaReadout.Countermodels.correctedClusteringDomainAndRatesAt CorrectedBosonicClusteringFormulaReadout.Countermodels.wrongNamedCorrectedBosonicClustering)
        (CorrectedBosonicClusteringFormulaReadout.Countermodels.wrongNamedCorrectedBosonicClustering.SourceFormulaAt)
  | .spectralGapNotControlledInteractionDecay =>
      PaperFidelity.Separates
        (positiveSpectralGap gappedSystemWithoutInteractionControl)
        (interactionDecayControlled gappedSystemWithoutInteractionControl)
  | .propagationBoundNotSpectralFilter =>
      PaperFidelity.Separates
        (propagationEstimate propagationWithoutSpectralFilter)
        (spectralFilterAvailable propagationWithoutSpectralFilter)
  | .correctedBosonicClusteringNotRawDecay =>
      PaperFidelity.Separates
        (correctedBosonicClustering correctedClusteringWithNondecayingGroundSector)
        (rawBosonicCorrelationDecays correctedClusteringWithNondecayingGroundSector)
  | .actualGroundVectorNotTraceIdentity =>
      PaperFidelity.Separates
        (GroundSectorControls.ActualDegenerateGroundSector ∧
          GroundSectorControls.degenerateSector.averageFunctional.GroundAverageIdentityAt)
        ((GroundSectorControls.degenerateSector.vectorFunctional
          (GroundSectorControls.basisVector 0)).GroundAverageIdentityAt)
  | .uniformQuasiDegeneracyNotExactFiniteDegeneracy =>
      PaperFidelity.Separates
        ((∀ volume, (GroundSectorControls.quasiDegenerateSector volume).GroundBandAt ∧
          (GroundSectorControls.quasiDegenerateSector volume).GapAboveAt 1) ∧
          Filter.Tendsto (fun volume => (GroundSectorControls.quasiDegenerateSector volume).splitting)
            Filter.atTop (nhds 0))
        (∃ volume, (GroundSectorControls.quasiDegenerateSector volume).splitting = 0)
  | .actualFiniteBandNotExactKernel =>
      PaperFidelity.Separates
        GroundSectorControls.ActualQuasiDegenerateHamiltonianFamily
        (∃ volume, QuasiDegenerateGroundControl.ExactKernelIdentificationAt volume)
  | .uniformlyGappedIsingCorrectionNotRawDecay =>
      PaperFidelity.Separates
        IsingGroundSectorControls.ActualUniformlyGappedIsingFamily
        IsingGroundSectorControls.UnsubtractedExponentialDecay
  | .stretchedDecayNotExponentialUpgrade =>
      PaperFidelity.Separates
        (stretchedExponentialDecay stretchedButNotExponential)
        (exponentialDecayUpgrade stretchedButNotExponential)
  | .finiteDegeneracyNotDistantSelfSimilarity =>
      PaperFidelity.Separates
        (finiteGroundDegeneracy finiteDegeneracyWithoutDistantCopies)
        (selfSimilarityAvailable finiteDegeneracyWithoutDistantCopies)
  | .finiteVolumeDegeneracyNotControlledGrowth =>
      PaperFidelity.Separates
        (finiteVolumeGroundSector finiteVolumeWithExcessiveDegeneracyGrowth)
        (degeneracyGrowthControlled finiteVolumeWithExcessiveDegeneracyGrowth)
  | .exponentialClusteringNotSpectralGap =>
      PaperFidelity.Separates
        (exponentialClustering exponentiallyClusteredGaplessSystem)
        (hasSpectralGap exponentiallyClusteredGaplessSystem)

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
  | namedCorrectedClusteringNotPrintedBound =>
      exact CorrectedBosonicClusteringFormulaReadout.Countermodels.corrected_clustering_domain_and_rates_do_not_supply_printed_bound
  | spectralGapNotControlledInteractionDecay =>
      exact spectral_gap_does_not_supply_interaction_decay
  | propagationBoundNotSpectralFilter =>
      exact propagation_bound_does_not_supply_spectral_filter
  | correctedBosonicClusteringNotRawDecay =>
      exact corrected_bosonic_clustering_does_not_supply_raw_decay
  | actualGroundVectorNotTraceIdentity =>
      have physical := GroundSectorControls.arbitrary_ground_vector_does_not_have_ground_average_identity
      exact ⟨⟨physical.1, physical.2.1⟩, physical.2.2⟩
  | uniformQuasiDegeneracyNotExactFiniteDegeneracy =>
      have physical := GroundSectorControls.uniform_gap_and_vanishing_splitting_do_not_require_exact_finite_degeneracy
      exact ⟨⟨physical.1, physical.2.1⟩, physical.2.2⟩
  | actualFiniteBandNotExactKernel =>
      exact QuasiDegenerateGroundControl.actual_finite_band_dynamics_do_not_require_exact_kernel
  | uniformlyGappedIsingCorrectionNotRawDecay =>
      exact IsingGroundSectorControls.actual_corrected_ising_clustering_does_not_imply_raw_decay
  | stretchedDecayNotExponentialUpgrade =>
      exact stretched_exponential_decay_is_not_the_exponential_upgrade
  | finiteDegeneracyNotDistantSelfSimilarity =>
      exact finite_ground_degeneracy_does_not_supply_self_similarity
  | finiteVolumeDegeneracyNotControlledGrowth =>
      exact finite_volume_degeneracy_without_growth_control_does_not_extend
  | exponentialClusteringNotSpectralGap =>
      exact exponential_clustering_does_not_imply_a_gap

theorem fidelity_certificate
    (context : SemanticContext)
    (powerLawPropagation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .powerLawPropagation)
    (exponentialPropagation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .exponentialPropagation)
    (spectralFiltering : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .spectralFiltering)
    (bosonicCorrectedClustering : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .bosonicCorrectedClustering)
    (fermionicCorrelationDecay : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .fermionicCorrelationDecay)
    (selfSimilarityStrengthening : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .selfSimilarityStrengthening)
    (uOneModelUpgrade : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .uOneModelUpgrade)
    (infiniteDegeneracyExtension : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .infiniteDegeneracyExtension)
    (completeScopedResult : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | powerLawPropagation => exact powerLawPropagation
  | exponentialPropagation => exact exponentialPropagation
  | spectralFiltering => exact spectralFiltering
  | bosonicCorrectedClustering => exact bosonicCorrectedClustering
  | fermionicCorrelationDecay => exact fermionicCorrelationDecay
  | selfSimilarityStrengthening => exact selfSimilarityStrengthening
  | uOneModelUpgrade => exact uOneModelUpgrade
  | infiniteDegeneracyExtension => exact infiniteDegeneracyExtension
  | completeScopedResult => exact completeScopedResult

end Fidelity

end PhysicsLogic.Papers.HastingsKoma2006
