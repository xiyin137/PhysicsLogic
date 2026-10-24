import PhysicsLogic.Papers.PressSchechter1974.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for PressSchechter1974

All original source claims preserve cold-gas scope, spherical collapse, Gaussian-tail threshold statistics, the separately required factor-of-two mass-accounting bridge, printed mass-spectrum and moment formulas, finite numerical self-similarity, observational nonuniqueness, and proof-correction boundaries.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.PressSchechter1974

open PhysicsLogic.Logic

namespace Fidelity

open PressSchechterFramework.Countermodels

def gasModelDependencySteps : List StepId :=
  [.deriveGasModel, .stateGasScope, .supplyParticleIdentification]

def boundObjectDependencySteps : List StepId :=
  [.deriveBoundObject, .stateCollapseSetup, .supplyCollapseCalculation,
   .supplyParticleIdentification, .supplyVirializationBridge]

def sharedCriterionDependencySteps : List StepId :=
  [.realizeSharedCriterion, .stateCollapseSetup, .supplyCollapseCalculation]

def analyticSpectrumDependencySteps : List StepId :=
  [.deriveAnalyticSpectrum, .stateCountingSetup, .supplyGaussianCalculation,
   .supplyAccretionCorrection, .supplySpectrumCalculation]

def analyticFormulaDependencySteps : List StepId :=
  [.retainAnalyticSpectrumFormulaPackage, .deriveAnalyticSpectrum, .stateCountingSetup,
   .supplyGaussianCalculation, .supplyAccretionCorrection, .supplySpectrumCalculation]

def sharedAbundanceDependencySteps : List StepId :=
  [.realizeSharedAbundance, .stateCountingSetup, .supplyGaussianCalculation,
   .supplyAccretionCorrection, .supplySpectrumCalculation]

def selfSimilarDependencySteps : List StepId :=
  [.deriveSelfSimilarity, .deriveAnalyticSpectrum, .stateCountingSetup,
   .supplyGaussianCalculation, .supplyAccretionCorrection, .supplySpectrumCalculation,
   .supplyMomentCalculation, .supplySimilarityBridge, .supplyScaling]

def numericalConclusionDependencySteps : List StepId :=
  [.deriveNumericalConclusion, .stateSimulationSetup, .supplySimulationCalculation,
   .stateSimulationScope]

def proofCorrectionDependencySteps : List StepId :=
  [.deriveProofCorrection, .deriveSelfSimilarity, .deriveAnalyticSpectrum,
   .stateCountingSetup, .supplyGaussianCalculation, .supplyAccretionCorrection,
   .supplySpectrumCalculation, .supplyMomentCalculation, .supplySimilarityBridge,
   .supplyScaling, .deriveNumericalConclusion, .stateSimulationSetup,
   .supplySimulationCalculation, .stateSimulationScope, .supplyProofCorrection]

def observationConclusionDependencySteps : List StepId :=
  [.deriveObservationConclusion, .deriveProofCorrection, .deriveSelfSimilarity,
   .deriveAnalyticSpectrum, .stateCountingSetup, .supplyGaussianCalculation,
   .supplyAccretionCorrection, .supplySpectrumCalculation, .supplyMomentCalculation,
   .supplySimilarityBridge, .supplyScaling, .deriveNumericalConclusion, .stateSimulationSetup,
   .supplySimulationCalculation, .stateSimulationScope, .supplyProofCorrection,
   .stateObservationSetup, .supplyObservationCalculation, .supplySeedCalculation,
   .supplyClusterAlternative, .stateClusterComparison, .supplyDecelerationCalculation]

def finalConclusionDependencySteps : List StepId :=
  [.assembleFinalConclusion, .deriveGasModel, .stateGasScope, .supplyParticleIdentification,
   .deriveBoundObject, .stateCollapseSetup, .supplyCollapseCalculation,
   .supplyVirializationBridge, .deriveAnalyticSpectrum, .stateCountingSetup,
   .supplyGaussianCalculation, .supplyAccretionCorrection, .supplySpectrumCalculation,
   .deriveSelfSimilarity, .supplyMomentCalculation, .supplySimilarityBridge, .supplyScaling,
   .deriveNumericalConclusion, .stateSimulationSetup, .supplySimulationCalculation,
   .stateSimulationScope, .deriveProofCorrection, .supplyProofCorrection,
   .deriveObservationConclusion, .stateObservationSetup, .supplyObservationCalculation,
   .supplySeedCalculation, .supplyClusterAlternative, .stateClusterComparison,
   .supplyDecelerationCalculation, .stateScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .gasScope, expectedSteps := [.stateGasScope] },
   { claim := .particleRule, expectedSteps := [.supplyParticleIdentification] },
   { claim := .gasModel, expectedSteps := gasModelDependencySteps },
   { claim := .collapseSetup, expectedSteps := [.stateCollapseSetup] },
   { claim := .collapseCalculation, expectedSteps := [.supplyCollapseCalculation] },
   { claim := .virializationBridge, expectedSteps := [.supplyVirializationBridge] },
   { claim := .boundObject, expectedSteps := boundObjectDependencySteps },
   { claim := .sharedCriterion, expectedSteps := sharedCriterionDependencySteps },
   { claim := .countingSetup, expectedSteps := [.stateCountingSetup] },
   { claim := .gaussianCalculation, expectedSteps := [.supplyGaussianCalculation] },
   { claim := .accretionCorrection, expectedSteps := [.supplyAccretionCorrection] },
   { claim := .spectrumCalculation, expectedSteps := [.supplySpectrumCalculation] },
   { claim := .analyticSpectrum, expectedSteps := analyticSpectrumDependencySteps },
   { claim := .analyticFormula, expectedSteps := analyticFormulaDependencySteps },
   { claim := .sharedAbundance, expectedSteps := sharedAbundanceDependencySteps },
   { claim := .momentCalculation, expectedSteps := [.supplyMomentCalculation] },
   { claim := .similarityBridge, expectedSteps := [.supplySimilarityBridge] },
   { claim := .scaling, expectedSteps := [.supplyScaling] },
   { claim := .selfSimilar, expectedSteps := selfSimilarDependencySteps },
   { claim := .simulationSetup, expectedSteps := [.stateSimulationSetup] },
   { claim := .simulationCalculation, expectedSteps := [.supplySimulationCalculation] },
   { claim := .simulationScope, expectedSteps := [.stateSimulationScope] },
   { claim := .numericalConclusion, expectedSteps := numericalConclusionDependencySteps },
   { claim := .proofCorrectionCalculation, expectedSteps := [.supplyProofCorrection] },
   { claim := .proofCorrection, expectedSteps := proofCorrectionDependencySteps },
   { claim := .observationSetup, expectedSteps := [.stateObservationSetup] },
   { claim := .observationCalculation, expectedSteps := [.supplyObservationCalculation] },
   { claim := .seedCalculation, expectedSteps := [.supplySeedCalculation] },
   { claim := .clusterAlternative, expectedSteps := [.supplyClusterAlternative] },
   { claim := .clusterComparison, expectedSteps := [.stateClusterComparison] },
   { claim := .decelerationCalculation, expectedSteps := [.supplyDecelerationCalculation] },
   { claim := .observationConclusion, expectedSteps := observationConclusionDependencySteps },
   { claim := .scope, expectedSteps := [.stateScope] },
   { claim := .finalConclusion, expectedSteps := finalConclusionDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .gasScope,
     expectedStatuses := [.controlledApproximation] },
   { claim := .particleRule,
     expectedStatuses := [.interpretiveInference] },
   { claim := .gasModel,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .interpretiveInference] },
   { claim := .collapseSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .collapseCalculation,
     expectedStatuses := [.importedResult] },
   { claim := .virializationBridge,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .boundObject,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .importedResult, .interpretiveInference, .physicalPrinciple] },
   { claim := .sharedCriterion,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .importedResult] },
   { claim := .countingSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .gaussianCalculation,
     expectedStatuses := [.importedResult] },
   { claim := .accretionCorrection,
     expectedStatuses := [.controlledApproximation] },
   { claim := .spectrumCalculation,
     expectedStatuses := [.importedResult] },
   { claim := .analyticSpectrum,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .importedResult] },
   { claim := .analyticFormula,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .importedResult] },
   { claim := .sharedAbundance,
     expectedStatuses := [.logicalRule, .controlledApproximation, .importedResult] },
   { claim := .momentCalculation,
     expectedStatuses := [.importedResult] },
   { claim := .similarityBridge,
     expectedStatuses := [.interpretiveInference] },
   { claim := .scaling,
     expectedStatuses := [.importedResult] },
   { claim := .selfSimilar,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .importedResult, .interpretiveInference] },
   { claim := .simulationSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .simulationCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .simulationScope,
     expectedStatuses := [.openObligation] },
   { claim := .numericalConclusion,
     expectedStatuses := [.authorExpectation, .controlledApproximation, .paperDerivation, .openObligation] },
   { claim := .proofCorrectionCalculation,
     expectedStatuses := [.importedResult] },
   { claim := .proofCorrection,
     expectedStatuses := [.importedResult, .paperDerivation, .controlledApproximation, .interpretiveInference, .authorExpectation, .openObligation] },
   { claim := .observationSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .observationCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .seedCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .clusterAlternative,
     expectedStatuses := [.interpretiveInference] },
   { claim := .clusterComparison,
     expectedStatuses := [.controlledApproximation] },
   { claim := .decelerationCalculation,
     expectedStatuses := [.importedResult] },
   { claim := .observationConclusion,
     expectedStatuses := [.paperDerivation, .importedResult, .controlledApproximation, .interpretiveInference, .authorExpectation, .openObligation] },
   { claim := .scope,
     expectedStatuses := [.openObligation] },
   { claim := .finalConclusion,
     expectedStatuses := [.openObligation, .paperDerivation, .controlledApproximation, .interpretiveInference, .importedResult, .physicalPrinciple, .authorExpectation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .coldGasModel, expectedRoutes := [] },
   { route := .sphericalCollapse, expectedRoutes := [.coldGasModel] },
   { route := .analyticMassSpectrum, expectedRoutes := [] },
   { route := .selfSimilarScaling, expectedRoutes := [.analyticMassSpectrum] },
   { route := .numericalExperiments, expectedRoutes := [] },
   { route := .noteAddedInProofCorrection, expectedRoutes := [.selfSimilarScaling, .numericalExperiments] },
   { route := .observationalAssessment, expectedRoutes := [.noteAddedInProofCorrection] },
   { route := .qualifiedConclusion, expectedRoutes := [.coldGasModel, .sphericalCollapse, .analyticMassSpectrum, .selfSimilarScaling, .numericalExperiments, .noteAddedInProofCorrection, .observationalAssessment] }]

inductive BoundaryId where
  | vacuousCollapseCalculationNotCondensation
  | vacuousAbundanceContractsNotMassSpectrum
  | vacuousProofCorrectionNotCorrectedResult
  | gaussianTailNotFactorTwoNormalization
  | namedGaussianTailNotPrintedFormulas
  | namedAccretionDoublingNotFactorTwoValue
  | namedMassSpectrumNotPrintedFormulas
  | namedMomentReproductionNotPrintedFormulas
  | analyticSelfSimilarityNotNonlinearBootstrap
  | observationalFitNotUniqueFormationMechanism
  | collapseCriterionNotAbundanceDistribution
  | sharedCollapseCriterionNotThresholdedAbundance
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .vacuousCollapseCalculationNotCondensation =>
      PaperFidelity.Separates
        (SphericalCollapseCalculationAt invalidSphericalCollapseRoute)
        (HasEstablishedSphericalCollapseAt invalidSphericalCollapseRoute)
  | .vacuousAbundanceContractsNotMassSpectrum =>
      PaperFidelity.Separates
        (RawAbundanceCalculationAt invalidAbundanceRoute ∧ MassAccountingCalculationAt invalidAbundanceRoute ∧ SpectrumCalculationAt invalidAbundanceRoute)
        (HasEstablishedAbundanceAt invalidAbundanceRoute)
  | .vacuousProofCorrectionNotCorrectedResult =>
      PaperFidelity.Separates
        (ProofCorrectionCalculationAt absentProofCorrectionPredecessors)
        (HasEstablishedProofCorrectionAt absentProofCorrectionPredecessors)
  | .gaussianTailNotFactorTwoNormalization =>
      PaperFidelity.Separates
        (HasGaussianTailCountedAt rawGaussianTailWithoutDoubling)
        (HasFactorTwoMassNormalizationAt rawGaussianTailWithoutDoubling)
  | .namedGaussianTailNotPrintedFormulas =>
      PaperFidelity.Separates
        (HasNamedGaussianTailCalculation wrongGaussianTailFormulaModel)
        (RealizesGaussianTailEquationsSevenThroughElevenAt wrongGaussianTailFormulaModel)
  | .namedAccretionDoublingNotFactorTwoValue =>
      PaperFidelity.Separates
        (HasNamedAccretionDoubling rawGaussianTailWithoutDoubling)
        (HasFactorTwoMassNormalizationAt rawGaussianTailWithoutDoubling)
  | .namedMassSpectrumNotPrintedFormulas =>
      PaperFidelity.Separates
        (HasNamedAnalyticMassSpectrum wrongAnalyticSpectrumFormulaModel)
        (RealizesEquationsTwelveAndThirteenAt wrongAnalyticSpectrumFormulaModel)
  | .namedMomentReproductionNotPrintedFormulas =>
      PaperFidelity.Separates
        (HasNamedMomentReproduction wrongMomentReproductionFormulaModel)
        (RealizesEquationsFourteenAAndBAt wrongMomentReproductionFormulaModel)
  | .analyticSelfSimilarityNotNonlinearBootstrap =>
      PaperFidelity.Separates
        (HasAnalyticSelfSimilarityAt analyticScalingWithoutBootstrapEvidence)
        (HasNonlinearBootstrapEvidenceAt analyticScalingWithoutBootstrapEvidence)
  | .observationalFitNotUniqueFormationMechanism =>
      PaperFidelity.Separates
        (FitsSelectedObservationsAt observationalFitWithDistinctMechanisms)
        (IdentifiesUniqueFormationMechanismAt observationalFitWithDistinctMechanisms)
  | .collapseCriterionNotAbundanceDistribution =>
      PaperFidelity.Separates
        (HasPositiveOverdensityCriterionAt collapseCriterionWithoutAbundanceDistribution)
        (HasAbundanceDistributionAt collapseCriterionWithoutAbundanceDistribution)
  | .sharedCollapseCriterionNotThresholdedAbundance =>
      PaperFidelity.Separates
        pressSchechterCriterionWithoutDistributionBoundary.HasSatisfiedCollapseCriterionAt
        pressSchechterCriterionWithoutDistributionBoundary.HasThresholdedAbundanceAt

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
  | vacuousCollapseCalculationNotCondensation =>
      exact vacuous_collapse_calculation_does_not_establish_condensation
  | vacuousAbundanceContractsNotMassSpectrum =>
      have witness := vacuous_abundance_calculations_do_not_establish_mass_spectrum
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1⟩,
        witness.2.2.2⟩
  | vacuousProofCorrectionNotCorrectedResult =>
      exact vacuous_proof_correction_does_not_establish_corrected_result
  | gaussianTailNotFactorTwoNormalization =>
      exact gaussian_tail_counting_does_not_supply_the_factor_two_normalization
  | namedGaussianTailNotPrintedFormulas =>
      exact named_gaussian_tail_calculation_does_not_supply_equations_seven_through_eleven
  | namedAccretionDoublingNotFactorTwoValue =>
      exact named_accretion_doubling_does_not_supply_factor_two_value_equality
  | namedMassSpectrumNotPrintedFormulas =>
      exact named_analytic_mass_spectrum_does_not_supply_equations_twelve_and_thirteen
  | namedMomentReproductionNotPrintedFormulas =>
      exact named_moment_reproduction_does_not_supply_equations_fourteen_a_and_b
  | analyticSelfSimilarityNotNonlinearBootstrap =>
      exact analytic_self_similarity_does_not_establish_nonlinear_bootstrap
  | observationalFitNotUniqueFormationMechanism =>
      exact an_observational_fit_does_not_identify_a_unique_formation_mechanism
  | collapseCriterionNotAbundanceDistribution =>
      exact a_collapse_criterion_does_not_supply_an_abundance_distribution
  | sharedCollapseCriterionNotThresholdedAbundance =>
      have witness := press_schechter_realizes_shared_collapse_distribution_boundary
      exact ⟨witness.1, witness.2.2⟩

theorem fidelity_certificate
    {T : PressSchechterTypes}
    (context : SemanticContext T)
    (coldGasModel : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .coldGasModel)
    (sphericalCollapse : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .sphericalCollapse)
    (analyticMassSpectrum : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .analyticMassSpectrum)
    (selfSimilarScaling : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .selfSimilarScaling)
    (numericalExperiments : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .numericalExperiments)
    (noteAddedInProofCorrection : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .noteAddedInProofCorrection)
    (observationalAssessment : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .observationalAssessment)
    (qualifiedConclusion : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedConclusion)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | coldGasModel => exact coldGasModel
  | sphericalCollapse => exact sphericalCollapse
  | analyticMassSpectrum => exact analyticMassSpectrum
  | selfSimilarScaling => exact selfSimilarScaling
  | numericalExperiments => exact numericalExperiments
  | noteAddedInProofCorrection => exact noteAddedInProofCorrection
  | observationalAssessment => exact observationalAssessment
  | qualifiedConclusion => exact qualifiedConclusion

end Fidelity

end PhysicsLogic.Papers.PressSchechter1974

