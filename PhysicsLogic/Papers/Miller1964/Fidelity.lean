import PhysicsLogic.Papers.Miller1964.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Miller1964

Reversible deterministic stellar dynamics, the printed parallel-separation and close-encounter formulas, measured numerical divergence, inverse-square collective mechanisms, qualified irreversibility, and open ensemble validity remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Miller1964

open PhysicsLogic.Logic

namespace Fidelity

open ParallelSeparationFormulaReadout.Countermodels
open EncounterAmplificationFormulaReadout.Countermodels
open MillerFramework.Countermodels

def separationSourceFormulaDependencySteps : List StepId :=
  [.retainParallelSeparationSourceFormula, .stateParallelSetup,
   .supplySeparationCalculation]

def divergenceDependencySteps : List StepId :=
  [.deriveTrajectoryDivergence, .stateParallelSetup, .supplySeparationCalculation]

def encounterSourceFormulaDependencySteps : List StepId :=
  [.retainEncounterAmplificationSourceFormula, .deriveTrajectoryDivergence,
   .stateParallelSetup, .supplySeparationCalculation, .supplyEncounterCalculation]

def encounterAmplificationDependencySteps : List StepId :=
  [.deriveEncounterAmplification, .deriveTrajectoryDivergence, .stateParallelSetup,
   .supplySeparationCalculation, .supplyEncounterCalculation]

def collectiveScalingDependencySteps : List StepId :=
  [.deriveCollectiveScaling, .deriveTrajectoryDivergence, .stateParallelSetup,
   .supplySeparationCalculation, .supplyEncounterCalculation,
   .deriveEncounterAmplification, .supplyCollectiveCalculation,
   .deriveShortRangeComparison, .supplyShortRangeCalculation]

def shortRangeComparisonDependencySteps : List StepId :=
  [.deriveShortRangeComparison, .deriveTrajectoryDivergence, .stateParallelSetup,
   .supplySeparationCalculation, .supplyShortRangeCalculation]

def irreversibilityDependencySteps : List StepId :=
  [.deriveQualifiedIrreversibility, .deriveCollectiveScaling,
   .deriveTrajectoryDivergence, .stateParallelSetup, .supplySeparationCalculation,
   .supplyEncounterCalculation, .deriveEncounterAmplification,
   .supplyCollectiveCalculation, .deriveShortRangeComparison,
   .supplyShortRangeCalculation, .supplyIrreversibilityBridge]

def individualLimitationDependencySteps : List StepId :=
  [.deriveIndividualLimitation, .deriveTrajectoryDivergence, .stateParallelSetup,
   .supplySeparationCalculation, .supplyPredictionBridge]

def sharedLimitDependencySteps : List StepId :=
  [.realizeSharedPredictabilityLimit, .stateParallelSetup, .supplyTrajectoryDeterminism,
   .supplySeparationCalculation, .supplyPredictionBridge]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .parallelSetup, expectedSteps := [.stateParallelSetup] },
   { claim := .trajectoryDeterminism, expectedSteps := [.supplyTrajectoryDeterminism] },
   { claim := .separationCalculation, expectedSteps := [.supplySeparationCalculation] },
   { claim := .separationSourceFormula, expectedSteps := separationSourceFormulaDependencySteps },
   { claim := .divergence, expectedSteps := divergenceDependencySteps },
   { claim := .encounterCalculation, expectedSteps := [.supplyEncounterCalculation] },
   { claim := .encounterSourceFormula, expectedSteps := encounterSourceFormulaDependencySteps },
   { claim := .encounterAmplification, expectedSteps := encounterAmplificationDependencySteps },
   { claim := .collectiveCalculation, expectedSteps := [.supplyCollectiveCalculation] },
   { claim := .collectiveScaling, expectedSteps := collectiveScalingDependencySteps },
   { claim := .shortRangeCalculation, expectedSteps := [.supplyShortRangeCalculation] },
   { claim := .shortRangeComparison, expectedSteps := shortRangeComparisonDependencySteps },
   { claim := .irreversibilityBridge, expectedSteps := [.supplyIrreversibilityBridge] },
   { claim := .irreversibility, expectedSteps := irreversibilityDependencySteps },
   { claim := .predictionBridge, expectedSteps := [.supplyPredictionBridge] },
   { claim := .individualLimitation, expectedSteps := individualLimitationDependencySteps },
   { claim := .ensembleOpen, expectedSteps := [.stateEnsembleQuestionOpen] },
   { claim := .sharedLimit, expectedSteps := sharedLimitDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .parallelSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .trajectoryDeterminism,
     expectedStatuses := [.importedResult] },
   { claim := .separationCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .separationSourceFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .divergence,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .encounterCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .encounterSourceFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .encounterAmplification,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .collectiveCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .collectiveScaling,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .shortRangeCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .shortRangeComparison,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .irreversibilityBridge,
     expectedStatuses := [.interpretiveInference] },
   { claim := .irreversibility,
     expectedStatuses := [.interpretiveInference, .paperDerivation, .physicalPrinciple] },
   { claim := .predictionBridge,
     expectedStatuses := [.interpretiveInference] },
   { claim := .individualLimitation,
     expectedStatuses := [.interpretiveInference, .paperDerivation, .physicalPrinciple] },
   { claim := .ensembleOpen,
     expectedStatuses := [.openObligation] },
   { claim := .sharedLimit,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult, .interpretiveInference] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .parallelTrajectoryDivergence, expectedRoutes := [] },
   { route := .collectiveForceLawMechanism, expectedRoutes := [.parallelTrajectoryDivergence] },
   { route := .irreversibilityInterpretation, expectedRoutes := [.collectiveForceLawMechanism] },
   { route := .predictionAndEnsembleScope, expectedRoutes := [.parallelTrajectoryDivergence] }]

inductive BoundaryId where
  | namedParallelSeparationNotEquationTwo
  | namedEncounterAmplificationNotEquationOne
  | positiveExponentialGrowthNotCollectiveRateBand
  | oneCountRateBandNotSixCountSurvey
  | sixCountLabelsNotMeasuredCollectiveRates
  | observedRateBandNotExactFourTauOverN
  | finiteSixCountSurveyNotUnboundedScaling
  | conservedIntegralsNotTrajectoryCoincidence
  | pointFailureNotEnsembleFailure
  | deterministicPointFailureNotOnticIndeterminism
  | deterministicPointFailureNotTestedEnsembleAgreement
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedParallelSeparationNotEquationTwo =>
      PaperFidelity.Separates
        (NamedParallelSeparationCalculationAt wrongNamedParallelSeparationCalculation)
        (wrongNamedParallelSeparationCalculation.SourceFormulaAt)
  | .namedEncounterAmplificationNotEquationOne =>
      PaperFidelity.Separates
        (NamedEncounterAmplificationCalculationAt wrongNamedEncounterAmplificationCalculation)
        (wrongNamedEncounterAmplificationCalculation.SourceFormulaAt)
  | .positiveExponentialGrowthNotCollectiveRateBand =>
      PaperFidelity.Separates
        positiveGrowthOutsideReportedBand.HasPositiveExponentialGrowth
        positiveGrowthOutsideReportedBand.HasReportedCollectiveRateBand
  | .oneCountRateBandNotSixCountSurvey =>
      PaperFidelity.Separates
        singleEightParticleRateSurvey.HasOneReportedRateSample
        singleEightParticleRateSurvey.HasCompleteReportedRateFamily
  | .sixCountLabelsNotMeasuredCollectiveRates =>
      PaperFidelity.Separates
        reportedCountsWithoutCollectiveRateBand.HasReportedCountCoverage
        reportedCountsWithoutCollectiveRateBand.HasCompleteReportedRateFamily
  | .observedRateBandNotExactFourTauOverN =>
      PaperFidelity.Separates
        sourceBandWithoutExactCentralRate.HasReportedCollectiveRateBand
        sourceBandWithoutExactCentralRate.HasExactFourEncounterIntervalLaw
  | .finiteSixCountSurveyNotUnboundedScaling =>
      PaperFidelity.Separates
        finiteCollectiveSurveyWithLargeCountBreakdown.HasCompleteReportedRateFamily
        finiteCollectiveSurveyWithLargeCountBreakdown.HasUniversalPositiveCountRateBand
  | .conservedIntegralsNotTrajectoryCoincidence =>
      PaperFidelity.Separates
        (conservedIntegralsWithDivergence.firstIntegralsControlledAt () ())
        (¬conservedIntegralsWithDivergence.EstablishedParallelTrajectoryDivergence)
  | .pointFailureNotEnsembleFailure =>
      PaperFidelity.Separates
        (pointwiseFailureWithReliableEnsemble.IndividualPredictionLimitation)
        (¬pointwiseFailureWithReliableEnsemble.ensembleAverageValidityEstablishedAt () ())
  | .deterministicPointFailureNotOnticIndeterminism =>
      PaperFidelity.Separates
        (millerDeterministicPointFailureWithoutEnsembleEvidence.HasFiniteResolutionDivergenceAt ∧ millerDeterministicPointFailureWithoutEnsembleEvidence.HasUniqueReferenceEvolutionAt)
        (millerDeterministicPointFailureWithoutEnsembleEvidence.HasOnticIndeterminismAt)
  | .deterministicPointFailureNotTestedEnsembleAgreement =>
      PaperFidelity.Separates
        (millerDeterministicPointFailureWithoutEnsembleEvidence.HasFiniteResolutionDivergenceAt ∧ millerDeterministicPointFailureWithoutEnsembleEvidence.HasUniqueReferenceEvolutionAt)
        (millerDeterministicPointFailureWithoutEnsembleEvidence.HasTestedEnsembleAgreementAt)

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
  | namedParallelSeparationNotEquationTwo =>
      exact named_parallel_separation_calculation_does_not_supply_equation_two
  | namedEncounterAmplificationNotEquationOne =>
      exact named_encounter_amplification_calculation_does_not_supply_equation_one
  | positiveExponentialGrowthNotCollectiveRateBand =>
      exact positive_exponential_growth_does_not_supply_collective_rate_band
  | oneCountRateBandNotSixCountSurvey =>
      exact one_correct_particle_count_does_not_supply_the_six_count_survey
  | sixCountLabelsNotMeasuredCollectiveRates =>
      exact all_six_count_labels_do_not_supply_the_reported_rate_band
  | observedRateBandNotExactFourTauOverN =>
      exact reported_rate_band_does_not_imply_exact_four_tau_over_n
  | finiteSixCountSurveyNotUnboundedScaling =>
      exact reported_six_count_band_does_not_extrapolate_to_arbitrary_counts
  | conservedIntegralsNotTrajectoryCoincidence =>
      exact by have w := conserved_first_integrals_do_not_prevent_trajectory_divergence; exact ⟨w.1, fun excluded => excluded w.2⟩
  | pointFailureNotEnsembleFailure =>
      exact by have w := individual_prediction_failure_does_not_entail_ensemble_failure; exact ⟨w.1, fun excluded => excluded w.2⟩
  | deterministicPointFailureNotOnticIndeterminism =>
      exact by have w := miller_realizes_shared_deterministic_point_and_open_ensemble_boundary; exact ⟨⟨w.1, w.2.1⟩, w.2.2.1⟩
  | deterministicPointFailureNotTestedEnsembleAgreement =>
      exact by have w := miller_realizes_shared_deterministic_point_and_open_ensemble_boundary; exact ⟨⟨w.1, w.2.1⟩, w.2.2.2⟩

theorem fidelity_certificate
    {T : MillerTypes}
    (context : SemanticContext T)
    (parallelTrajectoryDivergence : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .parallelTrajectoryDivergence)
    (collectiveForceLawMechanism : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .collectiveForceLawMechanism)
    (irreversibilityInterpretation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .irreversibilityInterpretation)
    (predictionAndEnsembleScope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .predictionAndEnsembleScope)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | parallelTrajectoryDivergence => exact parallelTrajectoryDivergence
  | collectiveForceLawMechanism => exact collectiveForceLawMechanism
  | irreversibilityInterpretation => exact irreversibilityInterpretation
  | predictionAndEnsembleScope => exact predictionAndEnsembleScope

end Fidelity

end PhysicsLogic.Papers.Miller1964
