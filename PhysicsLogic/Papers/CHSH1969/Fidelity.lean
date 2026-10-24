import PhysicsLogic.Papers.CHSH1969.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for CHSH 1969

The full ledgers retain imperfect reference correlations, generalized Bell
inequalities, the nontrivial detector/counting-rate bridge, earlier experiment
limitations, the original coincidence and single-rate formulas, polarizer
efficiency requirements, and the conditional status of a decisive test.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.CHSH1969

open PhysicsLogic.Logic

namespace Fidelity

open ExperimentalFramework.Countermodels

universe uSetting uHiddenState uModel uExperiment uPartition

def equation1aDependencySteps : List StepId :=
  [.deriveEquation1a, .stateGeneralizedSetup, .stateImperfectReference,
    .stateGeneralizedCalculation]

def equation1bDependencySteps : List StepId :=
  [.deriveEquation1b, .deriveEquation1a, .stateGeneralizedSetup,
    .stateImperfectReference, .stateGeneralizedCalculation,
    .stateDifferenceCorrelation]

def rateIdentityDependencySteps : List StepId :=
  [.deriveRateIdentity, .stateDetectorBridge, .statePositiveReferenceRate,
    .stateCountingCalculation]

def equation2aDependencySteps : List StepId :=
  [.deriveEquation2a, .deriveEquation1a, .stateGeneralizedSetup,
    .stateImperfectReference, .stateGeneralizedCalculation,
    .stateDetectorBridge, .statePositiveReferenceRate,
    .stateCountingCalculation, .stateSelectedSingleRates]

def equation2bDependencySteps : List StepId :=
  [.deriveEquation2b, .deriveEquation2a, .deriveEquation1a,
    .stateGeneralizedSetup, .stateImperfectReference,
    .stateGeneralizedCalculation, .stateDetectorBridge,
    .statePositiveReferenceRate, .stateCountingCalculation,
    .stateSelectedSingleRates, .stateDifferenceRates]

def bridgeNotEstablishedDependencySteps : List StepId :=
  [.deriveBridgeNotEstablished, .stateDetectorBridge,
    .stateCalibrationDistribution, .stateCaveatCalculation]

def pathologicalDetectorDependencySteps : List StepId :=
  [.derivePathologicalDetector, .stateDetectorBridge,
    .stateCalibrationDistribution, .stateCaveatCalculation]

def wsNoPartitionViolationDependencySteps : List StepId :=
  [.deriveWsNoPartitionViolation, .stateWsSetup, .stateWsCalculation]

def wsInsufficientDependencySteps : List StepId :=
  [.deriveWsInsufficient, .stateWsSetup, .stateWsCalculation]

def kcApplicableDependencySteps : List StepId :=
  [.deriveKcApplicable, .deriveEquation2b, .deriveEquation2a,
    .deriveEquation1a, .stateGeneralizedSetup, .stateImperfectReference,
    .stateGeneralizedCalculation, .stateDetectorBridge,
    .statePositiveReferenceRate, .stateCountingCalculation,
    .stateSelectedSingleRates, .stateDifferenceRates, .stateKcSetup, .stateKcCalculation]

def kcInsufficientDependencySteps : List StepId :=
  [.deriveKcInsufficient, .deriveEquation2b, .deriveEquation2a,
    .deriveEquation1a, .stateGeneralizedSetup, .stateImperfectReference,
    .stateGeneralizedCalculation, .stateDetectorBridge,
    .statePositiveReferenceRate, .stateCountingCalculation,
    .stateSelectedSingleRates, .stateDifferenceRates, .stateKcSetup, .stateKcCalculation]

def equationThreeFormulaDependencySteps : List StepId :=
  [.deriveEquationThreeQuantumRateFormula, .stateCascade, .stateQuantumFormula,
    .stateOptimalAngles, .stateQuantumCalculation]

def twoOrientationsDependencySteps : List StepId :=
  [.deriveTwoOrientations, .stateCascade, .stateQuantumFormula,
    .stateOptimalAngles, .stateQuantumCalculation]

def quantumViolationDependencySteps : List StepId :=
  [.deriveQuantumViolation, .stateCascade, .stateQuantumFormula,
    .stateOptimalAngles, .stateQuantumCalculation]

def criterionSatisfiedDependencySteps : List StepId :=
  [.deriveCriterionSatisfied, .stateQuantumFormula,
    .deriveEquationThreeQuantumRateFormula, .stateCascade, .stateOptimalAngles,
    .stateQuantumCalculation, .stateMinimumTransmission,
    .stateEqualEfficiencies, .stateDesignCriterion, .stateApparatusCalculation]

def calciteFeasibleDependencySteps : List StepId :=
  [.deriveCalciteFeasible, .stateQuantumFormula,
    .deriveEquationThreeQuantumRateFormula, .stateCascade, .stateOptimalAngles,
    .stateQuantumCalculation, .stateMinimumTransmission,
    .stateEqualEfficiencies, .stateDesignCriterion, .stateApparatusCalculation]

def coatingImprovementDependencySteps : List StepId :=
  [.deriveCoatingImprovement, .stateQuantumFormula,
    .deriveEquationThreeQuantumRateFormula, .stateCascade, .stateOptimalAngles,
    .stateQuantumCalculation, .stateMinimumTransmission,
    .stateEqualEfficiencies, .stateDesignCriterion, .stateApparatusCalculation]

def discriminationDependencySteps : List StepId :=
  [.deriveDiscrimination, .stateDetectorBridge, .deriveEquation2b,
    .deriveEquation2a, .deriveEquation1a, .stateGeneralizedSetup,
    .stateImperfectReference, .stateGeneralizedCalculation,
    .statePositiveReferenceRate, .stateCountingCalculation,
    .stateSelectedSingleRates, .stateDifferenceRates, .deriveQuantumViolation, .stateCascade,
    .stateQuantumFormula, .stateOptimalAngles, .stateQuantumCalculation,
    .deriveCriterionSatisfied, .deriveEquationThreeQuantumRateFormula,
    .stateMinimumTransmission, .stateEqualEfficiencies, .stateDesignCriterion,
    .stateApparatusCalculation, .stateDecisiveCalculation]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .setup, expectedSteps := [.stateGeneralizedSetup] },
   { claim := .imperfectReference, expectedSteps := [.stateImperfectReference] },
   { claim := .generalizedCalculation, expectedSteps := [.stateGeneralizedCalculation] },
   { claim := .equation1a, expectedSteps := equation1aDependencySteps },
   { claim := .differenceCorrelation, expectedSteps := [.stateDifferenceCorrelation] },
   { claim := .equation1b, expectedSteps := equation1bDependencySteps },
   { claim := .detectorBridge, expectedSteps := [.stateDetectorBridge] },
   { claim := .positiveReferenceRate, expectedSteps := [.statePositiveReferenceRate] },
   { claim := .countingCalculation, expectedSteps := [.stateCountingCalculation] },
   { claim := .rateIdentity, expectedSteps := rateIdentityDependencySteps },
   { claim := .selectedSingleRates, expectedSteps := [.stateSelectedSingleRates] },
   { claim := .equation2a, expectedSteps := equation2aDependencySteps },
   { claim := .differenceRates, expectedSteps := [.stateDifferenceRates] },
   { claim := .equation2b, expectedSteps := equation2bDependencySteps },
   { claim := .calibrationDistribution, expectedSteps := [.stateCalibrationDistribution] },
   { claim := .caveatCalculation, expectedSteps := [.stateCaveatCalculation] },
   { claim := .bridgeNotEstablished, expectedSteps := bridgeNotEstablishedDependencySteps },
   { claim := .pathologicalDetector, expectedSteps := pathologicalDetectorDependencySteps },
   { claim := .wsSetup, expectedSteps := [.stateWsSetup] },
   { claim := .wsCalculation, expectedSteps := [.stateWsCalculation] },
   { claim := .wsNoPartitionViolation, expectedSteps := wsNoPartitionViolationDependencySteps },
   { claim := .wsInsufficient, expectedSteps := wsInsufficientDependencySteps },
   { claim := .kcSetup, expectedSteps := [.stateKcSetup] },
   { claim := .kcCalculation, expectedSteps := [.stateKcCalculation] },
   { claim := .kcApplicable, expectedSteps := kcApplicableDependencySteps },
   { claim := .kcInsufficient, expectedSteps := kcInsufficientDependencySteps },
   { claim := .cascade, expectedSteps := [.stateCascade] },
   { claim := .quantumFormula, expectedSteps := [.stateQuantumFormula] },
   { claim := .equationThreeFormula, expectedSteps := equationThreeFormulaDependencySteps },
   { claim := .optimalAngles, expectedSteps := [.stateOptimalAngles] },
   { claim := .quantumCalculation, expectedSteps := [.stateQuantumCalculation] },
   { claim := .twoOrientations, expectedSteps := twoOrientationsDependencySteps },
   { claim := .quantumViolation, expectedSteps := quantumViolationDependencySteps },
   { claim := .minimumTransmission, expectedSteps := [.stateMinimumTransmission] },
   { claim := .equalEfficiencies, expectedSteps := [.stateEqualEfficiencies] },
   { claim := .designCriterion, expectedSteps := [.stateDesignCriterion] },
   { claim := .apparatusCalculation, expectedSteps := [.stateApparatusCalculation] },
   { claim := .criterionSatisfied, expectedSteps := criterionSatisfiedDependencySteps },
   { claim := .calciteFeasible, expectedSteps := calciteFeasibleDependencySteps },
   { claim := .coatingImprovement, expectedSteps := coatingImprovementDependencySteps },
   { claim := .decisiveCalculation, expectedSteps := [.stateDecisiveCalculation] },
   { claim := .discrimination, expectedSteps := discriminationDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .setup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .imperfectReference,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .generalizedCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .equation1a,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .differenceCorrelation,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .equation1b,
     expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple] },
   { claim := .detectorBridge,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .positiveReferenceRate,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .countingCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .rateIdentity,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .selectedSingleRates,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .equation2a,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .differenceRates,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .equation2b,
     expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple] },
   { claim := .calibrationDistribution,
     expectedStatuses := [.authorExpectation] },
   { claim := .caveatCalculation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .bridgeNotEstablished,
     expectedStatuses := [.interpretiveInference, .physicalPrinciple,
                           .authorExpectation] },
   { claim := .pathologicalDetector,
     expectedStatuses := [.interpretiveInference, .physicalPrinciple,
                           .authorExpectation] },
   { claim := .wsSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .wsCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .wsNoPartitionViolation,
     expectedStatuses := [.deferredCalculation, .physicalPrinciple] },
   { claim := .wsInsufficient,
     expectedStatuses := [.interpretiveInference, .physicalPrinciple,
                           .deferredCalculation] },
   { claim := .kcSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .kcCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .kcApplicable,
     expectedStatuses := [.paperDerivation, .logicalRule, .physicalPrinciple] },
   { claim := .kcInsufficient,
     expectedStatuses := [.interpretiveInference, .logicalRule,
                           .paperDerivation, .physicalPrinciple] },
   { claim := .cascade,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .quantumFormula,
     expectedStatuses := [.importedResult] },
   { claim := .equationThreeFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
                           .importedResult, .deferredCalculation] },
   { claim := .optimalAngles,
     expectedStatuses := [.paperDerivation] },
   { claim := .quantumCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .twoOrientations,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
                           .importedResult, .deferredCalculation] },
   { claim := .quantumViolation,
     expectedStatuses := [.deferredCalculation, .physicalPrinciple,
                           .importedResult, .paperDerivation] },
   { claim := .minimumTransmission,
     expectedStatuses := [.controlledApproximation] },
   { claim := .equalEfficiencies,
     expectedStatuses := [.controlledApproximation] },
   { claim := .designCriterion,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .apparatusCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .criterionSatisfied,
     expectedStatuses := [.paperDerivation, .importedResult,
                           .physicalPrinciple, .deferredCalculation,
                           .controlledApproximation] },
   { claim := .calciteFeasible,
     expectedStatuses := [.paperDerivation, .importedResult,
                           .physicalPrinciple, .deferredCalculation,
                           .controlledApproximation] },
   { claim := .coatingImprovement,
     expectedStatuses := [.paperDerivation, .importedResult,
                           .physicalPrinciple, .deferredCalculation,
                           .controlledApproximation] },
   { claim := .decisiveCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .discrimination,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .logicalRule,
                           .deferredCalculation, .importedResult,
                           .controlledApproximation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .generalizedBell,
     expectedRoutes := [] },
   { route := .countingRateTranslation,
     expectedRoutes := [.generalizedBell] },
   { route := .detectorCaveat,
     expectedRoutes := [.countingRateTranslation] },
   { route := .wuShaknovAssessment,
     expectedRoutes := [] },
   { route := .kocherComminsAssessment,
     expectedRoutes := [.countingRateTranslation] },
   { route := .quantumRatePrediction,
     expectedRoutes := [] },
   { route := .apparatusDesign,
     expectedRoutes := [.quantumRatePrediction] },
   { route := .decisiveExperiment,
     expectedRoutes := [.countingRateTranslation, .quantumRatePrediction,
                         .apparatusDesign] }]

inductive BoundaryId where
  | normalizedDistributionNotSettingIndependent
  | imperfectCorrelationNotPerfectCorrelation
  | namedRateCalculationNotEquationThreeFormula
  | emergenceInequalityNotCountingRateInequality
  | compatiblePriorDataNotLocalHiddenVariableTest
  | measuredOrientationsNotDecisiveExperiment
  | detectedViolationNotLocalResponseFailure
  | detectorFailureNotLocalResponseFailure
  | orientationConstantsNotRemovedSettingRates
  | probabilityIdentityNotConstantSingles
  | varyingMarginalBoundNotUncalibratedEquation2a
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .normalizedDistributionNotSettingIndependent =>
      PaperFidelity.Separates
        DistributionNormalizedAtEachSetting DistributionIndependentOfSetting
  | .imperfectCorrelationNotPerfectCorrelation =>
      PaperFidelity.Separates
        HasImperfectReferenceCorrelation HasPerfectReferenceCorrelation
  | .namedRateCalculationNotEquationThreeFormula =>
      PaperFidelity.Separates
        (HasNamedQuantumRateCalculation wrongEquationThreeFormulaModel)
        (RetainsEquationThreeFormula wrongEquationThreeFormulaModel)
  | .emergenceInequalityNotCountingRateInequality =>
      PaperFidelity.Separates
        EmergenceInequalityHolds CountingRateInequalityHolds
  | .compatiblePriorDataNotLocalHiddenVariableTest =>
      PaperFidelity.Separates
        (PriorDataAgreeWithQuantumPredictions
          compatiblePriorDataWithoutCountingTest)
        (PriorDataTestCountingInequality
          compatiblePriorDataWithoutCountingTest)
  | .measuredOrientationsNotDecisiveExperiment =>
      PaperFidelity.Separates
        (TwoRelativeOrientationsMeasured twoOrientationsWithoutApparatusControl)
        (DecisiveExperimentEstablished twoOrientationsWithoutApparatusControl)
  | .detectedViolationNotLocalResponseFailure =>
      PaperFidelity.Separates
        (ObservedCountingRateViolation detectorDependenceWithLocalResponses ∧
          DetectorBridgeFailed detectorDependenceWithLocalResponses)
        (LocalResponseFactorizationFailed detectorDependenceWithLocalResponses)
  | .detectorFailureNotLocalResponseFailure =>
      PaperFidelity.Separates
        (DetectorBridgeFailed detectorDependenceWithLocalResponses)
        (LocalResponseFactorizationFailed detectorDependenceWithLocalResponses)
  | .orientationConstantsNotRemovedSettingRates =>
      let data := CountingRateCountermodels.correlatedPair
      PaperFidelity.Separates
        (data.CorrelationRateIdentity ∧
          data.SelectedSingleRates (some false) (some false) (some true) (some true))
        (∀ a b, data.correlation a b =
          4 * data.coincidence a b / data.reference -
            2 * data.leftConstant / data.reference -
            2 * data.rightConstant / data.reference + 1)
  | .probabilityIdentityNotConstantSingles =>
      let data := CountingRateCountermodels.varyingPair
      PaperFidelity.Separates
        (data.CorrelationRateIdentity ∧ 0 < data.reference ∧
          data.coincidence (some false) none = data.leftConstant ∧
          data.coincidence none (some false) = data.rightConstant)
        (data.SelectedSingleRates (some false) (some false) (some true) (some true))
  | .varyingMarginalBoundNotUncalibratedEquation2a =>
      let data := CountingRateCountermodels.varyingPair
      PaperFidelity.Separates
        (data.CorrelationRateIdentity ∧ 0 < data.reference ∧
          data.MarginalCountingInequality (some false) (some false) (some true) (some true))
        (data.CountingInequality (some false) (some false) (some true) (some true))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 350000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | normalizedDistributionNotSettingIndependent =>
      exact normalization_does_not_imply_setting_independence
  | imperfectCorrelationNotPerfectCorrelation =>
      exact imperfect_correlation_does_not_imply_perfect_correlation
  | namedRateCalculationNotEquationThreeFormula =>
      exact named_quantum_rate_calculation_does_not_supply_equation_three_formula
  | emergenceInequalityNotCountingRateInequality =>
      exact emergence_inequality_without_detector_bridge_does_not_control_rates
  | compatiblePriorDataNotLocalHiddenVariableTest =>
      exact quantum_compatible_prior_data_need_not_test_local_hidden_variables
  | measuredOrientationsNotDecisiveExperiment =>
      exact two_orientations_without_apparatus_control_are_not_decisive
  | detectedViolationNotLocalResponseFailure =>
      have witness := observed_violation_does_not_identify_which_assumption_failed
      exact ⟨⟨witness.1, witness.2.2⟩, witness.2.1⟩
  | detectorFailureNotLocalResponseFailure =>
      have witness := observed_violation_does_not_identify_which_assumption_failed
      exact ⟨witness.2.2, witness.2.1⟩
  | orientationConstantsNotRemovedSettingRates =>
      exact CountingRateCountermodels.orientation_constants_do_not_extend_to_polarizer_removal
  | probabilityIdentityNotConstantSingles =>
      exact CountingRateCountermodels.probability_bookkeeping_does_not_supply_constant_singles
  | varyingMarginalBoundNotUncalibratedEquation2a =>
      exact CountingRateCountermodels.unspecialized_bound_does_not_supply_equation_2a_without_calibration

theorem fidelity_certificate
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Model : Type uModel}
    {Experiment : Type uExperiment}
    {Partition : Type uPartition}
    (context :
      SemanticContext Setting HiddenState Model Experiment Partition)
    (generalized : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .generalizedBell)
    (counting : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .countingRateTranslation)
    (caveat : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .detectorCaveat)
    (wuShaknov : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .wuShaknovAssessment)
    (kocherCommins : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .kocherComminsAssessment)
    (quantum : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .quantumRatePrediction)
    (apparatus : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .apparatusDesign)
    (decisive : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .decisiveExperiment) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | generalizedBell => exact generalized
  | countingRateTranslation => exact counting
  | detectorCaveat => exact caveat
  | wuShaknovAssessment => exact wuShaknov
  | kocherComminsAssessment => exact kocherCommins
  | quantumRatePrediction => exact quantum
  | apparatusDesign => exact apparatus
  | decisiveExperiment => exact decisive

end Fidelity

end PhysicsLogic.Papers.CHSH1969
