import PhysicsLogic.Papers.Everett1957.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Everett1957

All original source claims preserve closed-system observer scope, universal Process-2 dynamics, relative records without global selection, explicit square-amplitude measure premises, finite versus asymptotic branch statistics, individual-frequency bridges, and qualified observer agreement.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Everett1957

open PhysicsLogic.Logic

namespace Fidelity

open RelativeStateFramework.Countermodels
open SquareAmplitudeFormulaReadout.Countermodels
open OriginalRelativeSubsystemReadout
open OriginalCalibratedBranchMemoryReadout
open OriginalFiniteProductMeasureReadout
open OriginalObserverInterventionReadout

def externalResultDependencySteps : List StepId :=
  [.deriveExternalResult, .stateExternalSetup, .supplyExternalCalculation]

def pureResultDependencySteps : List StepId :=
  [.derivePureResult, .statePureSetup, .supplyPureCalculation]

def relativeResultDependencySteps : List StepId :=
  [.deriveRelativeResult, .stateRelativeSetup, .supplyRelativeCalculation]

def measurementResultDependencySteps : List StepId :=
  [.deriveMeasurementResult, .stateMeasurementSetup, .supplyMeasurementCalculation,
   .supplyMeasurementInterpretation]

def repeatResultDependencySteps : List StepId :=
  [.deriveRepeatResult, .stateRepeatSetup, .supplyRepeatCalculation]

def measureResultDependencySteps : List StepId :=
  [.deriveMeasureResult, .stateMeasureSetup, .supplyMeasureCalculation]

def typicalitySetupDependencySteps : List StepId :=
  [.deriveTypicalitySetup, .deriveMeasureResult, .stateMeasureSetup,
   .supplyMeasureCalculation, .supplyTypicalityProducts]

def typicalityResultDependencySteps : List StepId :=
  [.deriveTypicalityResult, .deriveTypicalitySetup, .deriveMeasureResult, .stateMeasureSetup,
   .supplyMeasureCalculation, .supplyTypicalityProducts, .supplyTypicalityCalculation]

def typicalSequenceResultDependencySteps : List StepId :=
  [.deriveTypicalSequenceResult, .deriveTypicalitySetup, .deriveMeasureResult,
   .stateMeasureSetup, .supplyMeasureCalculation, .supplyTypicalityProducts,
   .supplyTypicalityCalculation, .stateTypicalityBridge]

def observersResultDependencySteps : List StepId :=
  [.deriveObserversResult, .stateObserversSetup, .supplyObserversCalculation]

def conclusionSetupDependencySteps : List StepId :=
  [.deriveConclusionSetup, .derivePureResult, .statePureSetup, .supplyPureCalculation,
   .deriveTypicalityResult, .deriveTypicalitySetup, .deriveMeasureResult, .stateMeasureSetup,
   .supplyMeasureCalculation, .supplyTypicalityProducts, .supplyTypicalityCalculation,
   .deriveObserversResult, .stateObserversSetup, .supplyObserversCalculation,
   .supplyConclusionBridge]

def conclusionResultDependencySteps : List StepId :=
  [.deriveConclusionResult, .deriveConclusionSetup, .derivePureResult, .statePureSetup,
   .supplyPureCalculation, .deriveTypicalityResult, .deriveTypicalitySetup,
   .deriveMeasureResult, .stateMeasureSetup, .supplyMeasureCalculation,
   .supplyTypicalityProducts, .supplyTypicalityCalculation, .deriveObserversResult,
   .stateObserversSetup, .supplyObserversCalculation, .supplyConclusionBridge,
   .supplyConclusionCalculation]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .externalSetup, expectedSteps := [.stateExternalSetup] },
   { claim := .externalCalculation, expectedSteps := [.supplyExternalCalculation] },
   { claim := .externalResult, expectedSteps := externalResultDependencySteps },
   { claim := .pureSetup, expectedSteps := [.statePureSetup] },
   { claim := .pureCalculation, expectedSteps := [.supplyPureCalculation] },
   { claim := .pureResult, expectedSteps := pureResultDependencySteps },
   { claim := .relativeSetup, expectedSteps := [.stateRelativeSetup] },
   { claim := .relativeCalculation, expectedSteps := [.supplyRelativeCalculation] },
   { claim := .relativeResult, expectedSteps := relativeResultDependencySteps },
   { claim := .measurementSetup, expectedSteps := [.stateMeasurementSetup] },
   { claim := .measurementCalculation, expectedSteps := [.supplyMeasurementCalculation] },
   { claim := .measurementInterpretation, expectedSteps := [.supplyMeasurementInterpretation] },
   { claim := .measurementResult, expectedSteps := measurementResultDependencySteps },
   { claim := .repeatSetup, expectedSteps := [.stateRepeatSetup] },
   { claim := .repeatCalculation, expectedSteps := [.supplyRepeatCalculation] },
   { claim := .repeatResult, expectedSteps := repeatResultDependencySteps },
   { claim := .measureSetup, expectedSteps := [.stateMeasureSetup] },
   { claim := .measureCalculation, expectedSteps := [.supplyMeasureCalculation] },
   { claim := .measureResult, expectedSteps := measureResultDependencySteps },
   { claim := .typicalityProducts, expectedSteps := [.supplyTypicalityProducts] },
   { claim := .typicalitySetup, expectedSteps := typicalitySetupDependencySteps },
   { claim := .typicalityCalculation, expectedSteps := [.supplyTypicalityCalculation] },
   { claim := .typicalityBridge, expectedSteps := [.stateTypicalityBridge] },
   { claim := .typicalityResult, expectedSteps := typicalityResultDependencySteps },
   { claim := .typicalSequenceResult, expectedSteps := typicalSequenceResultDependencySteps },
   { claim := .observersSetup, expectedSteps := [.stateObserversSetup] },
   { claim := .observersCalculation, expectedSteps := [.supplyObserversCalculation] },
   { claim := .observersResult, expectedSteps := observersResultDependencySteps },
   { claim := .conclusionBridge, expectedSteps := [.supplyConclusionBridge] },
   { claim := .conclusionSetup, expectedSteps := conclusionSetupDependencySteps },
   { claim := .conclusionCalculation, expectedSteps := [.supplyConclusionCalculation] },
   { claim := .conclusionResult, expectedSteps := conclusionResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .externalSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .externalCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .externalResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation] },
   { claim := .pureSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .pureCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .pureResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation] },
   { claim := .relativeSetup,
     expectedStatuses := [.importedResult] },
   { claim := .relativeCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .relativeResult,
     expectedStatuses := [.logicalRule, .importedResult, .paperDerivation] },
   { claim := .measurementSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .measurementCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .measurementInterpretation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .measurementResult,
     expectedStatuses := [.interpretiveInference, .physicalPrinciple, .paperDerivation] },
   { claim := .repeatSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .repeatCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .repeatResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation] },
   { claim := .measureSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .measureCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .measureResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation] },
   { claim := .typicalityProducts,
     expectedStatuses := [.paperDerivation] },
   { claim := .typicalitySetup,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation] },
   { claim := .typicalityCalculation,
     expectedStatuses := [.importedResult] },
   { claim := .typicalityBridge,
     expectedStatuses := [.definition] },
   { claim := .typicalityResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation, .importedResult] },
   { claim := .typicalSequenceResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation, .importedResult, .definition] },
   { claim := .observersSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .observersCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .observersResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation] },
   { claim := .conclusionBridge,
     expectedStatuses := [.interpretiveInference] },
   { claim := .conclusionSetup,
     expectedStatuses := [.interpretiveInference, .logicalRule, .physicalPrinciple, .paperDerivation, .importedResult] },
   { claim := .conclusionCalculation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .conclusionResult,
     expectedStatuses := [.interpretiveInference, .logicalRule, .physicalPrinciple, .paperDerivation, .importedResult] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .externalObservationLimit, expectedRoutes := [] },
   { route := .pureWaveTheory, expectedRoutes := [] },
   { route := .relativeState, expectedRoutes := [] },
   { route := .linearMeasurement, expectedRoutes := [] },
   { route := .repeatedBranching, expectedRoutes := [] },
   { route := .measureUniqueness, expectedRoutes := [] },
   { route := .statisticalTypicality, expectedRoutes := [.measureUniqueness] },
   { route := .multipleObservers, expectedRoutes := [] },
   { route := .qualifiedConclusion, expectedRoutes := [.pureWaveTheory, .statisticalTypicality, .multipleObservers] }]

inductive BoundaryId where
  | closedObserverProblemNotPureWaveCompletion
  | twoCorrelatedBranchesNotSelectedGlobalOutcome
  | positiveMeasureNotSquareAmplitude
  | namedSquareAmplitudeNotPrintedFormula
  | finiteSequenceNotAsymptoticTypicality
  | aggregateTypicalityNotIndividualFrequencyBridge
  | universalLinearEvolutionNotContinuousHistory
  | nonzeroCoefficientNotRelativeStateNormalization
  | normalizedCompositeNotNonfactorizable
  | firstRelativeStateNotSecondRelativeState
  | distinctRelativeStatesNotAbsoluteSubsystemState
  | firstEigenstateCalibrationNotSecondCalibration
  | firstLinearAmplitudeNotSecondAmplitude
  | twoRetainedBranchesNotOneGlobalSelection
  | definiteRelativeRecordNotOtherBranchDeletion
  | equalBranchCountNotEqualBranchWeight
  | phaseInsensitiveWeightNotSignedAmplitude
  | firstBranchRepeatabilityNotSecondBranchRepeatability
  | normalizedOutcomeWeightsNotSequenceProduct
  | oneSequenceProductNotReverseSequenceProduct
  | mixedBranchCountNotMixedBranchMeasure
  | normalizedProductMeasureNotEmptyFiniteException
  | zeroAsymptoticExceptionNotZeroFiniteException
  | selectedHistoryDecayNotWholeExceptionalSetDecay
  | decreasingExceptionTailNotZeroNextException
  | finiteMemoryFrequencyNotBornFrequency
  | smallExceptionalMeasureNotEmptyExceptionalSet
  | oneSequenceProductNotGlobalNormalization
  | observerAgreementNotNoncommutingStability
  | localNoncommutingDisturbanceNotRemoteDisturbance
  | remoteNoninteractionNotLocalCommutativity
  | uninterruptedRepeatabilityNotInterruptedRepeatability
  | actualRecordAgreementNotSingleOutcomeState
  | correlatedMeasurementNotCommunication
  | communicatingRecordsNotLostCoherence
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .closedObserverProblemNotPureWaveCompletion =>
      PaperFidelity.Separates
        (closedObserverSystemWithoutPureWaveCompletion.HasExternalObservationProblem ∧ closedObserverSystemWithoutPureWaveCompletion.HasExternalObservationLimitation)
        closedObserverSystemWithoutPureWaveCompletion.HasPureWaveCompletion
  | .twoCorrelatedBranchesNotSelectedGlobalOutcome =>
      PaperFidelity.Separates
        (calibratedBranchesWithoutSelection.containsBranch false false false ∧ calibratedBranchesWithoutSelection.containsBranch false true false)
        (calibratedBranchesWithoutSelection.globallySelectsSingleOutcome false false)
  | .positiveMeasureNotSquareAmplitude =>
      PaperFidelity.Separates
        positiveNormalizedMeasureWithoutSquareAmplitude.HasPositiveNormalizedMeasure
        positiveNormalizedMeasureWithoutSquareAmplitude.HasSquareAmplitudeMeasure
  | .namedSquareAmplitudeNotPrintedFormula =>
      PaperFidelity.Separates
        (NamedSquareAmplitudeMeasureAt wrongNamedSquareAmplitudeMeasure ∧ wrongNamedSquareAmplitudeMeasure.EquationTwentySevenAdditivityAt)
        wrongNamedSquareAmplitudeMeasure.SourceFormulaAt
  | .finiteSequenceNotAsymptoticTypicality =>
      PaperFidelity.Separates
        finiteProductSequenceWithoutAsymptoticLimit.HasFiniteProductMeasure
        finiteProductSequenceWithoutAsymptoticLimit.HasVanishingExceptionalMeasure
  | .aggregateTypicalityNotIndividualFrequencyBridge =>
      PaperFidelity.Separates
        (bulkTypicalityWithoutIndividualFrequencyBridge.HasAggregateTypicality ∧ bulkTypicalityWithoutIndividualFrequencyBridge.SelectedSequenceOutsideExceptionalSet)
        bulkTypicalityWithoutIndividualFrequencyBridge.HasIndividualFrequencyBridge
  | .universalLinearEvolutionNotContinuousHistory =>
      PaperFidelity.Separates
        universalLinearEvolutionWithoutContinuousHistory.HasUniversalLinearEvolution
        universalLinearEvolutionWithoutContinuousHistory.HasContinuousStateEvolution
  | .nonzeroCoefficientNotRelativeStateNormalization =>
      PaperFidelity.Separates
        (0 < nonzeroCoefficientWithWrongRelativeNormalization.firstFirstCoefficientValue)
        (nonzeroCoefficientWithWrongRelativeNormalization.firstRelativeNormalizationValue ^ 2 =
          nonzeroCoefficientWithWrongRelativeNormalization.firstFirstCoefficientValue ^ 2 +
            nonzeroCoefficientWithWrongRelativeNormalization.firstSecondCoefficientValue ^ 2)
  | .normalizedCompositeNotNonfactorizable =>
      PaperFidelity.Separates
        (normalizedFactorizedCompositeState.firstFirstCoefficientValue ^ 2 +
          normalizedFactorizedCompositeState.firstSecondCoefficientValue ^ 2 +
            normalizedFactorizedCompositeState.secondFirstCoefficientValue ^ 2 +
              normalizedFactorizedCompositeState.secondSecondCoefficientValue ^ 2 = 1)
        (normalizedFactorizedCompositeState.firstFirstCoefficientValue *
            normalizedFactorizedCompositeState.secondSecondCoefficientValue -
          normalizedFactorizedCompositeState.firstSecondCoefficientValue *
            normalizedFactorizedCompositeState.secondFirstCoefficientValue ≠ 0)
  | .firstRelativeStateNotSecondRelativeState =>
      PaperFidelity.Separates
        (firstRelativeStateWithWrongSecondRelativeState.firstRelativeFirstComponentValue =
          firstRelativeStateWithWrongSecondRelativeState.firstFirstCoefficientValue /
            firstRelativeStateWithWrongSecondRelativeState.firstRelativeNormalizationValue)
        (firstRelativeStateWithWrongSecondRelativeState.secondRelativeFirstComponentValue =
          firstRelativeStateWithWrongSecondRelativeState.secondFirstCoefficientValue /
            firstRelativeStateWithWrongSecondRelativeState.secondRelativeNormalizationValue)
  | .distinctRelativeStatesNotAbsoluteSubsystemState =>
      PaperFidelity.Separates
        (physicalThreeFifthsFourFifthsRelativeStates.firstRelativeFirstComponentValue ≠
          physicalThreeFifthsFourFifthsRelativeStates.secondRelativeFirstComponentValue)
        (0 < physicalThreeFifthsFourFifthsRelativeStates.independentlyAssignedAbsoluteStateCountValue)
  | .firstEigenstateCalibrationNotSecondCalibration =>
      PaperFidelity.Separates
        (firstCalibrationWithoutSecondCalibration.firstObserverRecordValue =
          firstCalibrationWithoutSecondCalibration.firstObjectOutcomeValue)
        (firstCalibrationWithoutSecondCalibration.secondObserverRecordValue =
          firstCalibrationWithoutSecondCalibration.secondObjectOutcomeValue)
  | .firstLinearAmplitudeNotSecondAmplitude =>
      PaperFidelity.Separates
        (firstLinearAmplitudeWithoutSecondAmplitude.firstOutputAmplitudeValue =
          firstLinearAmplitudeWithoutSecondAmplitude.firstInputAmplitudeValue)
        (firstLinearAmplitudeWithoutSecondAmplitude.secondOutputAmplitudeValue =
          firstLinearAmplitudeWithoutSecondAmplitude.secondInputAmplitudeValue)
  | .twoRetainedBranchesNotOneGlobalSelection =>
      PaperFidelity.Separates
        (physicalUnequalTwoBranchObserverMemory.retainedBranchCountValue = 2)
        (physicalUnequalTwoBranchObserverMemory.globallySelectedOutcomeCountValue = 1)
  | .definiteRelativeRecordNotOtherBranchDeletion =>
      PaperFidelity.Separates
        (physicalUnequalTwoBranchObserverMemory.firstObserverRecordValue =
          physicalUnequalTwoBranchObserverMemory.firstObjectOutcomeValue)
        (physicalUnequalTwoBranchObserverMemory.retainedBranchCountValue = 1)
  | .equalBranchCountNotEqualBranchWeight =>
      PaperFidelity.Separates
        (physicalUnequalTwoBranchObserverMemory.retainedBranchCountValue = 2)
        (physicalUnequalTwoBranchObserverMemory.firstBranchWeightValue =
          physicalUnequalTwoBranchObserverMemory.secondBranchWeightValue)
  | .phaseInsensitiveWeightNotSignedAmplitude =>
      PaperFidelity.Separates
        (physicalUnequalTwoBranchObserverMemory.phaseReversedFirstWeightValue =
          physicalUnequalTwoBranchObserverMemory.firstBranchWeightValue)
        (physicalUnequalTwoBranchObserverMemory.phaseReversedFirstAmplitudeValue =
          physicalUnequalTwoBranchObserverMemory.firstInputAmplitudeValue)
  | .firstBranchRepeatabilityNotSecondBranchRepeatability =>
      PaperFidelity.Separates
        (firstBranchRepeatWithoutSecondBranchRepeat.firstRepeatedRecordValue =
          firstBranchRepeatWithoutSecondBranchRepeat.firstObserverRecordValue)
        (firstBranchRepeatWithoutSecondBranchRepeat.secondRepeatedRecordValue =
          firstBranchRepeatWithoutSecondBranchRepeat.secondObserverRecordValue)
  | .normalizedOutcomeWeightsNotSequenceProduct =>
      PaperFidelity.Separates
        (singleOutcomeWeightsWithoutMixedProduct.firstOutcomeWeightValue +
          singleOutcomeWeightsWithoutMixedProduct.secondOutcomeWeightValue = 1)
        (singleOutcomeWeightsWithoutMixedProduct.firstSecondSequenceWeightValue =
          singleOutcomeWeightsWithoutMixedProduct.firstOutcomeWeightValue *
            singleOutcomeWeightsWithoutMixedProduct.secondOutcomeWeightValue)
  | .oneSequenceProductNotReverseSequenceProduct =>
      PaperFidelity.Separates
        (firstProductWithoutReversedSequenceProduct.firstSecondSequenceWeightValue =
          firstProductWithoutReversedSequenceProduct.firstOutcomeWeightValue *
            firstProductWithoutReversedSequenceProduct.secondOutcomeWeightValue)
        (firstProductWithoutReversedSequenceProduct.secondFirstSequenceWeightValue =
          firstProductWithoutReversedSequenceProduct.secondOutcomeWeightValue *
            firstProductWithoutReversedSequenceProduct.firstOutcomeWeightValue)
  | .mixedBranchCountNotMixedBranchMeasure =>
      PaperFidelity.Separates
        (physicalUnequalTwoObservationProductMeasure.branchCountingMixedFractionValue =
          (physicalUnequalTwoObservationProductMeasure.mixedSequenceCountValue : Real) /
            physicalUnequalTwoObservationProductMeasure.totalSequenceCountValue)
        (physicalUnequalTwoObservationProductMeasure.mixedSequenceWeightValue =
          physicalUnequalTwoObservationProductMeasure.branchCountingMixedFractionValue)
  | .normalizedProductMeasureNotEmptyFiniteException =>
      PaperFidelity.Separates
        (physicalUnequalTwoObservationProductMeasure.totalSequenceWeightValue = 1)
        (physicalUnequalTwoObservationProductMeasure.finiteExceptionalMeasureValue = 0)
  | .zeroAsymptoticExceptionNotZeroFiniteException =>
      PaperFidelity.Separates
        (Filter.Tendsto
          physicalUnequalTwoObservationProductMeasure.exceptionalTailValueAt
            Filter.atTop (nhds 0))
        (physicalUnequalTwoObservationProductMeasure.finiteExceptionalMeasureValue = 0)
  | .selectedHistoryDecayNotWholeExceptionalSetDecay =>
      PaperFidelity.Separates
        (geometricHistoryWithNonvanishingExceptionalSet.HasFiniteProductMeasure ∧
          Filter.Tendsto
            (fun length : Nat =>
              geometricHistoryWithNonvanishingExceptionalSet.firstOutcomeWeight ^
                (length +
                  geometricHistoryWithNonvanishingExceptionalSet.selectedSequenceLength))
              Filter.atTop (nhds 0))
        geometricHistoryWithNonvanishingExceptionalSet.HasVanishingExceptionalMeasure
  | .decreasingExceptionTailNotZeroNextException =>
      PaperFidelity.Separates
        (physicalUnequalTwoObservationProductMeasure.laterExceptionalMeasureValue <
          physicalUnequalTwoObservationProductMeasure.finiteExceptionalMeasureValue)
        (physicalUnequalTwoObservationProductMeasure.laterExceptionalMeasureValue = 0)
  | .finiteMemoryFrequencyNotBornFrequency =>
      PaperFidelity.Separates
        (physicalUnequalTwoObservationProductMeasure.selectedFirstOutcomeFrequencyValue =
          (physicalUnequalTwoObservationProductMeasure.selectedFirstOutcomeCountValue : Real) /
            physicalUnequalTwoObservationProductMeasure.selectedSequenceLengthValue)
        (physicalUnequalTwoObservationProductMeasure.selectedFirstOutcomeFrequencyValue =
          physicalUnequalTwoObservationProductMeasure.firstOutcomeWeightValue)
  | .smallExceptionalMeasureNotEmptyExceptionalSet =>
      PaperFidelity.Separates
        (physicalUnequalTwoObservationProductMeasure.finiteExceptionalMeasureValue <
          physicalUnequalTwoObservationProductMeasure.frequencyToleranceValue)
        (physicalUnequalTwoObservationProductMeasure.finiteExceptionalSequenceCountValue = 0)
  | .oneSequenceProductNotGlobalNormalization =>
      PaperFidelity.Separates
        (correctSelectedProductWithWrongTotalNormalization.firstFirstSequenceWeightValue =
          correctSelectedProductWithWrongTotalNormalization.firstOutcomeWeightValue ^ 2)
        (correctSelectedProductWithWrongTotalNormalization.totalSequenceWeightValue = 1)
  | .observerAgreementNotNoncommutingStability =>
      PaperFidelity.Separates
        (physicalCommunicatingLocalAndRemoteObservers.firstCommunicatedRecordValue =
          physicalCommunicatingLocalAndRemoteObservers.secondCommunicatedRecordValue)
        (physicalCommunicatingLocalAndRemoteObservers.localNoncommutingFirstRecordValue =
          physicalCommunicatingLocalAndRemoteObservers.localNoncommutingRepeatedRecordValue)
  | .localNoncommutingDisturbanceNotRemoteDisturbance =>
      PaperFidelity.Separates
        (physicalCommunicatingLocalAndRemoteObservers.localNoncommutingFirstRecordValue ≠
          physicalCommunicatingLocalAndRemoteObservers.localNoncommutingRepeatedRecordValue)
        (physicalCommunicatingLocalAndRemoteObservers.remoteFirstRecordValue ≠
          physicalCommunicatingLocalAndRemoteObservers.remoteRepeatedRecordValue)
  | .remoteNoninteractionNotLocalCommutativity =>
      PaperFidelity.Separates
        (physicalCommunicatingLocalAndRemoteObservers.remoteInteractionStrengthValue = 0)
        (physicalCommunicatingLocalAndRemoteObservers.localCommutatorResidualValue = 0)
  | .uninterruptedRepeatabilityNotInterruptedRepeatability =>
      PaperFidelity.Separates
        (physicalCommunicatingLocalAndRemoteObservers.uninterruptedFirstRecordValue =
          physicalCommunicatingLocalAndRemoteObservers.uninterruptedRepeatedRecordValue)
        (physicalCommunicatingLocalAndRemoteObservers.localNoncommutingFirstRecordValue =
          physicalCommunicatingLocalAndRemoteObservers.localNoncommutingRepeatedRecordValue)

  | .actualRecordAgreementNotSingleOutcomeState =>
      PaperFidelity.Separates
        PhysicalRecords.unequalComplexProcess.NonvacuousRecordComparisonAt
        (∃ outcome, PhysicalRecords.unequalComplexProcess.HasCertainComparedOutcome outcome)
  | .correlatedMeasurementNotCommunication =>
      PaperFidelity.Separates
        (PhysicalRecords.uncommunicatedProcess.MeasurementInputs ∧
          PhysicsLogic.Framework.CoherentRecordMeasurement.HasCertainCorrelation
            PhysicalRecords.uncommunicatedProcess.measuredState ∧
          PhysicsLogic.Framework.CoherentRecordMeasurement.squaredNorm
            PhysicalRecords.uncommunicatedProcess.comparedState = 1)
        PhysicalRecords.uncommunicatedProcess.NonvacuousRecordComparisonAt
  | .communicatingRecordsNotLostCoherence =>
      PaperFidelity.Separates
        PhysicalRecords.unequalComplexProcess.NonvacuousRecordComparisonAt
        (PhysicalRecords.retainedInterbranchCoherence = 0)

set_option maxRecDepth 1100000 in
set_option maxHeartbeats 850000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | closedObserverProblemNotPureWaveCompletion =>
      have witness := closed_system_limitation_does_not_supply_pure_wave_completion
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | twoCorrelatedBranchesNotSelectedGlobalOutcome =>
      have witness := two_correlated_branches_do_not_select_one_global_outcome
      exact ⟨⟨witness.2.2.1, witness.2.2.2.1⟩,
        witness.2.2.2.2.2.2⟩
  | positiveMeasureNotSquareAmplitude =>
      exact positivity_alone_does_not_identify_square_amplitude
  | namedSquareAmplitudeNotPrintedFormula =>
      have witness := named_square_amplitude_measure_does_not_supply_equations_twenty_seven_through_thirty_one
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | finiteSequenceNotAsymptoticTypicality =>
      exact finite_sequence_data_does_not_supply_the_asymptotic_limit
  | aggregateTypicalityNotIndividualFrequencyBridge =>
      have witness := bulk_typicality_does_not_supply_the_individual_sequence_bridge
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | universalLinearEvolutionNotContinuousHistory =>
      exact universal_linear_dynamics_labels_do_not_supply_continuous_state_evolution
  | nonzeroCoefficientNotRelativeStateNormalization =>
      exact a_nonzero_composite_coefficient_does_not_fix_relative_state_normalization
  | normalizedCompositeNotNonfactorizable =>
      exact normalization_does_not_make_a_composite_state_nonfactorizable
  | firstRelativeStateNotSecondRelativeState =>
      exact the_first_conditioned_subsystem_state_does_not_fix_the_second
  | distinctRelativeStatesNotAbsoluteSubsystemState =>
      exact distinct_relative_states_do_not_supply_an_independent_absolute_state
  | firstEigenstateCalibrationNotSecondCalibration =>
      exact calibration_of_one_eigenstate_does_not_calibrate_the_other
  | firstLinearAmplitudeNotSecondAmplitude =>
      exact preserving_one_superposition_coefficient_does_not_preserve_the_other
  | twoRetainedBranchesNotOneGlobalSelection =>
      exact two_retained_relative_branches_do_not_select_one_global_outcome
  | definiteRelativeRecordNotOtherBranchDeletion =>
      exact one_definite_relative_memory_does_not_delete_the_other_branch
  | equalBranchCountNotEqualBranchWeight =>
      exact two_equally_counted_branches_do_not_have_equal_square_amplitude_weight
  | phaseInsensitiveWeightNotSignedAmplitude =>
      exact an_amplitude_phase_reversal_does_not_preserve_the_signed_amplitude
  | firstBranchRepeatabilityNotSecondBranchRepeatability =>
      exact repeatability_in_one_relative_branch_does_not_prove_the_other_branch
  | normalizedOutcomeWeightsNotSequenceProduct =>
      exact normalized_single_observation_weights_do_not_supply_a_sequence_product
  | oneSequenceProductNotReverseSequenceProduct =>
      exact one_sequence_product_does_not_fix_the_reverse_sequence_weight
  | mixedBranchCountNotMixedBranchMeasure =>
      exact counting_mixed_branches_does_not_give_their_square_amplitude_measure
  | normalizedProductMeasureNotEmptyFiniteException =>
      exact a_normalized_product_measure_does_not_remove_positive_measure_finite_exceptions
  | zeroAsymptoticExceptionNotZeroFiniteException =>
      exact a_vanishing_asymptotic_exceptional_measure_does_not_vanish_at_finite_length
  | selectedHistoryDecayNotWholeExceptionalSetDecay =>
      exact a_vanishing_selected_product_history_does_not_make_the_whole_exceptional_set_vanish
  | decreasingExceptionTailNotZeroNextException =>
      exact a_decreasing_exceptional_tail_does_not_remove_the_next_finite_exception
  | finiteMemoryFrequencyNotBornFrequency =>
      exact one_finite_memory_sequence_need_not_have_the_born_frequency
  | smallExceptionalMeasureNotEmptyExceptionalSet =>
      exact a_small_finite_exceptional_measure_does_not_eliminate_exceptional_sequences
  | oneSequenceProductNotGlobalNormalization =>
      exact one_correct_sequence_product_does_not_normalize_all_memory_sequences
  | observerAgreementNotNoncommutingStability =>
      exact observer_agreement_does_not_prevent_a_noncommuting_local_disturbance
  | localNoncommutingDisturbanceNotRemoteDisturbance =>
      exact a_noncommuting_local_disturbance_does_not_disturb_a_remote_repeat
  | remoteNoninteractionNotLocalCommutativity =>
      exact remote_noninteraction_does_not_make_local_observables_commute
  | uninterruptedRepeatabilityNotInterruptedRepeatability =>
      exact uninterrupted_repeatability_does_not_survive_a_noncommuting_intervention
  | actualRecordAgreementNotSingleOutcomeState =>
      exact PhysicalRecords.record_agreement_does_not_produce_a_single_outcome_state
  | correlatedMeasurementNotCommunication =>
      exact PhysicalRecords.correlated_measurement_does_not_supply_communication
  | communicatingRecordsNotLostCoherence =>
      exact PhysicalRecords.communicating_records_do_not_remove_global_coherence

theorem fidelity_certificate
    {T : EverettTypes}
    (context : SemanticContext T)
    (externalObservationLimit : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .externalObservationLimit)
    (pureWaveTheory : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .pureWaveTheory)
    (relativeState : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .relativeState)
    (linearMeasurement : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .linearMeasurement)
    (repeatedBranching : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .repeatedBranching)
    (measureUniqueness : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .measureUniqueness)
    (statisticalTypicality : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .statisticalTypicality)
    (multipleObservers : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .multipleObservers)
    (qualifiedConclusion : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedConclusion)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | externalObservationLimit => exact externalObservationLimit
  | pureWaveTheory => exact pureWaveTheory
  | relativeState => exact relativeState
  | linearMeasurement => exact linearMeasurement
  | repeatedBranching => exact repeatedBranching
  | measureUniqueness => exact measureUniqueness
  | statisticalTypicality => exact statisticalTypicality
  | multipleObservers => exact multipleObservers
  | qualifiedConclusion => exact qualifiedConclusion

end Fidelity

end PhysicsLogic.Papers.Everett1957
