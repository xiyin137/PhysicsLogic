import PhysicsLogic.Papers.PoundRebka1960.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for the Pound-Rebka Redshift Experiment

The independently reviewed ledgers retain physically distinct apparatus,
Doppler calibration, short-baseline controls, inverted observations, offset
diagnosis, the extra inversion-stability premise, the reported two-way
arithmetic, finite-uncertainty agreement, scoped redshift interpretation, and
the separate evidence-support bridge. Value-bearing countermodels prevent
experimental labels, control relations, observed reversals, or support for a
redshift model from being upgraded into the stronger omitted premises.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.PoundRebka1960

open PhysicsLogic.Logic

namespace Fidelity

def qualifiedOffsetDiagnosisDependencySteps : List StepId :=
  [.deriveOffsetDiagnosis, .stateControls, .recordReversal,
    .supplyOffsetDiagnosisCalculation]

def calibratedObservedShiftDependencySteps : List StepId :=
  [.deriveObservedShift, .stateCalibration, .stateControls,
    .recordReversal, .supplyObservedCalculation]

def reportedTwoWayValuesDependencySteps : List StepId :=
  [.deriveReportedValues, .deriveObservedShift, .stateCalibration,
    .stateControls, .recordReversal, .supplyObservedCalculation,
    .supplyPrediction, .supplyAgreementCalculation]

def controlledRedshiftAgreementDependencySteps : List StepId :=
  [.deriveControlledResult, .stateApparatus, .stateCalibration,
    .stateControls, .recordReversal, .deriveOffsetDiagnosis,
    .supplyOffsetDiagnosisCalculation, .stateOffsetAssumption,
    .supplyIsolationCalculation, .deriveObservedShift,
    .supplyObservedCalculation, .supplyPrediction,
    .supplyAgreementCalculation, .deriveReportedValues]

def originalReversalArithmeticDependencySteps : List StepId :=
  [.retainReversalArithmeticFormulaPackage, .deriveControlledResult,
    .stateApparatus, .stateCalibration, .stateControls, .recordReversal,
    .deriveOffsetDiagnosis, .supplyOffsetDiagnosisCalculation,
    .stateOffsetAssumption, .supplyIsolationCalculation,
    .deriveObservedShift, .supplyObservedCalculation, .supplyPrediction,
    .supplyAgreementCalculation, .deriveReportedValues]

def qualifiedExperimentalConclusionDependencySteps : List StepId :=
  [.deriveQualifiedResult, .deriveControlledResult, .stateApparatus,
    .stateCalibration, .stateControls, .recordReversal,
    .deriveOffsetDiagnosis, .supplyOffsetDiagnosisCalculation,
    .stateOffsetAssumption, .supplyIsolationCalculation,
    .deriveObservedShift, .supplyObservedCalculation, .supplyPrediction,
    .supplyAgreementCalculation, .deriveReportedValues,
    .stateInterpretation, .retainPrecisionScope]

def redshiftModelSupportDependencySteps : List StepId :=
  [.deriveModelSupport, .deriveQualifiedResult, .deriveControlledResult,
    .stateApparatus, .stateCalibration, .stateControls, .recordReversal,
    .deriveOffsetDiagnosis, .supplyOffsetDiagnosisCalculation,
    .stateOffsetAssumption, .supplyIsolationCalculation,
    .deriveObservedShift, .supplyObservedCalculation, .supplyPrediction,
    .supplyAgreementCalculation, .deriveReportedValues,
    .stateInterpretation, .retainPrecisionScope, .stateAccessibleEvidence,
    .stateObtainedEvidence, .stateSupportBridge]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .offsetDiagnosis,
     expectedSteps := qualifiedOffsetDiagnosisDependencySteps },
   { claim := .observedShift,
     expectedSteps := calibratedObservedShiftDependencySteps },
   { claim := .reportedValues,
     expectedSteps := reportedTwoWayValuesDependencySteps },
   { claim := .controlledResult,
     expectedSteps := controlledRedshiftAgreementDependencySteps },
   { claim := .reversalArithmetic,
     expectedSteps := originalReversalArithmeticDependencySteps },
   { claim := .qualifiedResult,
     expectedSteps := qualifiedExperimentalConclusionDependencySteps },
   { claim := .modelSupport,
     expectedSteps := redshiftModelSupportDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .offsetDiagnosis,
     expectedStatuses := [.paperDerivation, .importedResult] },
   { claim := .observedShift,
     expectedStatuses := [.paperDerivation, .importedResult] },
   { claim := .reportedValues,
     expectedStatuses := [.paperDerivation, .importedResult] },
   { claim := .controlledResult,
     expectedStatuses :=
       [.paperDerivation, .importedResult, .physicalPrinciple] },
   { claim := .reversalArithmetic,
     expectedStatuses :=
       [.paperDerivation, .importedResult, .physicalPrinciple] },
   { claim := .qualifiedResult,
     expectedStatuses :=
       [.paperDerivation, .importedResult, .physicalPrinciple,
         .interpretiveInference, .authorExpectation] },
   { claim := .modelSupport,
     expectedStatuses :=
       [.interpretiveInference, .paperDerivation, .importedResult,
         .physicalPrinciple, .authorExpectation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .apparatus, expectedRoutes := [] },
   { route := .calibration, expectedRoutes := [] },
   { route := .controls, expectedRoutes := [] },
   { route := .reversal, expectedRoutes := [] },
   { route := .offsetDiagnosis,
     expectedRoutes := [.controls, .reversal] },
   { route := .controlledAgreement,
     expectedRoutes :=
       [.apparatus, .calibration, .controls, .reversal, .offsetDiagnosis] },
   { route := .qualifiedInterpretation,
     expectedRoutes := [.controlledAgreement] },
   { route := .evidenceSupport,
     expectedRoutes := [.qualifiedInterpretation] }]

inductive BoundaryId where
  | namedAgreementNotReportedRatioValue
  | namedReversalRelationsNotOriginalArithmetic
  | namedTwoWayPredictionNotOriginalHeightFormula
  | twoWayGeometryNotPotentialHeightFormula
  | potentialHeightFormulaNotEinsteinFrequencyPrediction
  | oneWayHeightNotTwoWayFrequencyPrediction
  | reportedMantissaNotPotentialFrequencyPrediction
  | unsignedPotentialFormulaNotRedshiftSign
  | namedPropagationNotDistinctPhysicalDirections
  | namedRecordSlotsNotDistinctPhysicalRecords
  | namedCloseBaselineNotDistinctControl
  | reversalObservationNotInversionStability
  | rawReversalNotSensitivityCalibration
  | rawReversalNotTemperatureControl
  | rawReversalNotCalibratedObservedShift
  | offsetDiagnosticAgreementNotInversionStability
  | finiteUncertaintyAgreementNotExactEquality
  | redshiftModelSupportNotGravityTheorySupport
  | redshiftModelSupportNotTheoryTransfer
  | rawCountsNotLiveTimeNormalizedContrast
  | calibratedGainNotOffsetFreeCenter
  | oppositeVelocitiesNotNonzeroSensitivity
  | twoPointCalibrationNotLinearResponse
  | recoilFreeNotThermallyUnshifted
  | equalMeanTemperaturesNotZeroThermalResidual
  | halfAreaAgreementNotFullOffsetStability
  | identicalReversalRecordsNotGravityDetermination
  | samplingRMSNotHardErrorBound
  | correlatedVariancesNotIndependentSum
  | unbiasedGainNotUnbiasedRatioEstimator
  | fourDayTableNotFinalData
  | displayedRowNotExactArithmetic
  | displayedRatioNotExactQuotient
deriving DecidableEq, Repr

open PoundRebkaFramework.Countermodels
open PoundRebkaFramework.Countermodels.CountingDiagnostics
open PoundRebkaFramework.ReportedData

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedAgreementNotReportedRatioValue =>
      PaperFidelity.Separates
        (HasNamedFiniteAgreementAt namedAgreementWithoutReportedRatio)
        (namedAgreementWithoutReportedRatio.reportedRatioValue =
          (105 / 100 : Real))
  | .namedReversalRelationsNotOriginalArithmetic =>
      PaperFidelity.Separates
        (HasNamedReversalAverageAt namedReversalArithmeticWithoutFormulas ∧
          HasNamedReversalDifferenceAt namedReversalArithmeticWithoutFormulas)
        (RetainsOriginalReversalArithmeticAt
          namedReversalArithmeticWithoutFormulas)
  | .namedTwoWayPredictionNotOriginalHeightFormula =>
      PaperFidelity.Separates
        (HasNamedTwoWayPredictionAt namedTwoWayPredictionWithoutHeightFormula)
        (RetainsOriginalTwoWayHeightFormulaAt
          namedTwoWayPredictionWithoutHeightFormula)
  | .twoWayGeometryNotPotentialHeightFormula =>
      PaperFidelity.Separates
        (HasWeakFieldTwoWayGeometryAt
            correctGeometryWithoutPotentialHeightLaw ∧
          HasPositiveWeakFieldScalesAt
            correctGeometryWithoutPotentialHeightLaw)
        (HasWeakFieldPotentialHeightLawAt
          correctGeometryWithoutPotentialHeightLaw)
  | .potentialHeightFormulaNotEinsteinFrequencyPrediction =>
      PaperFidelity.Separates
        (HasWeakFieldTwoWayGeometryAt
            correctPotentialWithoutEinsteinFrequencyPrediction ∧
          HasPositiveWeakFieldScalesAt
              correctPotentialWithoutEinsteinFrequencyPrediction ∧
            HasWeakFieldPotentialHeightLawAt
              correctPotentialWithoutEinsteinFrequencyPrediction)
        (HasEinsteinWeakFieldFrequencyShiftAt
          correctPotentialWithoutEinsteinFrequencyPrediction)
  | .oneWayHeightNotTwoWayFrequencyPrediction =>
      PaperFidelity.Separates
        (HasWeakFieldTwoWayGeometryAt
            oneWayHeightSubstitutedForTwoWayPrediction ∧
          HasPositiveWeakFieldScalesAt
              oneWayHeightSubstitutedForTwoWayPrediction ∧
            HasWeakFieldPotentialHeightLawAt
                oneWayHeightSubstitutedForTwoWayPrediction ∧
              HasOneWayWeakFieldFrequencyShiftAt
                oneWayHeightSubstitutedForTwoWayPrediction)
        (HasEinsteinWeakFieldFrequencyShiftAt
          oneWayHeightSubstitutedForTwoWayPrediction)
  | .reportedMantissaNotPotentialFrequencyPrediction =>
      PaperFidelity.Separates
        (HasReportedWeakFieldPredictedMantissaAt
            reportedMantissaWithoutEinsteinPrediction ∧
          HasWeakFieldTwoWayGeometryAt
              reportedMantissaWithoutEinsteinPrediction ∧
            HasPositiveWeakFieldScalesAt
                reportedMantissaWithoutEinsteinPrediction ∧
              HasWeakFieldPotentialHeightLawAt
                reportedMantissaWithoutEinsteinPrediction)
        (HasEinsteinWeakFieldFrequencyShiftAt
          reportedMantissaWithoutEinsteinPrediction)
  | .unsignedPotentialFormulaNotRedshiftSign =>
      PaperFidelity.Separates
        (HasWeakFieldTwoWayGeometryAt
            reversedGravityOrientationWithPositiveShift ∧
          HasWeakFieldPotentialHeightLawAt
              reversedGravityOrientationWithPositiveShift ∧
            HasEinsteinWeakFieldFrequencyShiftAt
                reversedGravityOrientationWithPositiveShift ∧
              0 < reversedGravityOrientationWithPositiveShift.referenceLightSpeed)
        (HasNegativeWeakFieldPredictionAt
          reversedGravityOrientationWithPositiveShift)
  | .namedPropagationNotDistinctPhysicalDirections =>
      PaperFidelity.Separates
        (HasNamedRisingPropagationAt collapsedDirectionExperiment ∧
          HasNamedFallingPropagationAt collapsedDirectionExperiment)
        (HasDistinctReversalGeometryAt collapsedDirectionExperiment)
  | .namedRecordSlotsNotDistinctPhysicalRecords =>
      PaperFidelity.Separates
        (HasNamedRisingRecordAt collapsedRecordExperiment ∧
          HasNamedFallingRecordAt collapsedRecordExperiment)
        (HasDistinctReversalGeometryAt collapsedRecordExperiment)
  | .namedCloseBaselineNotDistinctControl =>
      PaperFidelity.Separates
        (HasNamedCloseBaselineControlAt collapsedBaselineExperiment)
        (HasDistinctBaselineControlAt collapsedBaselineExperiment)
  | .reversalObservationNotInversionStability =>
      PaperFidelity.Separates
        (reversalRecordsObtained reversalWithDriftingOffset)
        (offsetUnchangedByInversion reversalWithDriftingOffset)
  | .rawReversalNotSensitivityCalibration =>
      PaperFidelity.Separates
        (reversalDataAvailable rawReversalWithoutCalibrationOrControls)
        (sensitivityCalibrationAvailable
          rawReversalWithoutCalibrationOrControls)
  | .rawReversalNotTemperatureControl =>
      PaperFidelity.Separates
        (reversalDataAvailable rawReversalWithoutCalibrationOrControls)
        (temperatureControlsAvailable rawReversalWithoutCalibrationOrControls)
  | .rawReversalNotCalibratedObservedShift =>
      PaperFidelity.Separates
        (reversalDataAvailable rawReversalWithoutCalibrationOrControls)
        (calibratedObservedShiftAvailable
          rawReversalWithoutCalibrationOrControls)
  | .offsetDiagnosticAgreementNotInversionStability =>
      PaperFidelity.Separates
        (closeBaselineDiagnosticAgrees qualifiedDiagnosticWithDriftingOffset)
        (offsetStableAfterDiagnostic qualifiedDiagnosticWithDriftingOffset)
  | .finiteUncertaintyAgreementNotExactEquality =>
      PaperFidelity.Separates
        (agreesWithinReportedUncertainty reportedShiftAgreement)
        (reportedShiftAgreement.measuredShift =
          reportedShiftAgreement.predictedShift)
  | .redshiftModelSupportNotGravityTheorySupport =>
      PaperFidelity.Separates
        (modelSupportWithoutTheoryTransfer.SupportsModel 0 0 0)
        (modelSupportWithoutTheoryTransfer.SupportsTheory 0 0 0)
  | .redshiftModelSupportNotTheoryTransfer =>
      PaperFidelity.Separates
        (modelSupportWithoutTheoryTransfer.SupportsModel 0 0 0)
        (modelSupportWithoutTheoryTransfer.ModelEvidenceTransfersToTheory
          0 0 0)
  | .rawCountsNotLiveTimeNormalizedContrast =>
      PaperFidelity.Separates
        (unequalExposureCounts.ValidAt ∧ unequalExposureCounts.contrast = 0)
        ((unequalExposureCounts.towardCount : Real) - unequalExposureCounts.awayCount = unequalExposureCounts.contrast)
  | .calibratedGainNotOffsetFreeCenter =>
      PaperFidelity.Separates
        (offsetCalibration.PhysicalDopplerAt ∧ offsetCalibration.ValidAt ∧
          offsetCalibration.AffineResponseAt 100 (1 / 5) 30 0 0 ∧ offsetCalibration.gain = 100)
        (offsetCalibration.centralShiftEstimate = 1 / 5)
  | .oppositeVelocitiesNotNonzeroSensitivity =>
      PaperFidelity.Separates
        (degenerateCalibration.PhysicalDopplerAt ∧ degenerateCalibration.positive.ValidAt ∧
          degenerateCalibration.negative.ValidAt ∧ degenerateCalibration.gain = 0)
        degenerateCalibration.ValidAt
  | .twoPointCalibrationNotLinearResponse =>
      PaperFidelity.Separates
        (cubicCalibration.PhysicalDopplerAt ∧ cubicCalibration.ValidAt ∧
          cubicCalibration.positive.contrast = cubicContrast (1 / 5 + cubicCalibration.shift) ∧
          cubicCalibration.negative.contrast = cubicContrast (1 / 5 - cubicCalibration.shift) ∧
          HasDerivAt cubicContrast 1 0)
        (cubicCalibration.centralShiftEstimate = 1 / 5)
  | .recoilFreeNotThermallyUnshifted =>
      PaperFidelity.Separates
        (recoilFreeThermalTransition.RecoilFreeAt ∧ recoilFreeThermalTransition.PhysicalAt ∧
          (recoilFreeThermalTransition.emittedEnergy - recoilFreeThermalTransition.barePhotonEnergy) /
            recoilFreeThermalTransition.barePhotonEnergy = -1 / 5000)
        (recoilFreeThermalTransition.emittedEnergy = recoilFreeThermalTransition.barePhotonEnergy)
  | .equalMeanTemperaturesNotZeroThermalResidual =>
      PaperFidelity.Separates
        (equalMeanThermalHistory.PhysicalAt ∧ equalMeanThermalHistory.actualMeanDifference = 0 ∧
          equalMeanThermalHistory.measuredMeanDifference = 0 ∧ equalMeanThermalHistory.actualShift = -1 / 10000)
        (equalMeanThermalHistory.residual = 0)
  | .halfAreaAgreementNotFullOffsetStability =>
      PaperFidelity.Separates
        (partialAreaReweighting.PartialAreaAt ∧
          2 * partialAreaReweighting.sampledArea = partialAreaReweighting.totalArea ∧
          partialAreaReweighting.closeOffset =
            (partialAreaReweighting.upwardOffset + partialAreaReweighting.downwardOffset) / 2)
        (partialAreaReweighting.upwardOffset = partialAreaReweighting.downwardOffset)
  | .identicalReversalRecordsNotGravityDetermination =>
      PaperFidelity.Separates
        (stableGravityExperiment.PhysicalAt ∧ driftingZeroGravityExperiment.PhysicalAt ∧
          stableGravityExperiment.InversionStableAt ∧
          reversalRecordAccess.recordAt false stableGravityExperiment =
            reversalRecordAccess.recordAt false driftingZeroGravityExperiment)
        (∃ value, reversalRecordAccess.RecordDeterminesValueAt false
          (reversalRecordAccess.recordAt false stableGravityExperiment) value)
  | .samplingRMSNotHardErrorBound =>
      PaperFidelity.Separates
        (countingNoiseModel.MomentsAt ∧ countingNoiseModel.mean = 0 ∧ countingNoiseModel.rms = 1 ∧
          countingNoiseModel.law {countingNoiseModel.observedOutcome} = ENNReal.ofReal (1 / 8))
        (|countingNoiseModel.observedValue - countingNoiseModel.mean| ≤ countingNoiseModel.rms)
  | .correlatedVariancesNotIndependentSum =>
      PaperFidelity.Separates
        (sharedNoiseModel.upwardVariance = 1 ∧ sharedNoiseModel.downwardVariance = 1 ∧ sharedNoiseModel.covariance = 1)
        (sharedNoiseModel.variance = sharedNoiseModel.upwardVariance + sharedNoiseModel.downwardVariance)
  | .unbiasedGainNotUnbiasedRatioEstimator =>
      PaperFidelity.Separates
        ((noisyGainCalibration false).ValidAt ∧ (noisyGainCalibration true).ValidAt ∧
          ((noisyGainCalibration false).gain + (noisyGainCalibration true).gain) / 2 = 4 ∧
          (noiseDividedEstimate false + noiseDividedEstimate true) / 2 = 16 / 15)
        ((noiseDividedEstimate false + noiseDividedEstimate true) / 2 = 1)
  | .fourDayTableNotFinalData =>
      PaperFidelity.Separates
        (firstFourDaysDifference = -4.2 ∧ firstFourDaysAverage = -17.6)
        (firstFourDaysDifference = finalApproximatelyTenDaysDifference ∧ firstFourDaysRMS = finalApproximatelyTenDaysRMS)
  | .displayedRowNotExactArithmetic =>
      PaperFidelity.Separates
        ((firstFourDaysUpward 5).observed + (firstFourDaysUpward 5).temperatureCorrection = -21.1)
        ((firstFourDaysUpward 5).observed + (firstFourDaysUpward 5).temperatureCorrection = (firstFourDaysUpward 5).corrected)
  | .displayedRatioNotExactQuotient =>
      PaperFidelity.Separates
        (finalApproximatelyTenDaysDifference = -5.13 ∧ finalPredictedDifference = -4.92 ∧ finalPrintedRatio = 1.05 ∧
          |finalPrintedRatio - finalApproximatelyTenDaysDifference / finalPredictedDifference| ≤ 0.10)
        (finalPrintedRatio = finalApproximatelyTenDaysDifference / finalPredictedDifference)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedAgreementNotReportedRatioValue =>
      exact named_agreement_does_not_supply_reported_ratio_value
  | namedReversalRelationsNotOriginalArithmetic =>
      obtain ⟨average, difference, notFormula⟩ :=
        named_reversal_relations_do_not_supply_original_arithmetic_formulas
      exact ⟨⟨average, difference⟩, notFormula⟩
  | namedTwoWayPredictionNotOriginalHeightFormula =>
      exact named_two_way_prediction_relation_does_not_supply_original_height_formula
  | twoWayGeometryNotPotentialHeightFormula =>
      obtain ⟨geometry, positiveScales, notPotentialLaw⟩ :=
        correct_two_way_geometry_does_not_supply_potential_height_law
      exact ⟨⟨geometry, positiveScales⟩, notPotentialLaw⟩
  | potentialHeightFormulaNotEinsteinFrequencyPrediction =>
      obtain ⟨geometry, positiveScales, potentialLaw, notPrediction⟩ :=
        potential_height_law_does_not_supply_einstein_frequency_prediction
      exact ⟨⟨geometry, positiveScales, potentialLaw⟩, notPrediction⟩
  | oneWayHeightNotTwoWayFrequencyPrediction =>
      obtain ⟨geometry, positiveScales, potentialLaw, oneWay, notTwoWay⟩ :=
        one_way_height_does_not_supply_two_way_frequency_prediction
      exact ⟨⟨geometry, positiveScales, potentialLaw, oneWay⟩, notTwoWay⟩
  | reportedMantissaNotPotentialFrequencyPrediction =>
      obtain ⟨mantissa, geometry, positiveScales, potentialLaw,
          notPrediction⟩ :=
        reported_prediction_mantissa_does_not_supply_einstein_formula
      exact ⟨⟨mantissa, geometry, positiveScales, potentialLaw⟩, notPrediction⟩
  | unsignedPotentialFormulaNotRedshiftSign =>
      obtain ⟨geometry, potentialLaw, frequencyFormula, positiveLightSpeed,
          notNegative⟩ :=
        unsigned_potential_frequency_formula_does_not_fix_redshift_sign
      exact
        ⟨⟨geometry, potentialLaw, frequencyFormula, positiveLightSpeed⟩,
          notNegative⟩
  | namedPropagationNotDistinctPhysicalDirections =>
      obtain ⟨rising, falling, notDistinct, _notObserved⟩ :=
        named_reversal_relations_do_not_supply_distinct_directions
      exact ⟨⟨rising, falling⟩, notDistinct⟩
  | namedRecordSlotsNotDistinctPhysicalRecords =>
      obtain ⟨rising, falling, notDistinct, _notObserved⟩ :=
        named_reversal_relations_do_not_supply_distinct_records
      exact ⟨⟨rising, falling⟩, notDistinct⟩
  | namedCloseBaselineNotDistinctControl =>
      obtain ⟨namedControl, notDistinct, _notSystematic⟩ :=
        named_close_baseline_relation_does_not_supply_distinct_control
      exact ⟨namedControl, notDistinct⟩
  | reversalObservationNotInversionStability =>
      exact reversal_observation_does_not_supply_inversion_stability
  | rawReversalNotSensitivityCalibration =>
      obtain ⟨reversal, notCalibrated, _notControlled, _notObserved⟩ :=
        reversal_records_without_calibration_and_controls_do_not_supply_observed_shift
      exact ⟨reversal, notCalibrated⟩
  | rawReversalNotTemperatureControl =>
      obtain ⟨reversal, _notCalibrated, notControlled, _notObserved⟩ :=
        reversal_records_without_calibration_and_controls_do_not_supply_observed_shift
      exact ⟨reversal, notControlled⟩
  | rawReversalNotCalibratedObservedShift =>
      obtain ⟨reversal, _notCalibrated, _notControlled, notObserved⟩ :=
        reversal_records_without_calibration_and_controls_do_not_supply_observed_shift
      exact ⟨reversal, notObserved⟩
  | offsetDiagnosticAgreementNotInversionStability =>
      exact close_baseline_offset_agreement_does_not_supply_inversion_stability
  | finiteUncertaintyAgreementNotExactEquality =>
      exact finite_uncertainty_agreement_does_not_supply_exact_shift_equality
  | redshiftModelSupportNotGravityTheorySupport =>
      obtain ⟨model, notTheory, _notTransfer⟩ :=
        redshift_model_support_does_not_supply_gravity_theory_support_without_transfer
      exact ⟨model, notTheory⟩
  | redshiftModelSupportNotTheoryTransfer =>
      obtain ⟨model, _notTheory, notTransfer⟩ :=
        redshift_model_support_does_not_supply_gravity_theory_support_without_transfer
      exact ⟨model, notTransfer⟩
  | rawCountsNotLiveTimeNormalizedContrast =>
      obtain ⟨valid, contrast, notRaw⟩ := unequal_live_exposures_make_raw_count_differences_misleading
      exact ⟨⟨valid, contrast⟩, notRaw⟩
  | calibratedGainNotOffsetFreeCenter =>
      obtain ⟨physical, valid, response, gain, _estimate, notCenter⟩ :=
        actual_opposite_counts_determine_sensitivity_but_not_an_unknown_zero_offset
      exact ⟨⟨physical, valid, response, gain⟩, notCenter⟩
  | oppositeVelocitiesNotNonzeroSensitivity =>
      obtain ⟨physical, positive, negative, gain, invalid⟩ :=
        opposite_applied_velocities_do_not_guarantee_nonzero_measured_sensitivity
      exact ⟨⟨physical, positive, negative, gain⟩, invalid⟩
  | twoPointCalibrationNotLinearResponse =>
      exact two_point_calibration_does_not_eliminate_a_nonlinear_response_remainder
  | recoilFreeNotThermallyUnshifted =>
      obtain ⟨recoilFree, physical, shift, notUnshifted⟩ :=
        unchanged_phonon_occupations_do_not_remove_the_thermal_frequency_shift
      exact ⟨⟨recoilFree, physical, shift⟩, notUnshifted⟩
  | equalMeanTemperaturesNotZeroThermalResidual =>
      exact equal_mean_temperatures_do_not_remove_a_nonlinear_thermal_shift
  | halfAreaAgreementNotFullOffsetStability =>
      exact a_half_area_offset_check_can_agree_exactly_while_the_full_weighted_offset_changes
  | identicalReversalRecordsNotGravityDetermination =>
      obtain ⟨first, second, stable, same, ambiguous⟩ :=
        the_same_calibrated_counting_records_do_not_determine_gravity_without_offset_control
      exact ⟨⟨first, second, stable, same⟩, ambiguous⟩
  | samplingRMSNotHardErrorBound =>
      exact a_nonzero_probability_count_outcome_can_lie_outside_one_rms
  | correlatedVariancesNotIndependentSum =>
      exact correlated_orientation_noise_does_not_allow_variances_to_be_added
  | unbiasedGainNotUnbiasedRatioEstimator =>
      exact unbiased_sensitivity_does_not_make_the_inverse_calibrated_estimator_unbiased
  | fourDayTableNotFinalData =>
      obtain ⟨difference, average, distinct, _rms⟩ := the_four_day_table_and_final_ten_day_report_are_distinct_data
      exact ⟨⟨difference, average⟩, fun collapsed => distinct collapsed.1⟩
  | displayedRowNotExactArithmetic =>
      exact the_last_upward_row_does_not_have_exact_displayed_additive_arithmetic
  | displayedRatioNotExactQuotient =>
      exact the_final_displayed_ratio_and_quotient_are_compatible_but_not_identical

theorem fidelity_certificate
    {T : PoundRebkaTypes}
    (context : SemanticContext T)
    (apparatus : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .apparatus)
    (calibration : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .calibration)
    (controls : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .controls)
    (reversal : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .reversal)
    (offset : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .offsetDiagnosis)
    (agreement : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .controlledAgreement)
    (interpretation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedInterpretation)
    (support : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .evidenceSupport) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | apparatus => exact apparatus
  | calibration => exact calibration
  | controls => exact controls
  | reversal => exact reversal
  | offsetDiagnosis => exact offset
  | controlledAgreement => exact agreement
  | qualifiedInterpretation => exact interpretation
  | evidenceSupport => exact support

end Fidelity

end PhysicsLogic.Papers.PoundRebka1960
