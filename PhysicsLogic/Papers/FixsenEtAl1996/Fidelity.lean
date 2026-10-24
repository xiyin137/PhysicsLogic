import PhysicsLogic.Papers.FixsenEtAl1996.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Fixsen et al. 1996

The complete source ledgers preserve full FIRAS mission reduction, monopole
detection, the printed linear blackbody fit and distortion formulas,
systematics-qualified temperature, dipole analysis, 95-percent distortion
limits, imported energy-release interpretation, Galactic foregrounds, and
the remaining external calibrator obligation.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.FixsenEtAl1996

open PhysicsLogic.Logic

namespace Fidelity

open CosmicSpectrumFormulaReadout.Countermodels
open FirasDipoleMeasurementReadout
open FirasDistortionEpochReadout
open FirasFramework.Countermodels
open FirasInstrumentCalibrationReadout
open FirasTemperatureMethodReadout

def reductionResultDependencySteps : List StepId :=
  [.deriveDataReduction, .stateSetup, .calculateDataReduction]

def detectionResultDependencySteps : List StepId :=
  [.deriveMonopoleDetection, .deriveDataReduction, .stateSetup,
    .calculateDataReduction, .calculateComponentSeparation,
    .calculateUncertainty, .calculateAlternateRobustness,
    .calculateMonopoleDetection]

def linearFormulaDependencySteps : List StepId :=
  [.retainLinearFitFormula, .deriveMonopoleDetection, .deriveDataReduction,
    .stateSetup, .calculateDataReduction, .calculateComponentSeparation,
    .calculateUncertainty, .calculateAlternateRobustness,
    .calculateMonopoleDetection, .calculateBlackbodyFit]

def blackbodyResultDependencySteps : List StepId :=
  [.deriveBlackbodyResult, .deriveMonopoleDetection, .deriveDataReduction,
    .stateSetup, .calculateDataReduction, .calculateComponentSeparation,
    .calculateUncertainty, .calculateAlternateRobustness,
    .calculateMonopoleDetection, .calculateBlackbodyFit,
    .retainLinearFitFormula]

def temperatureResultDependencySteps : List StepId :=
  [.deriveTemperatureResult, .deriveDataReduction, .stateSetup,
    .calculateDataReduction, .deriveMonopoleDetection,
    .calculateComponentSeparation, .calculateUncertainty,
    .calculateAlternateRobustness, .calculateMonopoleDetection,
    .deriveBlackbodyResult, .calculateBlackbodyFit, .retainLinearFitFormula,
    .calculateTemperatureScale]

def dipoleResultDependencySteps : List StepId :=
  [.deriveDipoleResult, .deriveDataReduction, .stateSetup,
    .calculateDataReduction, .calculateDipole]

def distortionFormulaDependencySteps : List StepId :=
  [.retainDistortionFormula, .deriveBlackbodyResult, .deriveMonopoleDetection,
    .deriveDataReduction, .stateSetup, .calculateDataReduction,
    .calculateComponentSeparation, .calculateUncertainty,
    .calculateAlternateRobustness, .calculateMonopoleDetection,
    .calculateBlackbodyFit, .retainLinearFitFormula,
    .calculateDistortionLimits]

def distortionResultDependencySteps : List StepId :=
  [.deriveDistortionLimits, .deriveBlackbodyResult, .deriveMonopoleDetection,
    .deriveDataReduction, .stateSetup, .calculateDataReduction,
    .calculateComponentSeparation, .calculateUncertainty,
    .calculateAlternateRobustness, .calculateMonopoleDetection,
    .calculateBlackbodyFit, .retainLinearFitFormula,
    .calculateDistortionLimits, .retainDistortionFormula]

def energyReleaseResultDependencySteps : List StepId :=
  [.deriveEnergyReleaseResult, .deriveDistortionLimits, .deriveBlackbodyResult,
    .deriveMonopoleDetection, .deriveDataReduction, .stateSetup,
    .calculateDataReduction, .calculateComponentSeparation,
    .calculateUncertainty, .calculateAlternateRobustness,
    .calculateMonopoleDetection, .calculateBlackbodyFit,
    .retainLinearFitFormula, .calculateDistortionLimits,
    .retainDistortionFormula, .importWrightInterpretation,
    .supplyEnergyReleaseInterpretationCalculation]

def completeResultDependencySteps : List StepId :=
  [.deriveCompleteResult, .deriveDataReduction, .stateSetup,
    .calculateDataReduction, .deriveMonopoleDetection,
    .calculateComponentSeparation, .calculateUncertainty,
    .calculateAlternateRobustness, .calculateMonopoleDetection,
    .deriveBlackbodyResult, .calculateBlackbodyFit, .retainLinearFitFormula,
    .deriveTemperatureResult, .calculateTemperatureScale, .deriveDipoleResult,
    .calculateDipole, .deriveDistortionLimits, .calculateDistortionLimits,
    .retainDistortionFormula, .deriveEnergyReleaseResult,
    .importWrightInterpretation, .supplyEnergyReleaseInterpretationCalculation,
    .retainCalibratorDeferral]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .setup, expectedSteps := [.stateSetup] },
   { claim := .reductionCalculation, expectedSteps := [.calculateDataReduction] },
   { claim := .reductionResult, expectedSteps := reductionResultDependencySteps },
   { claim := .separationCalculation, expectedSteps := [.calculateComponentSeparation] },
   { claim := .uncertaintyCalculation, expectedSteps := [.calculateUncertainty] },
   { claim := .robustnessCalculation, expectedSteps := [.calculateAlternateRobustness] },
   { claim := .detectionCalculation, expectedSteps := [.calculateMonopoleDetection] },
   { claim := .detectionResult, expectedSteps := detectionResultDependencySteps },
   { claim := .blackbodyCalculation, expectedSteps := [.calculateBlackbodyFit] },
   { claim := .linearFormula, expectedSteps := linearFormulaDependencySteps },
   { claim := .blackbodyResult, expectedSteps := blackbodyResultDependencySteps },
   { claim := .temperatureCalculation, expectedSteps := [.calculateTemperatureScale] },
   { claim := .temperatureResult, expectedSteps := temperatureResultDependencySteps },
   { claim := .dipoleCalculation, expectedSteps := [.calculateDipole] },
   { claim := .dipoleResult, expectedSteps := dipoleResultDependencySteps },
   { claim := .distortionCalculation, expectedSteps := [.calculateDistortionLimits] },
   { claim := .distortionFormula, expectedSteps := distortionFormulaDependencySteps },
   { claim := .distortionResult, expectedSteps := distortionResultDependencySteps },
   { claim := .importedInterpretation, expectedSteps := [.importWrightInterpretation] },
   { claim := .energyReleaseCalculation, expectedSteps := [.supplyEnergyReleaseInterpretationCalculation] },
   { claim := .energyReleaseResult, expectedSteps := energyReleaseResultDependencySteps },
   { claim := .calibratorDeferred, expectedSteps := [.retainCalibratorDeferral] },
   { claim := .completeResult, expectedSteps := completeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .setup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .reductionCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .reductionResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .separationCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .uncertaintyCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .robustnessCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .detectionCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .detectionResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .blackbodyCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .linearFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .blackbodyResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .temperatureCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .temperatureResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .dipoleCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .dipoleResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .distortionCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .distortionFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .distortionResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .importedInterpretation,
     expectedStatuses := [.importedResult] },
   { claim := .energyReleaseCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .energyReleaseResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
                           .importedResult] },
   { claim := .calibratorDeferred,
     expectedStatuses := [.deferredCalculation] },
   { claim := .completeResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
                           .importedResult, .deferredCalculation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .fullDataReduction,
     expectedRoutes := [] },
   { route := .monopoleDetection,
     expectedRoutes := [.fullDataReduction] },
   { route := .blackbodySpectrum,
     expectedRoutes := [.monopoleDetection] },
   { route := .temperatureScale,
     expectedRoutes := [.fullDataReduction, .blackbodySpectrum] },
   { route := .dipoleAnalysis,
     expectedRoutes := [.fullDataReduction] },
   { route := .distortionLimits,
     expectedRoutes := [.blackbodySpectrum] },
   { route := .energyReleaseInterpretation,
     expectedRoutes := [.distortionLimits] },
   { route := .qualifiedScope,
     expectedRoutes := [] },
   { route := .completePaper,
     expectedRoutes := [.fullDataReduction, .monopoleDetection,
                         .blackbodySpectrum, .temperatureScale,
                         .dipoleAnalysis, .distortionLimits,
                         .energyReleaseInterpretation, .qualifiedScope] }]

inductive BoundaryId where
  | selectedBandNotExternalBlackbodyCalibration
  | namedBlackbodyFitNotPrintedEquationThree
  | namedDistortionLimitsNotPrintedEquationsFourThroughSeven
  | subFiftyPpmResidualNotExactBlackbody
  | reportedSmallResidualNotAbsentGalacticForeground
  | printedMethodValuesNotSharedFrequencyCalibration
  | confidenceLabelNotIndependentStatisticalCoverage
  | confidenceNumbersNotSystematicsQualification
  | threeMethodAssessmentNotIdenticalEstimates
  | dipoleMethodCenterNotAdoptedTemperatureInterval
  | uncorrectedDipoleNotPublishedAmplitude
  | roundedDipoleUncertaintyNotExactQuadrature
  | oneSigmaDirectionNotNinetyFivePercentInterval
  | measuredDipoleNotDopplerVelocity
  | distortionBoundsNotRedshiftEpochAssignment
  | separateDistortionBoundsNotJointFit
  | sourceEpochsNotImportedEnergyConversions
  | distortionLimitsNotEnergyReleaseInterpretation
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .selectedBandNotExternalBlackbodyCalibration =>
      PaperFidelity.Separates
        (HasPrintedBandAndSampling
          internalReferenceSubstitutedForExternalCalibration)
        (HasSourceAbsoluteCalibrationScope
          internalReferenceSubstitutedForExternalCalibration)
  | .namedBlackbodyFitNotPrintedEquationThree =>
      PaperFidelity.Separates
        (NamedBlackbodyFitAt wrongNamedCosmicSpectrumFormula)
        wrongNamedCosmicSpectrumFormula.LinearFitSourceFormulaAt
  | .namedDistortionLimitsNotPrintedEquationsFourThroughSeven =>
      PaperFidelity.Separates
        (NamedDistortionLimitAt wrongNamedCosmicSpectrumFormula)
        wrongNamedCosmicSpectrumFormula.DistortionSourceFormulaAt
  | .subFiftyPpmResidualNotExactBlackbody =>
      PaperFidelity.Separates
        (satisfiesPlanckPlusResidualEquation nonzeroSmallResidualReport ∧
          hasSubFiftyPpmResidual nonzeroSmallResidualReport)
        (isExactBlackbodyAtReportedFrequency nonzeroSmallResidualReport)
  | .reportedSmallResidualNotAbsentGalacticForeground =>
      PaperFidelity.Separates
        (HasReportedTableFourMonopoleBinAt reportedFirasTableFourBin ∧
          HasReportedSystematicTemperatureAt reportedFirasTableFourBin ∧
          HasSourceScaleSmallResidualAt reportedFirasTableFourBin)
        (¬RetainsReportedGalacticForegroundAt reportedFirasTableFourBin)
  | .printedMethodValuesNotSharedFrequencyCalibration =>
      PaperFidelity.Separates
        (HasPrintedMethodValues falselyIndependentTemperatureMethods)
        (SharesColorAndDipoleFrequencyCalibration
          falselyIndependentTemperatureMethods)
  | .confidenceLabelNotIndependentStatisticalCoverage =>
      PaperFidelity.Separates
        (HasPrintedAdoptedNumbers printedSourceTemperatureAssessment ∧
          SharesColorAndDipoleFrequencyCalibration
            printedSourceTemperatureAssessment)
        (HasIndependentStatisticalCoverage
          printedSourceTemperatureAssessment)
  | .confidenceNumbersNotSystematicsQualification =>
      PaperFidelity.Separates
        (HasPrintedAdoptedNumbers statisticallyOverclaimedTemperatureSummary)
        (HasSourceSystematicsQualification
          statisticallyOverclaimedTemperatureSummary)
  | .threeMethodAssessmentNotIdenticalEstimates =>
      PaperFidelity.Separates
        (HasSourceTemperatureAssessment printedSourceTemperatureAssessment)
        (printedSourceTemperatureAssessment.thermometryKelvin =
          printedSourceTemperatureAssessment.colorKelvin)
  | .dipoleMethodCenterNotAdoptedTemperatureInterval =>
      PaperFidelity.Separates
        (HasSourceTemperatureAssessment printedSourceTemperatureAssessment)
        (printedSourceTemperatureAssessment.adoptedKelvin -
            printedSourceTemperatureAssessment.adoptedUncertaintyKelvin ≤
          printedSourceTemperatureAssessment.dipoleKelvin)
  | .uncorrectedDipoleNotPublishedAmplitude =>
      PaperFidelity.Separates
        (HasSourceDipoleMeasurement printedSourceDipoleMeasurement)
        (printedSourceDipoleMeasurement.uncorrectedAmplitudeMillikelvin =
          printedSourceDipoleMeasurement.correctedAmplitudeMillikelvin)
  | .roundedDipoleUncertaintyNotExactQuadrature =>
      PaperFidelity.Separates
        (HasRoundedQuadratureUncertainty printedSourceDipoleMeasurement)
        (printedSourceDipoleMeasurement.reportedUncertaintyMillikelvin ^ 2 =
          printedSourceDipoleMeasurement.statisticalUncertaintyMillikelvin ^ 2 +
            printedSourceDipoleMeasurement.galacticSystematicUncertaintyMillikelvin ^ 2)
  | .oneSigmaDirectionNotNinetyFivePercentInterval =>
      PaperFidelity.Separates
        (HasPrintedDipoleAmplitudeAndDirection
          printedSourceDipoleMeasurement)
        (printedSourceDipoleMeasurement.oneSigmaDirectionUncertaintyDegrees =
          printedSourceDipoleMeasurement.ninetyFivePercentDirectionUncertaintyDegrees)
  | .measuredDipoleNotDopplerVelocity =>
      PaperFidelity.Separates
        (HasSourceDipoleMeasurement measuredDipoleWithoutDopplerConversion)
        (HasImportedDopplerSpeedInference
          measuredDipoleWithoutDopplerConversion)
  | .distortionBoundsNotRedshiftEpochAssignment =>
      PaperFidelity.Separates
        (HasSourceConfidenceBounds swappedDistortionEpochs)
        (HasSourceRedshiftEpochs swappedDistortionEpochs)
  | .separateDistortionBoundsNotJointFit =>
      PaperFidelity.Separates
        (HasSourceConfidenceBounds conflatedJointDistortionFit)
        (HasSeparatelySelectedSourceFits conflatedJointDistortionFit)
  | .sourceEpochsNotImportedEnergyConversions =>
      PaperFidelity.Separates
        (HasSourceDistortionMeasurement distortionEpochsWithoutEnergyConversion)
        (HasImportedEpochDependentEnergyConversions
          distortionEpochsWithoutEnergyConversion)
  | .distortionLimitsNotEnergyReleaseInterpretation =>
      PaperFidelity.Separates
        (HasReportedNinetyFivePercentDistortionLimitsAt
          distortionLimitsWithoutImportedEnergyRelease)
        (RealizesImportedWrightEnergyReleaseAt
          distortionLimitsWithoutImportedEnergyRelease)

set_option maxRecDepth 450000 in
set_option maxHeartbeats 250000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | selectedBandNotExternalBlackbodyCalibration =>
      exact selected_band_does_not_make_internal_reference_an_absolute_calibrator
  | namedBlackbodyFitNotPrintedEquationThree =>
      exact named_blackbody_fit_does_not_supply_equation_three
  | namedDistortionLimitsNotPrintedEquationsFourThroughSeven =>
      exact named_distortion_limit_does_not_supply_equations_four_through_seven
  | subFiftyPpmResidualNotExactBlackbody =>
      have witness := sub_fifty_ppm_residual_does_not_supply_exact_blackbody_equality
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | reportedSmallResidualNotAbsentGalacticForeground =>
      have witness := small_blackbody_residual_does_not_remove_galactic_qualification
      refine ⟨⟨witness.1, witness.2.1, witness.2.2.1⟩, ?_⟩
      exact not_not_intro witness.2.2.2
  | printedMethodValuesNotSharedFrequencyCalibration =>
      exact method_values_do_not_establish_shared_frequency_calibration
  | confidenceLabelNotIndependentStatisticalCoverage =>
      rcases source_confidence_label_does_not_license_independent_statistics with
        ⟨numbers, sharedCalibration, notStatistical⟩
      exact ⟨⟨numbers, sharedCalibration⟩, notStatistical⟩
  | confidenceNumbersNotSystematicsQualification =>
      exact printed_confidence_numbers_do_not_establish_systematic_qualification
  | threeMethodAssessmentNotIdenticalEstimates =>
      rcases source_temperature_methods_are_distinct_and_share_calibration with
        ⟨source, thermometryDiffers, _colorDiffers⟩
      exact ⟨source, thermometryDiffers⟩
  | dipoleMethodCenterNotAdoptedTemperatureInterval =>
      refine ⟨source_temperature_methods_are_distinct_and_share_calibration.1, ?_⟩
      exact
        not_le_of_gt
          dipole_method_interval_touches_but_does_not_equal_adopted_interval.1
  | uncorrectedDipoleNotPublishedAmplitude =>
      refine ⟨source_dipole_retains_beam_correction_and_rounded_systematics.1, ?_⟩
      norm_num [printedSourceDipoleMeasurement]
  | roundedDipoleUncertaintyNotExactQuadrature =>
      exact quoted_dipole_uncertainty_is_not_an_exact_quadrature_equality
  | oneSigmaDirectionNotNinetyFivePercentInterval =>
      refine
        ⟨source_dipole_retains_beam_correction_and_rounded_systematics.1.1, ?_⟩
      exact one_sigma_dipole_direction_is_not_the_reported_confidence_interval
  | measuredDipoleNotDopplerVelocity =>
      exact measured_dipole_does_not_supply_doppler_speed_without_conversion
  | distortionBoundsNotRedshiftEpochAssignment =>
      exact source_confidence_bounds_do_not_identify_distortion_epochs
  | separateDistortionBoundsNotJointFit =>
      exact separate_confidence_bounds_do_not_license_a_joint_distortion_fit
  | sourceEpochsNotImportedEnergyConversions =>
      exact source_epoch_assignment_does_not_supply_imported_energy_conversion
  | distortionLimitsNotEnergyReleaseInterpretation =>
      exact distortion_limits_do_not_supply_energy_release_interpretation

theorem fidelity_certificate
    {T : FixsenTypes}
    (context : SemanticContext T)
    (reduction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .fullDataReduction)
    (monopole : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .monopoleDetection)
    (blackbody : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .blackbodySpectrum)
    (temperature : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .temperatureScale)
    (dipole : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .dipoleAnalysis)
    (distortion : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .distortionLimits)
    (energyRelease : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .energyReleaseInterpretation)
    (scope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedScope)
    (complete : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completePaper) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | fullDataReduction => exact reduction
  | monopoleDetection => exact monopole
  | blackbodySpectrum => exact blackbody
  | temperatureScale => exact temperature
  | dipoleAnalysis => exact dipole
  | distortionLimits => exact distortion
  | energyReleaseInterpretation => exact energyRelease
  | qualifiedScope => exact scope
  | completePaper => exact complete

end Fidelity

end PhysicsLogic.Papers.FixsenEtAl1996
