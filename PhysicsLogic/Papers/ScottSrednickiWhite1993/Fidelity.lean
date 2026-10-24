import PhysicsLogic.Papers.ScottSrednickiWhite1993.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for ScottSrednickiWhite1993

Gaussian primordial moments, ensemble-versus-realization distinctions, explicit equations (3)-(6), finite-area inverse variance, idealized independent patches, experiment-specific line scans, and qualified interpretation remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.ScottSrednickiWhite1993

open PhysicsLogic.Logic

namespace Fidelity

open SampleVarianceFramework.Countermodels

def ensembleDistinctionDependencySteps : List StepId :=
  [.deriveEnsembleDistinction, .stateRealizationSetup]

def sampleVarianceDependencySteps : List StepId :=
  [.deriveSampleVariance, .stateRealizationSetup, .stateGaussianAssumption,
   .supplyGaussianMomentCalculation, .statePrecisionIndependence]

def sharedVarianceDependencySteps : List StepId :=
  [.realizeSharedSamplingVariance, .stateRealizationSetup, .stateGaussianAssumption,
   .supplyGaussianMomentCalculation]

def noExactRecoveryDependencySteps : List StepId :=
  [.excludeExactRecovery, .realizeSharedSamplingVariance, .stateRealizationSetup,
   .stateGaussianAssumption, .supplyGaussianMomentCalculation]

def areaSetupDependencySteps : List StepId :=
  [.deriveFiniteAreaSetup, .deriveSampleVariance, .stateRealizationSetup,
   .stateGaussianAssumption, .supplyGaussianMomentCalculation, .statePrecisionIndependence,
   .stateFiniteAreaConditions]

def areaScalingDependencySteps : List StepId :=
  [.deriveInverseAreaEnhancement, .deriveFiniteAreaSetup, .deriveSampleVariance,
   .stateRealizationSetup, .stateGaussianAssumption, .supplyGaussianMomentCalculation,
   .statePrecisionIndependence, .stateFiniteAreaConditions, .supplyFiniteAreaCalculation]

def patchRequirementDependencySteps : List StepId :=
  [.derivePatchCoverageRequirement, .deriveSampleVariance, .stateRealizationSetup,
   .stateGaussianAssumption, .supplyGaussianMomentCalculation, .statePrecisionIndependence,
   .stateIndependentPatchSetup, .supplyIndependentPatchCalculation]

def experimentErrorsDependencySteps : List StepId :=
  [.deriveExperimentUncertainty, .deriveInverseAreaEnhancement, .deriveFiniteAreaSetup,
   .deriveSampleVariance, .stateRealizationSetup, .stateGaussianAssumption,
   .supplyGaussianMomentCalculation, .statePrecisionIndependence, .stateFiniteAreaConditions,
   .supplyFiniteAreaCalculation, .stateLinearScanSetup, .supplyLinearScanCalculation]

def finalConclusionDependencySteps : List StepId :=
  [.deriveQualifiedConclusion, .deriveExperimentUncertainty, .deriveInverseAreaEnhancement,
   .deriveFiniteAreaSetup, .deriveSampleVariance, .stateRealizationSetup,
   .stateGaussianAssumption, .supplyGaussianMomentCalculation, .statePrecisionIndependence,
   .stateFiniteAreaConditions, .supplyFiniteAreaCalculation, .stateLinearScanSetup,
   .supplyLinearScanCalculation, .stateInterpretationAssessment]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .realizationSetup, expectedSteps := [.stateRealizationSetup] },
   { claim := .ensembleDistinction, expectedSteps := ensembleDistinctionDependencySteps },
   { claim := .gaussianInput, expectedSteps := [.stateGaussianAssumption] },
   { claim := .momentCalculation, expectedSteps := [.supplyGaussianMomentCalculation] },
   { claim := .precisionIndependence, expectedSteps := [.statePrecisionIndependence] },
   { claim := .sampleVariance, expectedSteps := sampleVarianceDependencySteps },
   { claim := .sharedVariance, expectedSteps := sharedVarianceDependencySteps },
   { claim := .noExactRecovery, expectedSteps := noExactRecoveryDependencySteps },
   { claim := .areaConditions, expectedSteps := [.stateFiniteAreaConditions] },
   { claim := .areaSetup, expectedSteps := areaSetupDependencySteps },
   { claim := .areaCalculation, expectedSteps := [.supplyFiniteAreaCalculation] },
   { claim := .areaScaling, expectedSteps := areaScalingDependencySteps },
   { claim := .patchSetup, expectedSteps := [.stateIndependentPatchSetup] },
   { claim := .patchCalculation, expectedSteps := [.supplyIndependentPatchCalculation] },
   { claim := .patchRequirement, expectedSteps := patchRequirementDependencySteps },
   { claim := .scanSetup, expectedSteps := [.stateLinearScanSetup] },
   { claim := .scanCalculation, expectedSteps := [.supplyLinearScanCalculation] },
   { claim := .experimentErrors, expectedSteps := experimentErrorsDependencySteps },
   { claim := .assessment, expectedSteps := [.stateInterpretationAssessment] },
   { claim := .finalConclusion, expectedSteps := finalConclusionDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .realizationSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .ensembleDistinction,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .gaussianInput,
     expectedStatuses := [.controlledApproximation] },
   { claim := .momentCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .precisionIndependence,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .sampleVariance,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation, .deferredCalculation] },
   { claim := .sharedVariance,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation, .deferredCalculation] },
   { claim := .noExactRecovery,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation, .deferredCalculation] },
   { claim := .areaConditions,
     expectedStatuses := [.controlledApproximation] },
   { claim := .areaSetup,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation, .deferredCalculation] },
   { claim := .areaCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .areaScaling,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation, .deferredCalculation] },
   { claim := .patchSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .patchCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .patchRequirement,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation, .deferredCalculation] },
   { claim := .scanSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .scanCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .experimentErrors,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation, .deferredCalculation] },
   { claim := .assessment,
     expectedStatuses := [.interpretiveInference] },
   { claim := .finalConclusion,
     expectedStatuses := [.authorExpectation, .paperDerivation, .physicalPrinciple, .controlledApproximation, .deferredCalculation, .interpretiveInference] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .ensembleAndRealization, expectedRoutes := [] },
   { route := .gaussianMoments, expectedRoutes := [.ensembleAndRealization] },
   { route := .finiteAreaScaling, expectedRoutes := [.gaussianMoments] },
   { route := .independentPatches, expectedRoutes := [.gaussianMoments] },
   { route := .linearScans, expectedRoutes := [.finiteAreaScaling] },
   { route := .interpretationAndScope, expectedRoutes := [.linearScans] }]

inductive BoundaryId where
  | noiseFreeEnsembleTargetNotSingleSkyRecovery
  | namedGaussianMomentsNotEquationsThreeThroughSix
  | positiveVarianceNotInverseAreaFormula
  | linearScanNotModelIndependentUncertainty
  | convolvedGaussianNotDistinctUnconvolvedCorrelation
  | exactCircularIntegralNotLargeAreaApproximation
  | oneMeasurementLimitNotLargeAreaLimit
  | finitePatchVarianceNotFullSkyCosmicVariance
  | squaredTemperatureErrorNotAmplitudeError
  | linearizedAmplitudeConversionNotExactFiniteSquareRoot
  | nineSP91StripsNotOneScanStrip
  | distinctExperimentsNotOneCorrelationAngle
  | galacticCutNotUnchangedFullSkyError
  | centeredNonzeroFieldNotGaussianSampleVariance
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .noiseFreeEnsembleTargetNotSingleSkyRecovery =>
      PaperFidelity.Separates
        ((ensemblePredictionWithoutRealizedValue.NoiseFreePossibleEstimates ∧ ensemblePredictionWithoutRealizedValue.UnbiasedEnsembleTarget))
        (ensemblePredictionWithoutRealizedValue.ExactRecoveryOnBothSkies)
  | .namedGaussianMomentsNotEquationsThreeThroughSix =>
      PaperFidelity.Separates
        (hasNamedGaussianMomentCalculation wrongNamedGaussianMomentCalculation)
        (retainsReducedEquationsThreeThroughSix wrongNamedGaussianMomentCalculation)
  | .positiveVarianceNotInverseAreaFormula =>
      PaperFidelity.Separates
        ((positiveVarianceWithoutInverseAreaScaling.LargeAreaDomain ∧ 0 < positiveVarianceWithoutInverseAreaScaling.sampleVarianceValue))
        (positiveVarianceWithoutInverseAreaScaling.EquationNineLargeAreaVariance)
  | .linearScanNotModelIndependentUncertainty =>
      PaperFidelity.Separates
        ((correlationDependentLinearScan.LargeScanDomain ∧ correlationDependentLinearScan.LeadingEquationTenValues))
        (correlationDependentLinearScan.ModelIndependentUncertainty)
  | .convolvedGaussianNotDistinctUnconvolvedCorrelation =>
      PaperFidelity.Separates
        (gaussianCorrelationWithoutBeamDistinction
          |>.EquationSevenConvolvedCorrelationAt)
        (gaussianCorrelationWithoutBeamDistinction
          |>.BeamConvolutionChangesCorrelationAt)
  | .exactCircularIntegralNotLargeAreaApproximation =>
      PaperFidelity.Separates
        (CircularGaussianVarianceFormulaReadout.originalCircularVarianceReadout
          |>.SourceFormulaAt)
        (ExactCircularIntegralEqualsLargeAreaApproximationAt
          CircularGaussianVarianceFormulaReadout.originalCircularVarianceReadout)
  | .oneMeasurementLimitNotLargeAreaLimit =>
      PaperFidelity.Separates
        (CircularGaussianVarianceFormulaReadout.originalCircularVarianceReadout
          |>.EquationNineLimitsAt)
        (OneMeasurementAndLargeAreaLimitsAgreeAt
          CircularGaussianVarianceFormulaReadout.originalCircularVarianceReadout)
  | .finitePatchVarianceNotFullSkyCosmicVariance =>
      PaperFidelity.Separates
        (CircularGaussianVarianceFormulaReadout.originalCircularVarianceReadout
          |>.SourceFormulaAt)
        (SelectedPatchEqualsFullSkyCosmicVarianceAt
          CircularGaussianVarianceFormulaReadout.originalCircularVarianceReadout)
  | .squaredTemperatureErrorNotAmplitudeError =>
      PaperFidelity.Separates
        (HistoricalScanExperimentReadout.originalHistoricalScanExperimentReadout
          |>.MAXSourceValuesAt)
        (SquaredAndAmplitudeUncertaintiesAgreeAt
          HistoricalScanExperimentReadout.originalHistoricalScanExperimentReadout)
  | .linearizedAmplitudeConversionNotExactFiniteSquareRoot =>
      PaperFidelity.Separates
        (HistoricalScanExperimentReadout.originalHistoricalScanExperimentReadout
          |>.MAXSourceValuesAt)
        (ExactAmplitudeShiftForSquaredIncreaseAt
          (HistoricalScanExperimentReadout.originalHistoricalScanExperimentReadout
            |>.maxSquaredTemperatureRelativeUncertainty)
          (HistoricalScanExperimentReadout.originalHistoricalScanExperimentReadout
            |>.maxLinearizedTemperatureAmplitudeUncertainty))
  | .nineSP91StripsNotOneScanStrip =>
      PaperFidelity.Separates
        (HistoricalScanExperimentReadout.originalHistoricalScanExperimentReadout
          |>.SP91SourceValuesAt)
        (SP91ScanEqualsOneStripAt
          HistoricalScanExperimentReadout.originalHistoricalScanExperimentReadout)
  | .distinctExperimentsNotOneCorrelationAngle =>
      PaperFidelity.Separates
        (HistoricalScanExperimentReadout.originalHistoricalScanExperimentReadout
          |>.SourceValuesAt)
        (MAXAndSP91ShareCorrelationAngleAt
          HistoricalScanExperimentReadout.originalHistoricalScanExperimentReadout)
  | .galacticCutNotUnchangedFullSkyError =>
      PaperFidelity.Separates
        (HistoricalScanExperimentReadout.originalHistoricalScanExperimentReadout
          |>.COBECutSourceValuesAt)
        (GalacticCutLeavesAmplitudeErrorUnchangedAt
          HistoricalScanExperimentReadout.originalHistoricalScanExperimentReadout)
  | .centeredNonzeroFieldNotGaussianSampleVariance =>
      PaperFidelity.Separates CenteredNonzeroNoiseFreeSignField SignFieldHasGaussianVariance

set_option maxRecDepth 2200000 in
set_option maxHeartbeats 2000000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | noiseFreeEnsembleTargetNotSingleSkyRecovery =>
      have witness := ensemble_target_does_not_identify_each_possible_sky_estimate
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2.2⟩
  | namedGaussianMomentsNotEquationsThreeThroughSix =>
      exact named_gaussian_moment_calculation_does_not_supply_equations_three_through_six
  | positiveVarianceNotInverseAreaFormula =>
      have witness :=
        inverse_area_scaling_does_not_follow_from_positive_variance_alone
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | linearScanNotModelIndependentUncertainty =>
      have witness :=
        a_linear_scan_model_does_not_make_its_uncertainty_model_independent
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | convolvedGaussianNotDistinctUnconvolvedCorrelation =>
      exact convolved_gaussian_formula_does_not_establish_beam_distinction
  | exactCircularIntegralNotLargeAreaApproximation =>
      exact exact_circular_integral_is_not_identical_to_large_area_approximation
  | oneMeasurementLimitNotLargeAreaLimit =>
      exact one_measurement_limit_is_not_large_area_limit
  | finitePatchVarianceNotFullSkyCosmicVariance =>
      exact finite_patch_enhancement_does_not_equal_full_sky_cosmic_variance
  | squaredTemperatureErrorNotAmplitudeError =>
      exact squared_temperature_error_is_not_temperature_amplitude_error
  | linearizedAmplitudeConversionNotExactFiniteSquareRoot =>
      exact linearized_amplitude_conversion_is_not_exact_finite_square_root
  | nineSP91StripsNotOneScanStrip =>
      exact nine_sp91_strips_are_not_one_scan_strip
  | distinctExperimentsNotOneCorrelationAngle =>
      exact selected_experiments_do_not_share_one_correlation_angle
  | galacticCutNotUnchangedFullSkyError =>
      exact cobe_galactic_cut_does_not_preserve_full_sky_error
  | centeredNonzeroFieldNotGaussianSampleVariance =>
      exact centered_nonzero_noise_free_field_does_not_have_gaussian_variance

theorem fidelity_certificate
    {T : CMBTypes}
    (context : SemanticContext T)
    (ensembleAndRealization : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .ensembleAndRealization)
    (gaussianMoments : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .gaussianMoments)
    (finiteAreaScaling : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteAreaScaling)
    (independentPatches : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .independentPatches)
    (linearScans : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .linearScans)
    (interpretationAndScope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .interpretationAndScope)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | ensembleAndRealization => exact ensembleAndRealization
  | gaussianMoments => exact gaussianMoments
  | finiteAreaScaling => exact finiteAreaScaling
  | independentPatches => exact independentPatches
  | linearScans => exact linearScans
  | interpretationAndScope => exact interpretationAndScope

end Fidelity

end PhysicsLogic.Papers.ScottSrednickiWhite1993
