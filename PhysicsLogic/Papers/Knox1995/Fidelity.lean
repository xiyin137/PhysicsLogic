import PhysicsLogic.Papers.Knox1995.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Knox1995

All original source claims preserve inflationary scalar/tensor spectra, exact estimator and noise-free variance formulas, one-sky cosmic variance, beam and weight scope, likelihood-based forecasts, foreground removal, nuisance degeneracy, and consistency-relation resolution.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Knox1995

open PhysicsLogic.Logic

namespace Fidelity

open CMBInferenceFramework.Countermodels

def powerLawDescriptionDependencySteps : List StepId :=
  [.derivePowerLawDescription, .stateObservableSetup, .stateSpectrumCalculation]

def ensembleDistinctionDependencySteps : List StepId :=
  [.deriveEnsembleDistinction, .stateObservableSetup, .stateSpectrumCalculation]

def estimatorDistributionDependencySteps : List StepId :=
  [.deriveEstimatorDistribution, .stateSkySetup, .stateVarianceCalculation]

def residualVarianceDependencySteps : List StepId :=
  [.deriveResidualVariance, .stateSkySetup, .stateVarianceCalculation]

def estimatorFormulaDependencySteps : List StepId :=
  [.retainEstimatorFormulaPackage, .stateSkySetup, .stateVarianceCalculation]

def cosmicVarianceDependencySteps : List StepId :=
  [.identifyCosmicVariance, .stateSkySetup, .stateVarianceCalculation]

def noExactRecoveryDependencySteps : List StepId :=
  [.excludeExactRecovery, .stateSkySetup, .stateVarianceCalculation]

def allMultipolePrecisionDependencySteps : List StepId :=
  [.deriveAllMultipolePrecision, .stateResolutionSetup, .stateResolutionCalculation]

def highMultipolePrecisionDependencySteps : List StepId :=
  [.deriveHighMultipolePrecision, .stateResolutionSetup, .stateResolutionCalculation]

def beamSynthesisDependencySteps : List StepId :=
  [.deriveBeamSynthesis, .stateResolutionSetup, .stateResolutionCalculation]

def foregroundScopeDependencySteps : List StepId :=
  [.retainForegroundScope, .stateResolutionSetup, .stateResolutionCalculation]

def statisticalPrecisionDependencySteps : List StepId :=
  [.deriveStatisticalPrecision, .stateLikelihoodSetup, .stateLikelihoodCalculation]

def pivotDecorrelationDependencySteps : List StepId :=
  [.derivePivotDecorrelation, .stateLikelihoodSetup, .stateLikelihoodCalculation]

def lowestOrderRelationDependencySteps : List StepId :=
  [.retainLowestOrderRelation, .stateConsistencySetup]

def limitedLeverArmDependencySteps : List StepId :=
  [.deriveLimitedLeverArm, .stateConsistencySetup, .stateConsistencyCalculation]

def noZeroTiltDistinctionDependencySteps : List StepId :=
  [.deriveNoZeroTiltDistinction, .stateConsistencySetup, .stateConsistencyCalculation]

def falsificationRequirementDependencySteps : List StepId :=
  [.deriveFalsificationRequirement, .stateConsistencySetup, .stateConsistencyCalculation]

def responseDifferenceDependencySteps : List StepId :=
  [.deriveResponseDifference, .stateCorrectionSetup]

def correctionFactorsDependencySteps : List StepId :=
  [.deriveCorrectionFactors, .stateCorrectionSetup, .stateCorrectionCalculation]

def correctedRelationDependencySteps : List StepId :=
  [.deriveCorrectedRelation, .stateCorrectionSetup, .stateCorrectionCalculation]

def tiltConfusionDependencySteps : List StepId :=
  [.deriveTiltConfusion, .stateConfusionSetup, .stateConfusionCalculation]

def ratioConfusionDependencySteps : List StepId :=
  [.deriveRatioConfusion, .stateConfusionSetup, .stateConfusionCalculation]

def conditionalCapabilityDependencySteps : List StepId :=
  [.deriveConditionalCapability, .deriveStatisticalPrecision, .stateLikelihoodSetup,
   .stateLikelihoodCalculation, .stateConfusionSetup, .stateConfusionCalculation]

def degeneracyOutlookDependencySteps : List StepId :=
  [.retainDegeneracyOutlook, .stateConfusionSetup, .stateConfusionCalculation]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .observableSetup, expectedSteps := [.stateObservableSetup] },
   { claim := .spectrumCalculation, expectedSteps := [.stateSpectrumCalculation] },
   { claim := .powerLawDescription, expectedSteps := powerLawDescriptionDependencySteps },
   { claim := .ensembleDistinction, expectedSteps := ensembleDistinctionDependencySteps },
   { claim := .skySetup, expectedSteps := [.stateSkySetup] },
   { claim := .varianceCalculation, expectedSteps := [.stateVarianceCalculation] },
   { claim := .estimatorDistribution, expectedSteps := estimatorDistributionDependencySteps },
   { claim := .residualVariance, expectedSteps := residualVarianceDependencySteps },
   { claim := .estimatorFormula, expectedSteps := estimatorFormulaDependencySteps },
   { claim := .cosmicVariance, expectedSteps := cosmicVarianceDependencySteps },
   { claim := .noExactRecovery, expectedSteps := noExactRecoveryDependencySteps },
   { claim := .resolutionSetup, expectedSteps := [.stateResolutionSetup] },
   { claim := .resolutionCalculation, expectedSteps := [.stateResolutionCalculation] },
   { claim := .allMultipolePrecision, expectedSteps := allMultipolePrecisionDependencySteps },
   { claim := .highMultipolePrecision, expectedSteps := highMultipolePrecisionDependencySteps },
   { claim := .beamSynthesis, expectedSteps := beamSynthesisDependencySteps },
   { claim := .foregroundScope, expectedSteps := foregroundScopeDependencySteps },
   { claim := .likelihoodSetup, expectedSteps := [.stateLikelihoodSetup] },
   { claim := .likelihoodCalculation, expectedSteps := [.stateLikelihoodCalculation] },
   { claim := .statisticalPrecision, expectedSteps := statisticalPrecisionDependencySteps },
   { claim := .pivotDecorrelation, expectedSteps := pivotDecorrelationDependencySteps },
   { claim := .consistencySetup, expectedSteps := [.stateConsistencySetup] },
   { claim := .consistencyCalculation, expectedSteps := [.stateConsistencyCalculation] },
   { claim := .lowestOrderRelation, expectedSteps := lowestOrderRelationDependencySteps },
   { claim := .limitedLeverArm, expectedSteps := limitedLeverArmDependencySteps },
   { claim := .noZeroTiltDistinction, expectedSteps := noZeroTiltDistinctionDependencySteps },
   { claim := .falsificationRequirement, expectedSteps := falsificationRequirementDependencySteps },
   { claim := .correctionSetup, expectedSteps := [.stateCorrectionSetup] },
   { claim := .correctionCalculation, expectedSteps := [.stateCorrectionCalculation] },
   { claim := .responseDifference, expectedSteps := responseDifferenceDependencySteps },
   { claim := .correctionFactors, expectedSteps := correctionFactorsDependencySteps },
   { claim := .correctedRelation, expectedSteps := correctedRelationDependencySteps },
   { claim := .confusionSetup, expectedSteps := [.stateConfusionSetup] },
   { claim := .confusionCalculation, expectedSteps := [.stateConfusionCalculation] },
   { claim := .tiltConfusion, expectedSteps := tiltConfusionDependencySteps },
   { claim := .ratioConfusion, expectedSteps := ratioConfusionDependencySteps },
   { claim := .conditionalCapability, expectedSteps := conditionalCapabilityDependencySteps },
   { claim := .degeneracyOutlook, expectedSteps := degeneracyOutlookDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .observableSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .spectrumCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .powerLawDescription,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .ensembleDistinction,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .skySetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .varianceCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .estimatorDistribution,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .residualVariance,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .estimatorFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .cosmicVariance,
     expectedStatuses := [.definition, .physicalPrinciple, .deferredCalculation] },
   { claim := .noExactRecovery,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .deferredCalculation] },
   { claim := .resolutionSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .resolutionCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .allMultipolePrecision,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .highMultipolePrecision,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .beamSynthesis,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .foregroundScope,
     expectedStatuses := [.controlledApproximation, .physicalPrinciple, .deferredCalculation] },
   { claim := .likelihoodSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .likelihoodCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .statisticalPrecision,
     expectedStatuses := [.controlledApproximation, .deferredCalculation] },
   { claim := .pivotDecorrelation,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .deferredCalculation] },
   { claim := .consistencySetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .consistencyCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .lowestOrderRelation,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .limitedLeverArm,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .noZeroTiltDistinction,
     expectedStatuses := [.controlledApproximation, .physicalPrinciple, .deferredCalculation] },
   { claim := .falsificationRequirement,
     expectedStatuses := [.interpretiveInference, .physicalPrinciple, .deferredCalculation] },
   { claim := .correctionSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .correctionCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .responseDifference,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .correctionFactors,
     expectedStatuses := [.deferredCalculation, .physicalPrinciple] },
   { claim := .correctedRelation,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .confusionSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .confusionCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .tiltConfusion,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .deferredCalculation] },
   { claim := .ratioConfusion,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .deferredCalculation] },
   { claim := .conditionalCapability,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .deferredCalculation] },
   { claim := .degeneracyOutlook,
     expectedStatuses := [.authorExpectation, .controlledApproximation, .deferredCalculation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .spectraAndObservables, expectedRoutes := [] },
   { route := .cosmicVariance, expectedRoutes := [] },
   { route := .experimentDesign, expectedRoutes := [] },
   { route := .likelihoodRecovery, expectedRoutes := [] },
   { route := .consistencyTest, expectedRoutes := [] },
   { route := .cosmologicalCorrection, expectedRoutes := [] },
   { route := .confusionAndScope, expectedRoutes := [.likelihoodRecovery] }]

inductive BoundaryId where
  | namedEstimatorNotPrintedVariancePackage
  | noiseFreeSkiesNotExactEnsembleRecovery
  | unbiasedEnsembleTargetNotExactSingleSky
  | conditionalPrecisionNotNuisanceControl
  | inflationaryConsistencyNotExperimentalResolution
  | fiveQuadrupoleModesNotZeroCosmicVariance
  | finiteDetectorWeightNotZeroNoiseLimit
  | partialSkyNotFullSkyEstimator
  | fullSkyCoverageNotPrintedModeCount
  | equalAngularPowerNotHigherMomentAgreement
  | fixedDetectorWeightNotEqualPixelNoise
  | fixedDetectorWeightNotEqualBeamPrecision
  | narrowerBeamNotCalculatedPrecisionImprovement
  | positiveLikelihoodNotChiSquareModeCount
  | correctModeCountNotPrintedLikelihoodVariable
  | scalarForegroundDegradationNotUncorrelatedPixels
  | simplifiedForegroundCovarianceNotActualCovariance
  | namedCorrectionFactorsNotSquaredQuadrupoleRatios
  | correctedConsistencyNotUncorrectedConsistency
  | printedBaryonResponseNotSubdominantNuisance
  | calibratedNoiseSubtractionNotNonnegativeEstimator
  | positiveSignalPowerNotNonnegativeLikelihoodArgument
  | generalLikelihoodNotQuadrupoleOnly
  | fullSkyHarmonicsNotQuadrupoleOnly
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedEstimatorNotPrintedVariancePackage =>
      PaperFidelity.Separates
        (EstimatorVarianceFormulaReadout.Countermodels.NamedEstimatorVarianceOutputAt EstimatorVarianceFormulaReadout.Countermodels.wrongNamedEstimatorVarianceReadout)
        (EstimatorVarianceFormulaReadout.Countermodels.wrongNamedEstimatorVarianceReadout.SourceFormulaAt)
  | .noiseFreeSkiesNotExactEnsembleRecovery =>
      PaperFidelity.Separates
        (noiseFreeDistinctSkyEstimates.NoiseFreePossibleSkies)
        (noiseFreeDistinctSkyEstimates.ExactRecoveryOnBothSkies)
  | .unbiasedEnsembleTargetNotExactSingleSky =>
      PaperFidelity.Separates
        (noiseFreeDistinctSkyEstimates.UnbiasedEnsembleTarget)
        (noiseFreeDistinctSkyEstimates.ExactRecoveryOnBothSkies)
  | .conditionalPrecisionNotNuisanceControl =>
      PaperFidelity.Separates
        (nuisanceDominatedForecast.PositiveConditionalPrecision)
        (nuisanceDominatedForecast.NuisanceSubdominant)
  | .inflationaryConsistencyNotExperimentalResolution =>
      PaperFidelity.Separates
        (lowestOrderConsistencyRelation (1 : Real) (-(1 / 7)))
        (ExperimentDistinguishes (-(1 / 7)) 0 1)
  | .fiveQuadrupoleModesNotZeroCosmicVariance =>
      PaperFidelity.Separates
        (physicalFullSkyQuadrupole.independentModeCountValue = 5)
        QuadrupoleHasNoCosmicVariance
  | .finiteDetectorWeightNotZeroNoiseLimit =>
      PaperFidelity.Separates
        (0 < EstimatorVarianceFormulaReadout.physicalQuadrupoleVarianceReadout.weightPerSolidAngleValue)
        FiniteDetectorVarianceEqualsNoiseFreeVariance
  | .partialSkyNotFullSkyEstimator =>
      PaperFidelity.Separates
        (0 < partialSkyQuadrupole.angularPowerValue ∧
          partialSkyQuadrupole.independentModeCountValue = 5)
        partialSkyQuadrupole.AppliesFullSkyEstimator
  | .fullSkyCoverageNotPrintedModeCount =>
      PaperFidelity.Separates
        (wrongQuadrupoleModeCount.fullSkyCoverageFractionValue = 1)
        wrongQuadrupoleModeCount.AppliesFullSkyEstimator
  | .equalAngularPowerNotHigherMomentAgreement =>
      PaperFidelity.Separates
        (unitAmplitudeModeDistribution.HasNormalizedCenteredMoments ∧
          rareLargeAmplitudeModeDistribution.HasNormalizedCenteredMoments ∧
            unitAmplitudeModeDistribution.secondMomentValue =
              rareLargeAmplitudeModeDistribution.secondMomentValue)
        (unitAmplitudeModeDistribution.fourthMomentValue =
          rareLargeAmplitudeModeDistribution.fourthMomentValue)
  | .fixedDetectorWeightNotEqualPixelNoise =>
      PaperFidelity.Separates
        (finePixelDetector.weightPerSolidAngleValue =
          coarsePixelDetector.weightPerSolidAngleValue)
        (EqualPixelNoise finePixelDetector coarsePixelDetector)
  | .fixedDetectorWeightNotEqualBeamPrecision =>
      PaperFidelity.Separates
        (physicalFixedWeightBeamComparison
          |>.RetainsPrintedFixedWeightBeamComparison)
        (physicalFixedWeightBeamComparison.narrowerVarianceValue =
          physicalFixedWeightBeamComparison.widerVarianceValue)
  | .narrowerBeamNotCalculatedPrecisionImprovement =>
      PaperFidelity.Separates
        (BeamIsNarrower narrowBeamWithoutVarianceCalculation)
        (BeamVarianceIsStrictlyImproved narrowBeamWithoutVarianceCalculation)
  | .positiveLikelihoodNotChiSquareModeCount =>
      PaperFidelity.Separates
        (PositiveLikelihoodSetup wrongLikelihoodDegreeCount)
        wrongLikelihoodDegreeCount.RetainsPrintedQuadrupoleLikelihood
  | .correctModeCountNotPrintedLikelihoodVariable =>
      PaperFidelity.Separates
        (wrongLikelihoodVariable.degreeOfFreedomValue = 5)
        wrongLikelihoodVariable.RetainsPrintedQuadrupoleLikelihood
  | .scalarForegroundDegradationNotUncorrelatedPixels =>
      PaperFidelity.Separates
        (ScalarForegroundNoiseDegraded correlatedForegroundCleaning)
        correlatedForegroundCleaning.ForegroundPixelsAreUncorrelated
  | .simplifiedForegroundCovarianceNotActualCovariance =>
      PaperFidelity.Separates
        (SimplifiedForegroundCovarianceIsZero correlatedForegroundCleaning)
        correlatedForegroundCleaning.ForegroundPixelsAreUncorrelated
  | .namedCorrectionFactorsNotSquaredQuadrupoleRatios =>
      PaperFidelity.Separates
        (NamedDistinctCorrectionFactors namedCorrectionsWithoutSquaredRatios)
        namedCorrectionsWithoutSquaredRatios.RetainsPrintedScalarTensorCorrections
  | .correctedConsistencyNotUncorrectedConsistency =>
      PaperFidelity.Separates
        lambdaCorrectedQuadrupoles.RetainsPrintedScalarTensorCorrections
        lambdaCorrectedQuadrupoles.UncorrectedConsistencyRelation
  | .printedBaryonResponseNotSubdominantNuisance =>
      PaperFidelity.Separates
        tenPercentBaryonUncertainty.RetainsPrintedBaryonResponseEquations
        tenPercentBaryonUncertainty.BothNuisanceShiftsAreSubdominant
  | .calibratedNoiseSubtractionNotNonnegativeEstimator =>
      PaperFidelity.Separates CalibratedSignalNoiseField EveryCalibratedEstimateIsNonnegative
  | .positiveSignalPowerNotNonnegativeLikelihoodArgument =>
      PaperFidelity.Separates negativeOctupoleLikelihood.RetainsPrintedEstimatorLikelihood
        (0 ≤ negativeOctupoleLikelihood.estimatedAngularPowerValue)
  | .generalLikelihoodNotQuadrupoleOnly =>
      PaperFidelity.Separates negativeOctupoleLikelihood.RetainsPrintedEstimatorLikelihood
        (negativeOctupoleLikelihood.degreeOfFreedomValue = 5)
  | .fullSkyHarmonicsNotQuadrupoleOnly =>
      PaperFidelity.Separates physicalFullSkyOctupole.RetainsPrintedFullSkyHarmonicSampling
        (physicalFullSkyOctupole.independentModeCountValue = 5)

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
  | namedEstimatorNotPrintedVariancePackage =>
      exact EstimatorVarianceFormulaReadout.Countermodels.named_estimator_output_does_not_supply_printed_formula_package
  | noiseFreeSkiesNotExactEnsembleRecovery =>
      have witness := noise_free_skies_need_not_identify_ensemble_target
      exact ⟨witness.1, witness.2.2.2⟩
  | unbiasedEnsembleTargetNotExactSingleSky =>
      have witness := noise_free_skies_need_not_identify_ensemble_target
      exact ⟨witness.2.1, witness.2.2.2⟩
  | conditionalPrecisionNotNuisanceControl =>
      have witness := statistical_precision_does_not_exclude_nuisance_dominance
      exact ⟨witness.1, witness.2.2.2⟩
  | inflationaryConsistencyNotExperimentalResolution =>
      exact a_consistency_relation_does_not_make_it_distinguishable
  | fiveQuadrupoleModesNotZeroCosmicVariance =>
      exact five_exactly_measured_full_sky_modes_do_not_remove_cosmic_variance
  | finiteDetectorWeightNotZeroNoiseLimit =>
      exact finite_detector_weight_does_not_realize_the_zero_noise_limit
  | partialSkyNotFullSkyEstimator =>
      have witness :=
        partial_sky_power_does_not_supply_full_sky_cosmic_variance_domain
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | fullSkyCoverageNotPrintedModeCount =>
      exact full_sky_coverage_does_not_supply_the_printed_mode_count
  | equalAngularPowerNotHigherMomentAgreement =>
      have witness :=
        identical_angular_power_without_gaussianity_does_not_fix_higher_moments
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1⟩, witness.2.2.2⟩
  | fixedDetectorWeightNotEqualPixelNoise =>
      exact fixed_detector_weight_does_not_mean_equal_pixel_noise
  | fixedDetectorWeightNotEqualBeamPrecision =>
      exact
        ⟨original_fixed_weight_beams_realize_both_variance_equations,
          equal_detector_weight_does_not_make_distinct_beams_equally_precise.2⟩
  | narrowerBeamNotCalculatedPrecisionImprovement =>
      exact
        a_narrower_beam_without_variance_calculation_does_not_improve_precision
  | positiveLikelihoodNotChiSquareModeCount =>
      exact
        a_named_positive_likelihood_does_not_supply_its_chi_square_mode_count
  | correctModeCountNotPrintedLikelihoodVariable =>
      exact
        a_correct_mode_count_does_not_supply_the_printed_likelihood_variable
  | scalarForegroundDegradationNotUncorrelatedPixels =>
      exact scalar_foreground_degradation_does_not_remove_pixel_correlations
  | simplifiedForegroundCovarianceNotActualCovariance =>
      exact
        a_zero_simplified_foreground_covariance_does_not_describe_actual_noise
  | namedCorrectionFactorsNotSquaredQuadrupoleRatios =>
      exact named_scalar_tensor_factors_do_not_supply_squared_quadrupole_ratios
  | correctedConsistencyNotUncorrectedConsistency =>
      exact corrected_inflationary_relation_does_not_imply_uncorrected_relation
  | printedBaryonResponseNotSubdominantNuisance =>
      have witness :=
        original_baryon_response_exceeds_both_conditional_forecast_errors
      exact ⟨witness.1, witness.2.2.2⟩
  | calibratedNoiseSubtractionNotNonnegativeEstimator =>
      exact actual_noise_mean_subtraction_does_not_preserve_pointwise_nonnegativity
  | positiveSignalPowerNotNonnegativeLikelihoodArgument =>
      have witness := general_estimator_likelihood_allows_negative_nonquadrupole_estimates
      exact ⟨witness.1, not_le_of_gt witness.2.1⟩
  | generalLikelihoodNotQuadrupoleOnly =>
      have witness := general_estimator_likelihood_allows_negative_nonquadrupole_estimates
      exact ⟨witness.1, witness.2.2⟩
  | fullSkyHarmonicsNotQuadrupoleOnly =>
      exact printed_full_sky_harmonic_sampling_is_not_restricted_to_the_quadrupole

theorem fidelity_certificate
    {T : CMBTypes}
    (context : SemanticContext T)
    (spectraAndObservables : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .spectraAndObservables)
    (cosmicVariance : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .cosmicVariance)
    (experimentDesign : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .experimentDesign)
    (likelihoodRecovery : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .likelihoodRecovery)
    (consistencyTest : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .consistencyTest)
    (cosmologicalCorrection : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .cosmologicalCorrection)
    (confusionAndScope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .confusionAndScope)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | spectraAndObservables => exact spectraAndObservables
  | cosmicVariance => exact cosmicVariance
  | experimentDesign => exact experimentDesign
  | likelihoodRecovery => exact likelihoodRecovery
  | consistencyTest => exact consistencyTest
  | cosmologicalCorrection => exact cosmologicalCorrection
  | confusionAndScope => exact confusionAndScope

end Fidelity

end PhysicsLogic.Papers.Knox1995
