import PhysicsLogic.Papers.Knox1995
import PhysicsLogic.Papers.Knox1995.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Knox 1995

Every source-map atom is interpreted in paper-local CMB semantics. Each named
route has a checked realization from explicit physical assumptions,
calculations, controlled forecasts, and qualified expectations.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Knox1995

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : CMBTypes) where
  framework : CMBInferenceFramework T
  experiment : T.Experiment
  widerExperiment : T.Experiment
  likelihood : T.Likelihood
  foreground : T.ForegroundModel
  nuisance : T.CosmologicalParameter

namespace SemanticContext

variable {T : CMBTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .inflationaryObservableSetup =>
      context.framework.InflationaryObservableSetup
  | .inflationarySpectrumCalculation =>
      context.framework.InflationarySpectrumCalculation
  | .powerLawObservableDescription =>
      context.framework.PowerLawObservableDescription
  | .ensembleQuadrupoleDistinction =>
      context.framework.ensembleQuadrupoleParameter
          context.framework.scalarAmplitude ∧
        context.framework.ensembleQuadrupoleParameter
            context.framework.tensorRatio ∧
          ¬context.framework.actualSkyQuadrupoleParameter
            context.framework.scalarAmplitude

  | .singleSkyEstimatorSetup =>
      context.framework.SingleSkyEstimatorSetup context.experiment
  | .estimatorVarianceCalculation =>
      context.framework.EstimatorVarianceCalculation context.experiment
  | .unbiasedChiSquareEstimator =>
      context.framework.estimateUnbiasedIn context.experiment
          context.framework.selectedMultipole ∧
        context.framework.estimatorHasChiSquareDistributionIn
            context.experiment context.framework.selectedMultipole ∧
          context.framework.estimatorVarianceComputedIn
            context.experiment context.framework.selectedMultipole
  | .positiveNoiseFreeSamplingVariance =>
      context.framework.noiseFreeAt context.framework.observedSky
          context.framework.selectedMultipole ∧
        context.framework.positiveResidualSamplingVarianceIn
          context.experiment context.framework.selectedMultipole
  | .estimatorVarianceFormulaPackage =>
      context.framework.SelectedEstimatorVarianceFormulaPackageAt
        context.experiment
  | .cosmicVarianceConclusion =>
      context.framework.residualSamplingVarianceCalledCosmicVarianceIn
        context.experiment context.framework.selectedMultipole
  | .noExactEnsembleRecovery =>
      ¬(context.framework.selectedEnsembleSamplingContext
        |>.RecoversEnsembleTargetFromEveryRealization
          context.framework.selectedModel
          context.framework.selectedMultipole)

  | .angularResolutionSetup =>
      context.framework.AngularResolutionSetup
        context.experiment context.widerExperiment
  | .angularResolutionCalculation =>
      context.framework.AngularResolutionCalculation
        context.experiment context.widerExperiment context.foreground
  | .noWorseAtEveryMultipole =>
      ∀ multipole,
        context.framework.precisionNoWorseAt
          context.experiment context.widerExperiment multipole
  | .strictlyBetterAtHighMultipoles =>
      ∀ multipole,
        context.framework.highMultipole multipole →
          context.framework.precisionStrictlyBetterAt
            context.experiment context.widerExperiment multipole
  | .largerBeamSynthesis =>
      context.framework.largerBeamSynthesizableFrom
        context.widerExperiment context.experiment
  | .foregroundQualification =>
      context.framework.effectiveNoiseDegradedByForegrounds
          context.foreground context.experiment ∧
        ¬context.framework.realisticForegroundCorrelationsIncluded
          context.foreground

  | .likelihoodForecastSetup =>
      context.framework.LikelihoodForecastSetup
        context.experiment context.likelihood
  | .likelihoodRecoveryCalculation =>
      context.framework.LikelihoodRecoveryCalculation
        context.experiment context.likelihood
  | .scopedParameterPrecision =>
      context.framework.ScopedParameterPrecision context.experiment
  | .pivotAmplitudeDecorrelation =>
      context.framework.pivotAmplitudeUncorrelatedWithTilt
        context.experiment context.framework.pivotAmplitude
          context.framework.scalarTilt

  | .consistencyTestSetup =>
      context.framework.ConsistencyTestSetup context.experiment
  | .consistencyTestCalculation =>
      context.framework.ConsistencyTestCalculation context.experiment
  | .lowestOrderConsistencyRelation =>
      Knox1995.lowestOrderConsistencyRelation
        (context.framework.parameterValue context.framework.selectedModel
          context.framework.tensorRatio)
        (context.framework.parameterValue context.framework.selectedModel
          context.framework.tensorTilt)
  | .limitedTensorLeverArm =>
      context.framework.tensorLeverArmLimitedIn context.experiment
  | .zeroTiltNotDistinguished =>
      ¬context.framework.distinguishesFromZeroTilt
        context.experiment context.framework.selectedModel
  | .significantDeviationNeeded =>
      context.framework.significantDeviationNeededToFalsify
        context.experiment context.framework.selectedModel

  | .cosmologicalCorrectionSetup =>
      context.framework.CosmologicalConstantCorrectionSetup
  | .cosmologicalCorrectionCalculation =>
      context.framework.CosmologicalConstantCorrectionCalculation
  | .scalarTensorResponseDifference =>
      context.framework.lateIntegratedSachsWolfeAffectsScalarLowMultipoles
          context.framework.selectedModel ∧
        context.framework.tensorLowMultipolesWeaklyAffectedByCosmologicalConstant
          context.framework.selectedModel
  | .numericalCorrectionFactors =>
      context.framework.correctionFactorsNumericallyComputed
        context.framework.selectedModel
  | .correctedConsistencyRelation =>
      Knox1995.correctedConsistencyRelation
        (context.framework.parameterValue context.framework.selectedModel
          context.framework.tensorRatio)
        (context.framework.parameterValue context.framework.selectedModel
          context.framework.tensorTilt)
        (context.framework.scalarCorrectionFactor
          context.framework.selectedModel)
        (context.framework.tensorCorrectionFactor
          context.framework.selectedModel)

  | .cosmicConfusionSetup =>
      context.framework.CosmicConfusionSetup
        context.experiment context.nuisance
  | .cosmicConfusionCalculation =>
      context.framework.CosmicConfusionCalculation
        context.experiment context.nuisance
  | .nuisanceDominatesTiltPrecision =>
      context.framework.nuisanceUncertaintyDominatesStatisticalForecast
        context.nuisance context.experiment context.framework.scalarTilt
  | .nuisanceDominatesRatioPrecision =>
      context.framework.nuisanceUncertaintyDominatesStatisticalForecast
        context.nuisance context.experiment context.framework.tensorRatio
  | .conditionalSatelliteCapability =>
      context.framework.ConditionalSatelliteCapability
        context.experiment context.nuisance
  | .higherMultipolesMayLiftDegeneracy =>
      context.framework.higherMultipolesMayLiftDegeneracy
        context.experiment context.nuisance

def interpretFormula
    (context : SemanticContext T) (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context : SemanticContext T) : List (ClaimId × Prop) :=
  claims.map fun claim =>
    (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context : SemanticContext T) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

private theorem atomClaim
    (context : SemanticContext T)
    (id : ClaimId) (atom : Atom)
    (lookup : argument.claimFormula? id = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.ClaimHolds context.interpretAtom id :=
  PaperArgument.claimHolds_of_formula
    argument context.interpretAtom id (.atom atom) lookup holds

private theorem certifyPremiseFreeStep
    (context : SemanticContext T)
    (id : StepId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusion))
    (holds : argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom id conclusion
      (by decide) lookup holds

private theorem atomOfPremise
    (context : SemanticContext T)
    (premiseIds : List ClaimId)
    (premises :
      argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup :
      argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  PaperArgument.formula_eval_of_claimHolds
    argument context.interpretAtom id (.atom atom)
      formulaLookup (premises id membership)

private theorem certifyPremiseAwareStep
    (context : SemanticContext T)
    (id : StepId) (premises : List ClaimId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some (premises, conclusion))
    (rule :
      argument.ClaimsHold context.interpretAtom premises ->
        argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premises conclusion
      (by decide) lookup rule

private theorem certifyRoute
    (context : SemanticContext T)
    (id : RouteId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routedArgument.route? id = some route)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds route))
    (stepsSound :
      argument.StepsSound context.interpretAtom route.steps)
    (derivable :
      RoutedArgument.stepsDerivableFrom argument
        (routedArgument.routeDependencyClaims route) route.steps = true)
    (noReductio :
      RoutedArgument.stepsContainNoReductio argument route.steps = true)
    (outputsAvailable :
      route.outputs.all
        (RoutedArgument.claimsAfterSteps argument
          (routedArgument.routeDependencyClaims route)
            route.steps).contains = true) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom id :=
  RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom id route lookup
      (by decide) dependencies stepsSound derivable noReductio
        outputsAvailable

theorem spectra_and_observables_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.InflationaryObservableSetup)
    (calculation :
      context.framework.InflationarySpectrumCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .spectraAndObservables := by
  have setupClaim :=
    atomClaim context .observableSetup .inflationaryObservableSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .spectrumCalculation
      .inflationarySpectrumCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        spectraAndObservablesRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateObservableSetup, .stateSpectrumCalculation,
        .derivePowerLawDescription, .deriveEnsembleDistinction]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateObservableSetup
        .observableSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateSpectrumCalculation
        .spectrumCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .derivePowerLawDescription
        [.observableSetup, .spectrumCalculation]
        .powerLawDescription (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.observableSetup, .spectrumCalculation]
          premises .observableSetup .inflationaryObservableSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.observableSetup, .spectrumCalculation]
          premises .spectrumCalculation .inflationarySpectrumCalculation
            (by simp) (by rfl)
      exact atomClaim context .powerLawDescription
        .powerLawObservableDescription (by rfl)
          (context.framework
            |>.spectrum_calculation_yields_power_law_observables
              setupFromPremises calculationFromPremises).1
    · apply certifyPremiseAwareStep context .deriveEnsembleDistinction
        [.observableSetup, .spectrumCalculation]
        .ensembleDistinction (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.observableSetup, .spectrumCalculation]
          premises .observableSetup .inflationaryObservableSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.observableSetup, .spectrumCalculation]
          premises .spectrumCalculation .inflationarySpectrumCalculation
            (by simp) (by rfl)
      exact atomClaim context .ensembleDistinction
        .ensembleQuadrupoleDistinction (by rfl)
          (context.framework
            |>.spectrum_calculation_yields_power_law_observables
              setupFromPremises calculationFromPremises).2
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds spectraAndObservablesRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .spectraAndObservables
      spectraAndObservablesRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem cosmic_variance_result_retains_selected_estimator_formula_package
    (context : SemanticContext T)
    (setup :
      context.framework.SingleSkyEstimatorSetup context.experiment)
    (calculation :
      context.framework.EstimatorVarianceCalculation context.experiment) :
    context.framework.SelectedEstimatorVarianceFormulaPackageAt
      context.experiment :=
  context.framework
    |>.noise_free_cosmic_variance_retains_selected_formula_package
      context.experiment setup calculation

theorem cosmic_variance_route_is_semantically_realized
    (context : SemanticContext T)
    (setup :
      context.framework.SingleSkyEstimatorSetup context.experiment)
    (calculation :
      context.framework.EstimatorVarianceCalculation context.experiment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .cosmicVariance := by
  have setupClaim :=
    atomClaim context .skySetup .singleSkyEstimatorSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .varianceCalculation .estimatorVarianceCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        cosmicVarianceRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSkySetup, .stateVarianceCalculation,
        .deriveEstimatorDistribution, .deriveResidualVariance,
        .retainEstimatorFormulaPackage, .identifyCosmicVariance,
        .excludeExactRecovery]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSkySetup
        .skySetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateVarianceCalculation
        .varianceCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveEstimatorDistribution
        [.skySetup, .varianceCalculation]
        .estimatorDistribution (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.skySetup, .varianceCalculation]
          premises .skySetup .singleSkyEstimatorSetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.skySetup, .varianceCalculation]
          premises .varianceCalculation .estimatorVarianceCalculation
            (by simp) (by rfl)
      have raw := context.framework.harmonic_field_calculation_derives_estimator_outputs
        context.experiment setupFromPremises calculationFromPremises
      exact atomClaim context .estimatorDistribution
        .unbiasedChiSquareEstimator (by rfl)
          ⟨raw.1, raw.2.1, raw.2.2.1⟩
    · apply certifyPremiseAwareStep context .deriveResidualVariance
        [.skySetup, .varianceCalculation]
        .residualVariance (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.skySetup, .varianceCalculation]
          premises .skySetup .singleSkyEstimatorSetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.skySetup, .varianceCalculation]
          premises .varianceCalculation .estimatorVarianceCalculation
            (by simp) (by rfl)
      have conclusion :=
        context.framework.noise_free_measurement_retains_cosmic_variance
          context.experiment setupFromPremises calculationFromPremises
      exact atomClaim context .residualVariance
        .positiveNoiseFreeSamplingVariance (by rfl)
          ⟨conclusion.1.1, conclusion.1.2.1⟩
    · apply certifyPremiseAwareStep context
        .retainEstimatorFormulaPackage
        [.skySetup, .varianceCalculation] .estimatorFormula (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.skySetup, .varianceCalculation]
          premises .skySetup .singleSkyEstimatorSetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.skySetup, .varianceCalculation]
          premises .varianceCalculation .estimatorVarianceCalculation
            (by simp) (by rfl)
      exact atomClaim context .estimatorFormula
        .estimatorVarianceFormulaPackage (by rfl)
          (cosmic_variance_result_retains_selected_estimator_formula_package
            context setupFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context .identifyCosmicVariance
        [.skySetup, .varianceCalculation] .cosmicVariance (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.skySetup, .varianceCalculation]
          premises .skySetup .singleSkyEstimatorSetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.skySetup, .varianceCalculation]
          premises .varianceCalculation .estimatorVarianceCalculation
            (by simp) (by rfl)
      have conclusion :=
        context.framework.noise_free_measurement_retains_cosmic_variance
          context.experiment setupFromPremises calculationFromPremises
      exact atomClaim context .cosmicVariance .cosmicVarianceConclusion
        (by rfl) conclusion.1.2.2.1
    · apply certifyPremiseAwareStep context .excludeExactRecovery
        [.skySetup, .varianceCalculation]
        .noExactRecovery (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.skySetup, .varianceCalculation]
          premises .skySetup .singleSkyEstimatorSetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.skySetup, .varianceCalculation]
          premises .varianceCalculation .estimatorVarianceCalculation
            (by simp) (by rfl)
      have conclusion :=
        context.framework.noise_free_measurement_retains_cosmic_variance
          context.experiment setupFromPremises calculationFromPremises
      exact atomClaim context .noExactRecovery .noExactEnsembleRecovery
        (by rfl) conclusion.2
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds cosmicVarianceRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .cosmicVariance cosmicVarianceRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem experiment_design_route_is_semantically_realized
    (context : SemanticContext T)
    (setup :
      context.framework.AngularResolutionSetup
        context.experiment context.widerExperiment)
    (calculation :
      context.framework.AngularResolutionCalculation
        context.experiment context.widerExperiment context.foreground) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .experimentDesign := by
  have setupClaim :=
    atomClaim context .resolutionSetup .angularResolutionSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .resolutionCalculation .angularResolutionCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        experimentDesignRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateResolutionSetup, .stateResolutionCalculation,
        .deriveAllMultipolePrecision, .deriveHighMultipolePrecision,
        .deriveBeamSynthesis, .retainForegroundScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateResolutionSetup
        .resolutionSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateResolutionCalculation
        .resolutionCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveAllMultipolePrecision
        [.resolutionSetup, .resolutionCalculation]
        .allMultipolePrecision (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.resolutionSetup, .resolutionCalculation]
          premises .resolutionSetup .angularResolutionSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.resolutionSetup, .resolutionCalculation]
          premises .resolutionCalculation .angularResolutionCalculation
            (by simp) (by rfl)
      have result :=
        context.framework
          |>.fixed_weight_smaller_beam_improves_multipole_precision
            context.experiment context.widerExperiment context.foreground
              setupFromPremises calculationFromPremises
      exact atomClaim context .allMultipolePrecision
        .noWorseAtEveryMultipole (by rfl) result.1
    · apply certifyPremiseAwareStep context .deriveHighMultipolePrecision
        [.resolutionSetup, .resolutionCalculation]
        .highMultipolePrecision (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.resolutionSetup, .resolutionCalculation]
          premises .resolutionSetup .angularResolutionSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.resolutionSetup, .resolutionCalculation]
          premises .resolutionCalculation .angularResolutionCalculation
            (by simp) (by rfl)
      have result :=
        context.framework
          |>.fixed_weight_smaller_beam_improves_multipole_precision
            context.experiment context.widerExperiment context.foreground
              setupFromPremises calculationFromPremises
      exact atomClaim context .highMultipolePrecision
        .strictlyBetterAtHighMultipoles (by rfl) result.2.1
    · apply certifyPremiseAwareStep context .deriveBeamSynthesis
        [.resolutionSetup, .resolutionCalculation]
        .beamSynthesis (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.resolutionSetup, .resolutionCalculation]
          premises .resolutionSetup .angularResolutionSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.resolutionSetup, .resolutionCalculation]
          premises .resolutionCalculation .angularResolutionCalculation
            (by simp) (by rfl)
      have result :=
        context.framework
          |>.fixed_weight_smaller_beam_improves_multipole_precision
            context.experiment context.widerExperiment context.foreground
              setupFromPremises calculationFromPremises
      exact atomClaim context .beamSynthesis .largerBeamSynthesis
        (by rfl) result.2.2.1
    · apply certifyPremiseAwareStep context .retainForegroundScope
        [.resolutionSetup, .resolutionCalculation]
        .foregroundScope (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.resolutionSetup, .resolutionCalculation]
          premises .resolutionSetup .angularResolutionSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.resolutionSetup, .resolutionCalculation]
          premises .resolutionCalculation .angularResolutionCalculation
            (by simp) (by rfl)
      have result :=
        context.framework
          |>.fixed_weight_smaller_beam_improves_multipole_precision
            context.experiment context.widerExperiment context.foreground
              setupFromPremises calculationFromPremises
      exact atomClaim context .foregroundScope .foregroundQualification
        (by rfl) ⟨result.2.2.2.1, result.2.2.2.2⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds experimentDesignRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .experimentDesign experimentDesignRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem likelihood_recovery_route_is_semantically_realized
    (context : SemanticContext T)
    (setup :
      context.framework.LikelihoodForecastSetup
        context.experiment context.likelihood)
    (calculation :
      context.framework.LikelihoodRecoveryCalculation
        context.experiment context.likelihood) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .likelihoodRecovery := by
  have setupClaim :=
    atomClaim context .likelihoodSetup .likelihoodForecastSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .likelihoodCalculation .likelihoodRecoveryCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        likelihoodRecoveryRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateLikelihoodSetup, .stateLikelihoodCalculation,
        .deriveStatisticalPrecision, .derivePivotDecorrelation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateLikelihoodSetup
        .likelihoodSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateLikelihoodCalculation
        .likelihoodCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveStatisticalPrecision
        [.likelihoodSetup, .likelihoodCalculation]
        .statisticalPrecision (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.likelihoodSetup, .likelihoodCalculation]
          premises .likelihoodSetup .likelihoodForecastSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.likelihoodSetup, .likelihoodCalculation]
          premises .likelihoodCalculation .likelihoodRecoveryCalculation
            (by simp) (by rfl)
      exact atomClaim context .statisticalPrecision .scopedParameterPrecision
        (by rfl)
          (context.framework
            |>.likelihood_calculation_yields_scoped_parameter_precision
              context.experiment context.likelihood setupFromPremises
                calculationFromPremises).1
    · apply certifyPremiseAwareStep context .derivePivotDecorrelation
        [.likelihoodSetup, .likelihoodCalculation]
        .pivotDecorrelation (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.likelihoodSetup, .likelihoodCalculation]
          premises .likelihoodSetup .likelihoodForecastSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.likelihoodSetup, .likelihoodCalculation]
          premises .likelihoodCalculation .likelihoodRecoveryCalculation
            (by simp) (by rfl)
      exact atomClaim context .pivotDecorrelation
        .pivotAmplitudeDecorrelation (by rfl)
          (context.framework
            |>.likelihood_calculation_yields_scoped_parameter_precision
              context.experiment context.likelihood setupFromPremises
                calculationFromPremises).2
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds likelihoodRecoveryRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .likelihoodRecovery likelihoodRecoveryRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem consistency_test_route_is_semantically_realized
    (context : SemanticContext T)
    (setup :
      context.framework.ConsistencyTestSetup context.experiment)
    (calculation :
      context.framework.ConsistencyTestCalculation context.experiment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .consistencyTest := by
  have setupClaim :=
    atomClaim context .consistencySetup .consistencyTestSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .consistencyCalculation .consistencyTestCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        consistencyTestRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateConsistencySetup, .stateConsistencyCalculation,
        .retainLowestOrderRelation, .deriveLimitedLeverArm,
        .deriveNoZeroTiltDistinction, .deriveFalsificationRequirement]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateConsistencySetup
        .consistencySetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateConsistencyCalculation
        .consistencyCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .retainLowestOrderRelation
        [.consistencySetup] .lowestOrderRelation
        (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.consistencySetup]
          premises .consistencySetup .consistencyTestSetup
            (by simp) (by rfl)
      exact atomClaim context .lowestOrderRelation
        .lowestOrderConsistencyRelation (by rfl)
          setupFromPremises.2.2.2
    · apply certifyPremiseAwareStep context .deriveLimitedLeverArm
        [.consistencySetup, .consistencyCalculation]
        .limitedLeverArm (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.consistencySetup, .consistencyCalculation]
          premises .consistencySetup .consistencyTestSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.consistencySetup, .consistencyCalculation]
          premises .consistencyCalculation .consistencyTestCalculation
            (by simp) (by rfl)
      exact atomClaim context .limitedLeverArm .limitedTensorLeverArm
        (by rfl)
          (context.framework
            |>.limited_tensor_lever_arm_weakens_consistency_test
              context.experiment setupFromPremises calculationFromPremises).2.1
    · apply certifyPremiseAwareStep context .deriveNoZeroTiltDistinction
        [.consistencySetup, .consistencyCalculation]
        .noZeroTiltDistinction (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.consistencySetup, .consistencyCalculation]
          premises .consistencySetup .consistencyTestSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.consistencySetup, .consistencyCalculation]
          premises .consistencyCalculation .consistencyTestCalculation
            (by simp) (by rfl)
      exact atomClaim context .noZeroTiltDistinction
        .zeroTiltNotDistinguished (by rfl)
          (context.framework
            |>.limited_tensor_lever_arm_weakens_consistency_test
              context.experiment setupFromPremises
                calculationFromPremises).2.2.1
    · apply certifyPremiseAwareStep context .deriveFalsificationRequirement
        [.consistencySetup, .consistencyCalculation]
        .falsificationRequirement (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.consistencySetup, .consistencyCalculation]
          premises .consistencySetup .consistencyTestSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.consistencySetup, .consistencyCalculation]
          premises .consistencyCalculation .consistencyTestCalculation
            (by simp) (by rfl)
      exact atomClaim context .falsificationRequirement
        .significantDeviationNeeded (by rfl)
          (context.framework
            |>.limited_tensor_lever_arm_weakens_consistency_test
              context.experiment setupFromPremises
                calculationFromPremises).2.2.2
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds consistencyTestRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .consistencyTest consistencyTestRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem cosmological_correction_route_is_semantically_realized
    (context : SemanticContext T)
    (setup :
      context.framework.CosmologicalConstantCorrectionSetup)
    (calculation :
      context.framework.CosmologicalConstantCorrectionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .cosmologicalCorrection := by
  have setupClaim :=
    atomClaim context .correctionSetup .cosmologicalCorrectionSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .correctionCalculation
      .cosmologicalCorrectionCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        cosmologicalCorrectionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCorrectionSetup, .stateCorrectionCalculation,
        .deriveResponseDifference, .deriveCorrectionFactors,
        .deriveCorrectedRelation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateCorrectionSetup
        .correctionSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateCorrectionCalculation
        .correctionCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveResponseDifference
        [.correctionSetup] .responseDifference
        (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.correctionSetup]
          premises .correctionSetup .cosmologicalCorrectionSetup
            (by simp) (by rfl)
      exact atomClaim context .responseDifference
        .scalarTensorResponseDifference (by rfl)
          ⟨setupFromPremises.2.1, setupFromPremises.2.2.1⟩
    · apply certifyPremiseAwareStep context .deriveCorrectionFactors
        [.correctionSetup, .correctionCalculation]
        .correctionFactors (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.correctionSetup, .correctionCalculation]
          premises .correctionSetup .cosmologicalCorrectionSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.correctionSetup, .correctionCalculation]
          premises .correctionCalculation .cosmologicalCorrectionCalculation
            (by simp) (by rfl)
      exact atomClaim context .correctionFactors
        .numericalCorrectionFactors (by rfl)
          (context.framework
            |>.cosmological_constant_requires_corrected_consistency_relation
              setupFromPremises calculationFromPremises).2.2.1
    · apply certifyPremiseAwareStep context .deriveCorrectedRelation
        [.correctionSetup, .correctionCalculation]
        .correctedRelation (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.correctionSetup, .correctionCalculation]
          premises .correctionSetup .cosmologicalCorrectionSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.correctionSetup, .correctionCalculation]
          premises .correctionCalculation .cosmologicalCorrectionCalculation
            (by simp) (by rfl)
      exact atomClaim context .correctedRelation
        .correctedConsistencyRelation (by rfl)
          (context.framework
            |>.cosmological_constant_requires_corrected_consistency_relation
              setupFromPremises calculationFromPremises).2.2.2
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds cosmologicalCorrectionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .cosmologicalCorrection
      cosmologicalCorrectionRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem confusion_and_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (likelihoodCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .likelihoodRecovery)
    (setup :
      context.framework.CosmicConfusionSetup
        context.experiment context.nuisance)
    (calculation :
      context.framework.CosmicConfusionCalculation
        context.experiment context.nuisance) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .confusionAndScope := by
  have setupClaim :=
    atomClaim context .confusionSetup .cosmicConfusionSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .confusionCalculation .cosmicConfusionCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        confusionAndScopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateConfusionSetup, .stateConfusionCalculation,
        .deriveTiltConfusion, .deriveRatioConfusion,
        .deriveConditionalCapability, .retainDegeneracyOutlook]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateConfusionSetup
        .confusionSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateConfusionCalculation
        .confusionCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveTiltConfusion
        [.confusionSetup, .confusionCalculation]
        .tiltConfusion (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.confusionSetup, .confusionCalculation]
          premises .confusionSetup .cosmicConfusionSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.confusionSetup, .confusionCalculation]
          premises .confusionCalculation .cosmicConfusionCalculation
            (by simp) (by rfl)
      exact atomClaim context .tiltConfusion
        .nuisanceDominatesTiltPrecision (by rfl)
          (calculationFromPremises setupFromPremises).1
    · apply certifyPremiseAwareStep context .deriveRatioConfusion
        [.confusionSetup, .confusionCalculation]
        .ratioConfusion (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.confusionSetup, .confusionCalculation]
          premises .confusionSetup .cosmicConfusionSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.confusionSetup, .confusionCalculation]
          premises .confusionCalculation .cosmicConfusionCalculation
            (by simp) (by rfl)
      exact atomClaim context .ratioConfusion
        .nuisanceDominatesRatioPrecision (by rfl)
          (calculationFromPremises setupFromPremises).2.1
    · apply certifyPremiseAwareStep context .deriveConditionalCapability
        [.statisticalPrecision, .confusionSetup, .confusionCalculation]
        .conditionalCapability (by decide)
      intro premises
      have precisionFromPremises :=
        atomOfPremise context
          [.statisticalPrecision, .confusionSetup, .confusionCalculation]
          premises .statisticalPrecision .scopedParameterPrecision
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.statisticalPrecision, .confusionSetup, .confusionCalculation]
          premises .confusionSetup .cosmicConfusionSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.statisticalPrecision, .confusionSetup, .confusionCalculation]
          premises .confusionCalculation .cosmicConfusionCalculation
            (by simp) (by rfl)
      exact atomClaim context .conditionalCapability
        .conditionalSatelliteCapability (by rfl)
          (context.framework
            |>.nuisance_uncertainty_can_dominate_statistical_precision
              context.experiment context.nuisance precisionFromPremises
                setupFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context .retainDegeneracyOutlook
        [.confusionSetup, .confusionCalculation]
        .degeneracyOutlook (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.confusionSetup, .confusionCalculation]
          premises .confusionSetup .cosmicConfusionSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.confusionSetup, .confusionCalculation]
          premises .confusionCalculation .cosmicConfusionCalculation
            (by simp) (by rfl)
      exact atomClaim context .degeneracyOutlook
        .higherMultipolesMayLiftDegeneracy (by rfl)
          (calculationFromPremises setupFromPremises).2.2.1
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds confusionAndScopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.likelihoodRecovery]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact likelihoodCertificate
  exact
    certifyRoute context .confusionAndScope confusionAndScopeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

/-- Raw paper inputs construct certificates for every Knox 1995 route. -/
theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (observableSetup : context.framework.InflationaryObservableSetup)
    (spectrumCalculation :
      context.framework.InflationarySpectrumCalculation)
    (skySetup :
      context.framework.SingleSkyEstimatorSetup context.experiment)
    (varianceCalculation :
      context.framework.EstimatorVarianceCalculation context.experiment)
    (resolutionSetup :
      context.framework.AngularResolutionSetup
        context.experiment context.widerExperiment)
    (resolutionCalculation :
      context.framework.AngularResolutionCalculation
        context.experiment context.widerExperiment context.foreground)
    (likelihoodSetup :
      context.framework.LikelihoodForecastSetup
        context.experiment context.likelihood)
    (likelihoodCalculation :
      context.framework.LikelihoodRecoveryCalculation
        context.experiment context.likelihood)
    (consistencySetup :
      context.framework.ConsistencyTestSetup context.experiment)
    (consistencyCalculation :
      context.framework.ConsistencyTestCalculation context.experiment)
    (correctionSetup :
      context.framework.CosmologicalConstantCorrectionSetup)
    (correctionCalculation :
      context.framework.CosmologicalConstantCorrectionCalculation)
    (confusionSetup :
      context.framework.CosmicConfusionSetup
        context.experiment context.nuisance)
    (confusionCalculation :
      context.framework.CosmicConfusionCalculation
        context.experiment context.nuisance) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have spectraCertificate :=
    spectra_and_observables_route_is_semantically_realized
      context observableSetup spectrumCalculation
  have varianceCertificate :=
    cosmic_variance_route_is_semantically_realized
      context skySetup varianceCalculation
  have designCertificate :=
    experiment_design_route_is_semantically_realized
      context resolutionSetup resolutionCalculation
  have likelihoodCertificate :=
    likelihood_recovery_route_is_semantically_realized
      context likelihoodSetup likelihoodCalculation
  have consistencyCertificate :=
    consistency_test_route_is_semantically_realized
      context consistencySetup consistencyCalculation
  have correctionCertificate :=
    cosmological_correction_route_is_semantically_realized
      context correctionSetup correctionCalculation
  have confusionCertificate :=
    confusion_and_scope_route_is_semantically_realized
      context likelihoodCertificate confusionSetup confusionCalculation
  change
    routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.spectraAndObservables, .cosmicVariance, .experimentDesign,
        .likelihoodRecovery, .consistencyTest, .cosmologicalCorrection,
        .confusionAndScope]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact spectraCertificate
  · exact varianceCertificate
  · exact designCertificate
  · exact likelihoodCertificate
  · exact consistencyCertificate
  · exact correctionCertificate
  · exact confusionCertificate

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.Knox1995
