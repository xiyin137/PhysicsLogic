import PhysicsLogic.Papers.FixsenEtAl1996
import PhysicsLogic.Papers.FixsenEtAl1996.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Fixsen et al. 1996

Every source-map atom receives proposition-valued paper-local semantics and
every declared route has a checked semantic realization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.FixsenEtAl1996

open PhysicsLogic.Logic

structure SemanticContext (T : FixsenTypes) where
  framework : FirasFramework T

namespace SemanticContext

variable {T : FixsenTypes}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .firasObservationSetup => context.framework.FirasObservationSetup
  | .fullDataReductionCalculation =>
      context.framework.FullDataReductionCalculation
  | .fullDataReduction => context.framework.EstablishedFullDataReduction
  | .componentSeparationCalculation =>
      context.framework.MonopoleComponentSeparationCalculation
  | .uncertaintyCalculation =>
      context.framework.MonopoleUncertaintyCalculation
  | .alternateAnalysisRobustnessCalculation =>
      context.framework.AlternateAnalysisRobustnessCalculation
  | .monopoleDetectionCalculation =>
      context.framework.MonopoleDetectionInterpretationCalculation ∧
        context.framework.MonopoleDetectionBridgeCalculation
  | .microwaveBackgroundDetected =>
      context.framework.toCalibratedResidualBackgroundContext
        |>.EstablishedCalibratedResidualBackgroundDetectionAt
          context.framework.sharedBackgroundModel
  | .blackbodySpectrumCalculation =>
      context.framework.BlackbodySpectrumCalculation
  | .linearFitFormula =>
      context.framework.SelectedLinearFitFormulaAt
  | .blackbodySpectrum => context.framework.EstablishedBlackbodySpectrum
  | .temperatureScaleCalculation =>
      context.framework.TemperatureScaleCalculation
  | .temperatureScaleResult =>
      context.framework.EstablishedTemperatureScale
  | .dipoleAnalysisCalculation => context.framework.DipoleAnalysisCalculation
  | .dipoleAnalysis =>
      context.framework.EstablishedFullDataReduction ∧
        context.framework.DipoleAnalysisCalculation
  | .distortionLimitCalculation =>
      context.framework.DistortionLimitCalculation
  | .distortionFormula =>
      context.framework.SelectedDistortionFormulaAt
  | .distortionLimits => context.framework.EstablishedDistortionLimits
  | .wrightInterpretationImported =>
      context.framework.wrightEnergyReleaseInterpretationImportedAt
        context.framework.chemicalPotentialDistortion
          context.framework.comptonDistortion
            context.framework.allowedEnergyRelease
              context.framework.fullMissionRegime
  | .energyReleaseInterpretationCalculation =>
      context.framework.EnergyReleaseInterpretationCalculation
  | .energyReleaseInterpretation =>
      context.framework.EnergyReleaseInterpretationAssessment
  | .calibratorAccountDeferred =>
      context.framework.externalCalibratorFullAccountDeferredAt
        context.framework.externalBlackbodyCalibrator
          context.framework.fullMissionRegime
  | .completePaperResult => context.framework.CompletePaperResult

def interpretFormula
    (context : SemanticContext T) (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context : SemanticContext T) : List (ClaimId × Prop) :=
  claims.map fun claim => (claim.id, context.interpretFormula claim.formula)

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
    (stepsSound : argument.StepsSound context.interpretAtom route.steps)
    (derivable :
      RoutedArgument.stepsDerivableFrom argument
        (routedArgument.routeDependencyClaims route) route.steps = true)
    (noReductio :
      RoutedArgument.stepsContainNoReductio argument route.steps = true)
    (outputs :
      route.outputs.all
        (RoutedArgument.claimsAfterSteps argument
          (routedArgument.routeDependencyClaims route)
            route.steps).contains = true) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom id :=
  RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom id route lookup
      (by decide) dependencies stepsSound derivable noReductio outputs

theorem full_data_reduction_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.FirasObservationSetup)
    (calculation : context.framework.FullDataReductionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .fullDataReduction := by
  have setupClaim := atomClaim context .setup .firasObservationSetup
    (by rfl) setup
  have calculationClaim := atomClaim context .reductionCalculation
    .fullDataReductionCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom reductionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSetup, .calculateDataReduction, .deriveDataReduction]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSetup .setup
        (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateDataReduction
        .reductionCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveDataReduction
        [.setup, .reductionCalculation] .reductionResult (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.setup, .reductionCalculation] premises .setup
          .firasObservationSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.setup, .reductionCalculation] premises .reductionCalculation
          .fullDataReductionCalculation (by simp) (by rfl)
      exact atomClaim context .reductionResult .fullDataReduction
        (by rfl)
        (context.framework.full_mission_inputs_establish_data_reduction
          setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds reductionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .fullDataReduction reductionRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem monopole_detection_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds detectionRoute))
    (separation : context.framework.MonopoleComponentSeparationCalculation)
    (uncertainty : context.framework.MonopoleUncertaintyCalculation)
    (robustness : context.framework.AlternateAnalysisRobustnessCalculation)
    (interpretation :
      context.framework.MonopoleDetectionInterpretationCalculation)
    (bridge : context.framework.MonopoleDetectionBridgeCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .monopoleDetection := by
  have separationClaim := atomClaim context .separationCalculation
    .componentSeparationCalculation (by rfl) separation
  have uncertaintyClaim := atomClaim context .uncertaintyCalculation
    .uncertaintyCalculation (by rfl) uncertainty
  have robustnessClaim := atomClaim context .robustnessCalculation
    .alternateAnalysisRobustnessCalculation (by rfl) robustness
  have detectionCalculationClaim := atomClaim context .detectionCalculation
    .monopoleDetectionCalculation (by rfl) ⟨interpretation, bridge⟩
  have stepsSound :
      argument.StepsSound context.interpretAtom detectionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateComponentSeparation, .calculateUncertainty,
        .calculateAlternateRobustness, .calculateMonopoleDetection,
        .deriveMonopoleDetection]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context
        .calculateComponentSeparation .separationCalculation
          (by decide) separationClaim
    · exact certifyPremiseFreeStep context .calculateUncertainty
        .uncertaintyCalculation (by decide) uncertaintyClaim
    · exact certifyPremiseFreeStep context .calculateAlternateRobustness
        .robustnessCalculation (by decide) robustnessClaim
    · exact certifyPremiseFreeStep context .calculateMonopoleDetection
        .detectionCalculation (by decide) detectionCalculationClaim
    · apply certifyPremiseAwareStep context .deriveMonopoleDetection
        [.reductionResult, .separationCalculation,
          .uncertaintyCalculation, .robustnessCalculation,
          .detectionCalculation] .detectionResult (by decide)
      intro premises
      have reductionFromPremises := atomOfPremise context
        [.reductionResult, .separationCalculation,
          .uncertaintyCalculation, .robustnessCalculation,
          .detectionCalculation]
        premises .reductionResult .fullDataReduction
          (by simp) (by rfl)
      have separationFromPremises := atomOfPremise context
        [.reductionResult, .separationCalculation,
          .uncertaintyCalculation, .robustnessCalculation,
          .detectionCalculation]
        premises .separationCalculation .componentSeparationCalculation
          (by simp) (by rfl)
      have uncertaintyFromPremises := atomOfPremise context
        [.reductionResult, .separationCalculation,
          .uncertaintyCalculation, .robustnessCalculation,
          .detectionCalculation]
        premises .uncertaintyCalculation .uncertaintyCalculation
          (by simp) (by rfl)
      have robustnessFromPremises := atomOfPremise context
        [.reductionResult, .separationCalculation,
          .uncertaintyCalculation, .robustnessCalculation,
          .detectionCalculation]
        premises .robustnessCalculation
          .alternateAnalysisRobustnessCalculation (by simp) (by rfl)
      have detectionCalculationFromPremises := atomOfPremise context
        [.reductionResult, .separationCalculation,
          .uncertaintyCalculation, .robustnessCalculation,
          .detectionCalculation]
        premises .detectionCalculation .monopoleDetectionCalculation
          (by simp) (by rfl)
      rcases detectionCalculationFromPremises with
        ⟨interpretationFromPremises, bridgeFromPremises⟩
      exact atomClaim context .detectionResult
        .microwaveBackgroundDetected (by rfl)
        (context.framework
          |>.full_firas_analysis_establishes_microwave_background_detection
            reductionFromPremises separationFromPremises
              uncertaintyFromPremises robustnessFromPremises
                interpretationFromPremises bridgeFromPremises)
  exact certifyRoute context .monopoleDetection detectionRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem blackbody_spectrum_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds blackbodyRoute))
    (calculation : context.framework.BlackbodySpectrumCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .blackbodySpectrum := by
  have calculationClaim := atomClaim context .blackbodyCalculation
    .blackbodySpectrumCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom blackbodyRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateBlackbodyFit, .retainLinearFitFormula,
        .deriveBlackbodyResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .calculateBlackbodyFit
        .blackbodyCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .retainLinearFitFormula
        [.detectionResult, .blackbodyCalculation] .linearFormula
          (by decide)
      intro premises
      have detectionFromPremises := atomOfPremise context
        [.detectionResult, .blackbodyCalculation]
        premises .detectionResult .microwaveBackgroundDetected
          (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.detectionResult, .blackbodyCalculation]
        premises .blackbodyCalculation .blackbodySpectrumCalculation
          (by simp) (by rfl)
      have detected :=
        context.framework.toCalibratedResidualBackgroundContext
          |>.established_detection_exposes_background_detection
            detectionFromPremises
      exact atomClaim context .linearFormula .linearFitFormula
        (by rfl)
        (context.framework
          |>.detected_monopole_and_fit_retain_equation_three_linear_formula
            detected calculationFromPremises)
    · apply certifyPremiseAwareStep context .deriveBlackbodyResult
        [.detectionResult, .blackbodyCalculation, .linearFormula]
          .blackbodyResult (by decide)
      intro premises
      have detectionFromPremises := atomOfPremise context
        [.detectionResult, .blackbodyCalculation, .linearFormula]
        premises .detectionResult .microwaveBackgroundDetected
          (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.detectionResult, .blackbodyCalculation, .linearFormula]
        premises .blackbodyCalculation .blackbodySpectrumCalculation
          (by simp) (by rfl)
      have formulaFromPremises := atomOfPremise context
        [.detectionResult, .blackbodyCalculation, .linearFormula]
        premises .linearFormula .linearFitFormula
          (by simp) (by rfl)
      have detected :=
        context.framework.toCalibratedResidualBackgroundContext
          |>.established_detection_exposes_background_detection
            detectionFromPremises
      exact atomClaim context .blackbodyResult .blackbodySpectrum
        (by rfl)
        (context.framework
          |>.detected_monopole_and_fit_establish_blackbody_spectrum
            detected calculationFromPremises formulaFromPremises)
  exact certifyRoute context .blackbodySpectrum blackbodyRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem temperature_scale_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds temperatureRoute))
    (temperatureCalculation : context.framework.TemperatureScaleCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .temperatureScale := by
  have calculationClaim := atomClaim context .temperatureCalculation
    .temperatureScaleCalculation (by rfl) temperatureCalculation
  have stepsSound :
      argument.StepsSound context.interpretAtom temperatureRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateTemperatureScale, .deriveTemperatureResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .calculateTemperatureScale
        .temperatureCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveTemperatureResult
        [.reductionResult, .detectionResult, .blackbodyResult,
          .temperatureCalculation] .temperatureResult (by decide)
      intro premises
      have reductionFromPremises := atomOfPremise context
        [.reductionResult, .detectionResult, .blackbodyResult,
          .temperatureCalculation]
        premises .reductionResult .fullDataReduction
          (by simp) (by rfl)
      have detectionFromPremises := atomOfPremise context
        [.reductionResult, .detectionResult, .blackbodyResult,
          .temperatureCalculation]
        premises .detectionResult .microwaveBackgroundDetected
          (by simp) (by rfl)
      have blackbodyFromPremises := atomOfPremise context
        [.reductionResult, .detectionResult, .blackbodyResult,
          .temperatureCalculation]
        premises .blackbodyResult .blackbodySpectrum
          (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.reductionResult, .detectionResult, .blackbodyResult,
          .temperatureCalculation]
        premises .temperatureCalculation .temperatureScaleCalculation
          (by simp) (by rfl)
      have operational :=
        context.framework
          |>.calibrated_full_mission_records_cmbr_temperature_estimate
            reductionFromPremises.1 detectionFromPremises
              blackbodyFromPremises calculationFromPremises
      exact atomClaim context .temperatureResult .temperatureScaleResult
        (by rfl)
        (context.framework
          |>.temperature_calculation_and_recorded_estimate_establish_scale
            calculationFromPremises operational)
  exact certifyRoute context .temperatureScale temperatureRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem dipole_analysis_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds dipoleRoute))
    (calculation : context.framework.DipoleAnalysisCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .dipoleAnalysis := by
  have calculationClaim := atomClaim context .dipoleCalculation
    .dipoleAnalysisCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom dipoleRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateDipole, .deriveDipoleResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .calculateDipole
        .dipoleCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveDipoleResult
        [.reductionResult, .dipoleCalculation] .dipoleResult
          (by decide)
      intro premises
      have reductionFromPremises := atomOfPremise context
        [.reductionResult, .dipoleCalculation]
        premises .reductionResult .fullDataReduction
          (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.reductionResult, .dipoleCalculation]
        premises .dipoleCalculation .dipoleAnalysisCalculation
          (by simp) (by rfl)
      exact atomClaim context .dipoleResult .dipoleAnalysis
        (by rfl) ⟨reductionFromPremises, calculationFromPremises⟩
  exact certifyRoute context .dipoleAnalysis dipoleRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem distortion_limit_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds distortionRoute))
    (distortionCalculation : context.framework.DistortionLimitCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .distortionLimits := by
  have calculationClaim := atomClaim context .distortionCalculation
    .distortionLimitCalculation (by rfl) distortionCalculation
  have stepsSound :
      argument.StepsSound context.interpretAtom distortionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateDistortionLimits, .retainDistortionFormula,
        .deriveDistortionLimits]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .calculateDistortionLimits
        .distortionCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .retainDistortionFormula
        [.blackbodyResult, .distortionCalculation] .distortionFormula
          (by decide)
      intro premises
      have blackbodyFromPremises := atomOfPremise context
        [.blackbodyResult, .distortionCalculation]
        premises .blackbodyResult .blackbodySpectrum
          (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.blackbodyResult, .distortionCalculation]
        premises .distortionCalculation .distortionLimitCalculation
          (by simp) (by rfl)
      exact atomClaim context .distortionFormula .distortionFormula
        (by rfl)
        (context.framework
          |>.blackbody_result_and_distortion_fits_retain_equations_four_through_seven
            blackbodyFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context .deriveDistortionLimits
        [.blackbodyResult, .distortionCalculation, .distortionFormula]
          .distortionResult (by decide)
      intro premises
      have blackbodyFromPremises := atomOfPremise context
        [.blackbodyResult, .distortionCalculation, .distortionFormula]
        premises .blackbodyResult .blackbodySpectrum
          (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.blackbodyResult, .distortionCalculation, .distortionFormula]
        premises .distortionCalculation .distortionLimitCalculation
          (by simp) (by rfl)
      have formulaFromPremises := atomOfPremise context
        [.blackbodyResult, .distortionCalculation, .distortionFormula]
        premises .distortionFormula .distortionFormula
          (by simp) (by rfl)
      exact atomClaim context .distortionResult .distortionLimits
        (by rfl)
        (context.framework
          |>.blackbody_result_and_distortion_fits_establish_limits
            blackbodyFromPremises calculationFromPremises
              formulaFromPremises)
  exact certifyRoute context .distortionLimits distortionRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem energy_release_interpretation_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds energyRoute))
    (imported :
      context.framework.wrightEnergyReleaseInterpretationImportedAt
        context.framework.chemicalPotentialDistortion
          context.framework.comptonDistortion
            context.framework.allowedEnergyRelease
              context.framework.fullMissionRegime)
    (calculation :
      context.framework.EnergyReleaseInterpretationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .energyReleaseInterpretation := by
  have importedClaim := atomClaim context .importedInterpretation
    .wrightInterpretationImported (by rfl) imported
  have calculationClaim := atomClaim context .energyReleaseCalculation
    .energyReleaseInterpretationCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom energyRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.importWrightInterpretation,
        .supplyEnergyReleaseInterpretationCalculation,
        .deriveEnergyReleaseResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .importWrightInterpretation
        .importedInterpretation (by decide) importedClaim
    · exact certifyPremiseFreeStep context
        .supplyEnergyReleaseInterpretationCalculation
        .energyReleaseCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveEnergyReleaseResult
        [.distortionResult, .importedInterpretation,
          .energyReleaseCalculation] .energyReleaseResult (by decide)
      intro premises
      have limitsFromPremises := atomOfPremise context
        [.distortionResult, .importedInterpretation,
          .energyReleaseCalculation]
        premises .distortionResult .distortionLimits
          (by simp) (by rfl)
      have importedFromPremises := atomOfPremise context
        [.distortionResult, .importedInterpretation,
          .energyReleaseCalculation]
        premises .importedInterpretation .wrightInterpretationImported
          (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.distortionResult, .importedInterpretation,
          .energyReleaseCalculation]
        premises .energyReleaseCalculation
          .energyReleaseInterpretationCalculation (by simp) (by rfl)
      exact atomClaim context .energyReleaseResult
        .energyReleaseInterpretation (by rfl)
        (context.framework
          |>.distortion_limits_and_imported_bridge_bound_energy_release
            limitsFromPremises importedFromPremises
              calculationFromPremises)
  exact certifyRoute context .energyReleaseInterpretation energyRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem qualified_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (deferred : context.framework.externalCalibratorFullAccountDeferredAt
      context.framework.externalBlackbodyCalibrator
        context.framework.fullMissionRegime) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedScope := by
  have deferredClaim := atomClaim context .calibratorDeferred
    .calibratorAccountDeferred (by rfl) deferred
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.retainCalibratorDeferral]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    exact certifyPremiseFreeStep context .retainCalibratorDeferral
      .calibratorDeferred (by decide) deferredClaim
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .qualifiedScope scopeRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem complete_paper_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute)) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completePaper := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom [.deriveCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareStep context .deriveCompleteResult
      [.reductionResult, .detectionResult, .blackbodyResult,
        .temperatureResult, .dipoleResult, .distortionResult,
        .energyReleaseResult, .calibratorDeferred]
        .completeResult (by decide)
    intro premises
    have reductionFromPremises := atomOfPremise context
      [.reductionResult, .detectionResult, .blackbodyResult,
        .temperatureResult, .dipoleResult, .distortionResult,
        .energyReleaseResult, .calibratorDeferred]
      premises .reductionResult .fullDataReduction
        (by simp) (by rfl)
    have detectionFromPremises := atomOfPremise context
      [.reductionResult, .detectionResult, .blackbodyResult,
        .temperatureResult, .dipoleResult, .distortionResult,
        .energyReleaseResult, .calibratorDeferred]
      premises .detectionResult .microwaveBackgroundDetected
        (by simp) (by rfl)
    have blackbodyFromPremises := atomOfPremise context
      [.reductionResult, .detectionResult, .blackbodyResult,
        .temperatureResult, .dipoleResult, .distortionResult,
        .energyReleaseResult, .calibratorDeferred]
      premises .blackbodyResult .blackbodySpectrum
        (by simp) (by rfl)
    have temperatureFromPremises := atomOfPremise context
      [.reductionResult, .detectionResult, .blackbodyResult,
        .temperatureResult, .dipoleResult, .distortionResult,
        .energyReleaseResult, .calibratorDeferred]
      premises .temperatureResult .temperatureScaleResult
        (by simp) (by rfl)
    have dipoleFromPremises := atomOfPremise context
      [.reductionResult, .detectionResult, .blackbodyResult,
        .temperatureResult, .dipoleResult, .distortionResult,
        .energyReleaseResult, .calibratorDeferred]
      premises .dipoleResult .dipoleAnalysis
        (by simp) (by rfl)
    have distortionsFromPremises := atomOfPremise context
      [.reductionResult, .detectionResult, .blackbodyResult,
        .temperatureResult, .dipoleResult, .distortionResult,
        .energyReleaseResult, .calibratorDeferred]
      premises .distortionResult .distortionLimits
        (by simp) (by rfl)
    have energyFromPremises := atomOfPremise context
      [.reductionResult, .detectionResult, .blackbodyResult,
        .temperatureResult, .dipoleResult, .distortionResult,
        .energyReleaseResult, .calibratorDeferred]
      premises .energyReleaseResult .energyReleaseInterpretation
        (by simp) (by rfl)
    have deferredFromPremises := atomOfPremise context
      [.reductionResult, .detectionResult, .blackbodyResult,
        .temperatureResult, .dipoleResult, .distortionResult,
        .energyReleaseResult, .calibratorDeferred]
      premises .calibratorDeferred .calibratorAccountDeferred
        (by simp) (by rfl)
    exact atomClaim context .completeResult .completePaperResult
      (by rfl)
      (context.framework
        |>.independent_routes_establish_complete_fixsen_result
          reductionFromPremises detectionFromPremises
            blackbodyFromPremises temperatureFromPremises
              dipoleFromPremises.2 distortionsFromPremises
                energyFromPremises deferredFromPremises)
  exact certifyRoute context .completePaper completeRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (setup : context.framework.FirasObservationSetup)
    (reductionCalculation : context.framework.FullDataReductionCalculation)
    (separation : context.framework.MonopoleComponentSeparationCalculation)
    (uncertainty : context.framework.MonopoleUncertaintyCalculation)
    (robustness : context.framework.AlternateAnalysisRobustnessCalculation)
    (interpretation :
      context.framework.MonopoleDetectionInterpretationCalculation)
    (bridge : context.framework.MonopoleDetectionBridgeCalculation)
    (blackbodyCalculation : context.framework.BlackbodySpectrumCalculation)
    (temperatureCalculation : context.framework.TemperatureScaleCalculation)
    (dipoleCalculation : context.framework.DipoleAnalysisCalculation)
    (distortionCalculation : context.framework.DistortionLimitCalculation)
    (imported :
      context.framework.wrightEnergyReleaseInterpretationImportedAt
        context.framework.chemicalPotentialDistortion
          context.framework.comptonDistortion
            context.framework.allowedEnergyRelease
              context.framework.fullMissionRegime)
    (energyCalculation :
      context.framework.EnergyReleaseInterpretationCalculation)
    (deferred : context.framework.externalCalibratorFullAccountDeferredAt
      context.framework.externalBlackbodyCalibrator
        context.framework.fullMissionRegime) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have reductionCertificate :=
    full_data_reduction_route_is_semantically_realized context
      setup reductionCalculation
  have detectionDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds detectionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.fullDataReduction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact reductionCertificate
  have detectionCertificate :=
    monopole_detection_route_is_semantically_realized context
      detectionDependencies separation uncertainty robustness
        interpretation bridge
  have blackbodyDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds blackbodyRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.monopoleDetection, .fullDataReduction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact detectionCertificate
    · exact reductionCertificate
  have blackbodyCertificate :=
    blackbody_spectrum_route_is_semantically_realized context
      blackbodyDependencies blackbodyCalculation
  have temperatureDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds temperatureRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.fullDataReduction, .blackbodySpectrum, .monopoleDetection]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact reductionCertificate
    · exact blackbodyCertificate
    · exact detectionCertificate
  have temperatureCertificate :=
    temperature_scale_route_is_semantically_realized context
      temperatureDependencies temperatureCalculation
  have dipoleDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds dipoleRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.fullDataReduction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact reductionCertificate
  have dipoleCertificate :=
    dipole_analysis_route_is_semantically_realized context
      dipoleDependencies dipoleCalculation
  have distortionDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds distortionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.blackbodySpectrum, .monopoleDetection, .fullDataReduction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact blackbodyCertificate
    · exact detectionCertificate
    · exact reductionCertificate
  have distortionCertificate :=
    distortion_limit_route_is_semantically_realized context
      distortionDependencies distortionCalculation
  have energyDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds energyRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.distortionLimits, .blackbodySpectrum, .monopoleDetection,
        .fullDataReduction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact distortionCertificate
    · exact blackbodyCertificate
    · exact detectionCertificate
    · exact reductionCertificate
  have energyCertificate :=
    energy_release_interpretation_route_is_semantically_realized context
      energyDependencies imported energyCalculation
  have scopeCertificate :=
    qualified_scope_route_is_semantically_realized context deferred
  have completeDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.fullDataReduction, .monopoleDetection, .blackbodySpectrum,
        .temperatureScale, .dipoleAnalysis, .distortionLimits,
        .energyReleaseInterpretation, .qualifiedScope]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact reductionCertificate
    · exact detectionCertificate
    · exact blackbodyCertificate
    · exact temperatureCertificate
    · exact dipoleCertificate
    · exact distortionCertificate
    · exact energyCertificate
    · exact scopeCertificate
  have completeCertificate :=
    complete_paper_route_is_semantically_realized context
      completeDependencies
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.fullDataReduction, .monopoleDetection, .blackbodySpectrum,
      .temperatureScale, .dipoleAnalysis, .distortionLimits,
      .energyReleaseInterpretation, .qualifiedScope, .completePaper]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact reductionCertificate
  · exact detectionCertificate
  · exact blackbodyCertificate
  · exact temperatureCertificate
  · exact dipoleCertificate
  · exact distortionCertificate
  · exact energyCertificate
  · exact scopeCertificate
  · exact completeCertificate

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (setup : context.framework.FirasObservationSetup)
    (reductionCalculation : context.framework.FullDataReductionCalculation)
    (separation : context.framework.MonopoleComponentSeparationCalculation)
    (uncertainty : context.framework.MonopoleUncertaintyCalculation)
    (robustness : context.framework.AlternateAnalysisRobustnessCalculation)
    (interpretation :
      context.framework.MonopoleDetectionInterpretationCalculation)
    (bridge : context.framework.MonopoleDetectionBridgeCalculation)
    (blackbodyCalculation : context.framework.BlackbodySpectrumCalculation)
    (temperatureCalculation : context.framework.TemperatureScaleCalculation)
    (dipoleCalculation : context.framework.DipoleAnalysisCalculation)
    (distortionCalculation : context.framework.DistortionLimitCalculation)
    (imported :
      context.framework.wrightEnergyReleaseInterpretationImportedAt
        context.framework.chemicalPotentialDistortion
          context.framework.comptonDistortion
            context.framework.allowedEnergyRelease
              context.framework.fullMissionRegime)
    (energyCalculation :
      context.framework.EnergyReleaseInterpretationCalculation)
    (deferred : context.framework.externalCalibratorFullAccountDeferredAt
      context.framework.externalBlackbodyCalibrator
        context.framework.fullMissionRegime) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds :=
  all_routes_are_semantically_realizable context setup reductionCalculation
    separation uncertainty robustness interpretation bridge
      blackbodyCalculation temperatureCalculation dipoleCalculation
        distortionCalculation imported energyCalculation deferred

end SemanticContext

end PhysicsLogic.Papers.FixsenEtAl1996
