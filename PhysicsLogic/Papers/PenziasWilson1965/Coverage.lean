import PhysicsLogic.Papers.PenziasWilson1965
import PhysicsLogic.Papers.PenziasWilson1965.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Penzias-Wilson 1965

Every source-map atom receives proposition-valued paper-local semantics and
every declared route has a checked semantic realization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.PenziasWilson1965

open PhysicsLogic.Logic

structure SemanticContext (T : PenziasWilsonTypes) where
  framework : HornRadiometerFramework T

namespace SemanticContext

variable {T : PenziasWilsonTypes}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .hornRadiometerSetup => context.framework.HornRadiometerSetup
  | .referenceCalibrationCalculation =>
      context.framework.ReferenceCalibrationCalculation
  | .calibratedMeasurement =>
      context.framework.EstablishedCalibratedMeasurement
  | .foregroundAccountingCalculation =>
      context.framework.ForegroundAccountingCalculation
  | .calibratedAccounting =>
      context.framework.EstablishedCalibrationAndAccounting
  | .reportedAccountingValues =>
      context.framework.ReportedAccountingValuesAt
  | .uncertaintyCalculation =>
      context.framework.ResidualUncertaintyCalculation
  | .robustnessCalculation =>
      context.framework.InstrumentAndSkyRobustnessCalculation
  | .residualDetectionCalculation =>
      context.framework.ResidualDetectionInterpretationCalculation ∧
        context.framework.ResidualDetectionBridgeCalculation
  | .excessBackgroundDetected =>
      (context.framework.toCalibratedResidualBackgroundContext
        |>.EstablishedCalibratedResidualBackgroundDetectionAt
          context.framework.sharedBackgroundModel) ∧
        context.framework.RecordedResidualTemperatureEstimate
  | .residualModelSupported => context.framework.ResidualModelEvidence
  | .calibratedObservationTheorySupported =>
      context.framework.CalibratedObservationTheoryEvidence
  | .skyCharacterizationCalculation =>
      context.framework.SkyCharacterizationCalculation
  | .skyCharacterization =>
      context.framework.EstablishedSkyCharacterization
  | .proofStageSpectrumCalculation =>
      context.framework.ProofStageSpectralExclusionCalculation
  | .knownRadioSourcesExcluded =>
      context.framework.EstablishedProofStageSpectralExclusion
  | .companionExplanationPossible =>
      context.framework.companionCosmologicalExplanationPossibleAt
        context.framework.excessAntennaTemperature
          context.framework.measurementRegime
  | .tentativeCompanionExplanation =>
      context.framework.TentativeCompanionExplanation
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

/-- The reported-values atom retains actual foregrounds and separate errors. -/
theorem reported_accounting_atom_retains_source_foreground_components
    (context : SemanticContext T)
    (reported : context.interpretAtom .reportedAccountingValues) :
    context.framework.ReportedForegroundComponentValuesAt ∧
      context.framework.ReportedComponentUncertaintyValuesAt := by
  change context.framework.ReportedAccountingValuesAt at reported
  exact ⟨reported.2.2.2.2.2.2.1, reported.2.2.2.2.2.2.2⟩

/-- Rounded antenna allowance and exact physical foregrounds remain distinct. -/
theorem reported_accounting_atom_retains_conservative_foreground_allowance
    (context : SemanticContext T)
    (reported : context.interpretAtom .reportedAccountingValues) :
    context.framework.sourceForegroundComponentReadout.ohmicLossTemperatureKelvinValue +
        context.framework.sourceForegroundComponentReadout.actualGroundBacklobeTemperatureKelvinValue <
      context.framework.temperatureKelvinValueAt
        context.framework.antennaLossTemperature := by
  change context.framework.ReportedAccountingValuesAt at reported
  exact
    context.framework.reported_allowance_bounds_central_ohmic_plus_backlobe
      reported

/-- The retained component errors arithmetically match the reported budget. -/
theorem reported_accounting_atom_retains_component_uncertainty_budget
    (context : SemanticContext T)
    (reported : context.interpretAtom .reportedAccountingValues) :
    context.framework.uncertaintyKelvinValueAt
        context.framework.residualUncertainty =
      context.framework.sourceForegroundComponentReadout.totalCalibrationUncertaintyKelvinValue +
        context.framework.sourceForegroundComponentReadout.atmosphericUncertaintyKelvinValue +
          context.framework.sourceForegroundComponentReadout.ohmicLossUncertaintyKelvinValue := by
  change context.framework.ReportedAccountingValuesAt at reported
  exact context.framework.reported_component_uncertainties_sum_to_residual_budget
    reported

/-- The complete result carries the actual source-specific foreground physics. -/
theorem complete_paper_atom_retains_source_foreground_components
    (context : SemanticContext T)
    (complete : context.interpretAtom .completePaperResult) :
    context.framework.ReportedForegroundComponentValuesAt ∧
      context.framework.ReportedComponentUncertaintyValuesAt := by
  change context.framework.CompletePaperResult at complete
  exact
    ⟨context.framework.established_accounting_retains_source_foreground_components
        complete.2.1,
      context.framework.established_accounting_retains_source_component_uncertainties
        complete.2.1⟩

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

theorem calibrated_measurement_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.HornRadiometerSetup)
    (calculation : context.framework.ReferenceCalibrationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .calibratedMeasurement := by
  have setupClaim := atomClaim context .setup .hornRadiometerSetup
    (by rfl) setup
  have calculationClaim := atomClaim context .calibrationCalculation
    .referenceCalibrationCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom calibrationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSetup, .supplyCalibrationCalculation,
        .deriveCalibratedMeasurement]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSetup .setup
        (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyCalibrationCalculation
        .calibrationCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveCalibratedMeasurement
        [.setup, .calibrationCalculation] .calibrated (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.setup, .calibrationCalculation] premises .setup
          .hornRadiometerSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.setup, .calibrationCalculation] premises .calibrationCalculation
          .referenceCalibrationCalculation (by simp) (by rfl)
      exact atomClaim context .calibrated .calibratedMeasurement
        (by rfl) (calculationFromPremises setupFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds calibrationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .calibratedMeasurement
    calibrationRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem contaminant_accounting_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.HornRadiometerSetup)
    (calibration : context.framework.ReferenceCalibrationCalculation)
    (accounting : context.framework.ForegroundAccountingCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .contaminantAccounting := by
  have calculationClaim := atomClaim context .accountingCalculation
    .foregroundAccountingCalculation (by rfl) accounting
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds accountingRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.calibratedMeasurement]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact calibrated_measurement_route_is_semantically_realized
      context setup calibration
  have stepsSound :
      argument.StepsSound context.interpretAtom accountingRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyForegroundAccountingCalculation, .deriveAccounting,
        .deriveReportedValues]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context
        .supplyForegroundAccountingCalculation .accountingCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveAccounting
        [.setup, .calibrated, .accountingCalculation] .accounting
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.setup, .calibrated, .accountingCalculation] premises .setup
          .hornRadiometerSetup (by simp) (by rfl)
      have calibratedFromPremises := atomOfPremise context
        [.setup, .calibrated, .accountingCalculation] premises .calibrated
          .calibratedMeasurement (by simp) (by rfl)
      have accountingFromPremises := atomOfPremise context
        [.setup, .calibrated, .accountingCalculation] premises
          .accountingCalculation .foregroundAccountingCalculation
            (by simp) (by rfl)
      rcases accountingFromPremises setupFromPremises
          calibratedFromPremises.2 with
        ⟨atmosphere, antenna, residual, separated, values⟩
      exact atomClaim context .accounting .calibratedAccounting
        (by rfl)
        ⟨setupFromPremises, calibratedFromPremises.2, atmosphere,
          antenna, residual, separated, values⟩
    · apply certifyPremiseAwareStep context .deriveReportedValues
        [.accounting] .reportedValues (by decide)
      intro premises
      have accountingFromPremises := atomOfPremise context
        [.accounting] premises .accounting .calibratedAccounting
          (by simp) (by rfl)
      exact atomClaim context .reportedValues .reportedAccountingValues
        (by rfl)
          (context.framework
            |>.established_accounting_retains_reported_temperature_values
              accountingFromPremises)
  exact certifyRoute context .contaminantAccounting accountingRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem residual_detection_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.HornRadiometerSetup)
    (calibration : context.framework.ReferenceCalibrationCalculation)
    (accounting : context.framework.ForegroundAccountingCalculation)
    (uncertainty : context.framework.ResidualUncertaintyCalculation)
    (robustness : context.framework.InstrumentAndSkyRobustnessCalculation)
    (interpretation :
      context.framework.ResidualDetectionInterpretationCalculation)
    (bridge : context.framework.ResidualDetectionBridgeCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .residualDetection := by
  have uncertaintyClaim := atomClaim context .uncertaintyCalculation
    .uncertaintyCalculation (by rfl) uncertainty
  have robustnessClaim := atomClaim context .robustnessCalculation
    .robustnessCalculation (by rfl) robustness
  have detectionCalculationClaim := atomClaim context .detectionCalculation
    .residualDetectionCalculation (by rfl) ⟨interpretation, bridge⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds detectionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.calibratedMeasurement, .contaminantAccounting]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact calibrated_measurement_route_is_semantically_realized
        context setup calibration
    · exact contaminant_accounting_route_is_semantically_realized
        context setup calibration accounting
  have stepsSound :
      argument.StepsSound context.interpretAtom detectionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyUncertaintyCalculation, .supplyRobustnessCalculation,
        .supplyResidualDetectionCalculation, .deriveResidualDetection,
        .deriveResidualModelEvidence, .deriveObservationTheoryEvidence]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyUncertaintyCalculation
        .uncertaintyCalculation (by decide) uncertaintyClaim
    · exact certifyPremiseFreeStep context .supplyRobustnessCalculation
        .robustnessCalculation (by decide) robustnessClaim
    · exact certifyPremiseFreeStep context
        .supplyResidualDetectionCalculation .detectionCalculation
          (by decide) detectionCalculationClaim
    · apply certifyPremiseAwareStep context .deriveResidualDetection
        [.accounting, .uncertaintyCalculation, .robustnessCalculation,
          .detectionCalculation] .detected (by decide)
      intro premises
      have retainedAccounting := atomOfPremise context
        [.accounting, .uncertaintyCalculation, .robustnessCalculation,
          .detectionCalculation] premises .accounting
            .calibratedAccounting (by simp) (by rfl)
      have uncertaintyFromPremises := atomOfPremise context
        [.accounting, .uncertaintyCalculation, .robustnessCalculation,
          .detectionCalculation] premises .uncertaintyCalculation
            .uncertaintyCalculation (by simp) (by rfl)
      have robustnessFromPremises := atomOfPremise context
        [.accounting, .uncertaintyCalculation, .robustnessCalculation,
          .detectionCalculation] premises .robustnessCalculation
            .robustnessCalculation (by simp) (by rfl)
      have detectionContracts := atomOfPremise context
        [.accounting, .uncertaintyCalculation, .robustnessCalculation,
          .detectionCalculation] premises .detectionCalculation
            .residualDetectionCalculation (by simp) (by rfl)
      rcases detectionContracts with
        ⟨interpretationFromPremises, bridgeFromPremises⟩
      have detection :=
        context.framework
          |>.retained_accounting_and_detection_contracts_establish_excess_background_detection
            retainedAccounting uncertaintyFromPremises
              robustnessFromPremises interpretationFromPremises
                bridgeFromPremises
      have operationalValue :=
        context.framework
          |>.retained_accounting_and_detection_contracts_record_residual_estimate
            retainedAccounting uncertaintyFromPremises
              robustnessFromPremises interpretationFromPremises
                bridgeFromPremises
      exact atomClaim context .detected .excessBackgroundDetected
        (by rfl) ⟨detection, operationalValue⟩
    · apply certifyPremiseAwareStep context .deriveResidualModelEvidence
        [.setup, .detected] .residualModelEvidence (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.setup, .detected] premises .setup .hornRadiometerSetup
          (by simp) (by rfl)
      have detectionFromPremises := atomOfPremise context
        [.setup, .detected] premises .detected .excessBackgroundDetected
          (by simp) (by rfl)
      have evidence :=
        context.framework.calibrated_detection_realizes_residual_evidence_transfer
          setupFromPremises detectionFromPremises.1
      exact atomClaim context .residualModelEvidence
        .residualModelSupported (by rfl) evidence.1
    · apply certifyPremiseAwareStep context
        .deriveObservationTheoryEvidence [.residualModelEvidence]
          .observationTheoryEvidence (by decide)
      intro premises
      have residualEvidenceFromPremises := atomOfPremise context
        [.residualModelEvidence] premises .residualModelEvidence
          .residualModelSupported (by simp) (by rfl)
      exact atomClaim context .observationTheoryEvidence
        .calibratedObservationTheorySupported (by rfl)
        (PhysicsLogic.Philosophy.Evidence.support_for_model_reaches_theory_only_through_explicit_transfer
          context.framework.toEvidenceSupportContext
          context.framework.excessAntennaTemperature
            .calibratedRadioObservation context.framework.zenithObservation
              context.framework.measurementRegime residualEvidenceFromPremises
                (context.framework.residual_model_support_transfers_to_calibrated_observation_theory))
  exact certifyRoute context .residualDetection detectionRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem sky_characterization_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.HornRadiometerSetup)
    (calibration : context.framework.ReferenceCalibrationCalculation)
    (accounting : context.framework.ForegroundAccountingCalculation)
    (uncertainty : context.framework.ResidualUncertaintyCalculation)
    (robustness : context.framework.InstrumentAndSkyRobustnessCalculation)
    (interpretation :
      context.framework.ResidualDetectionInterpretationCalculation)
    (bridge : context.framework.ResidualDetectionBridgeCalculation)
    (skyCalculation : context.framework.SkyCharacterizationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .skyCharacterization := by
  have calculationClaim := atomClaim context .skyCalculation
    .skyCharacterizationCalculation (by rfl) skyCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds skyRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.residualDetection, .calibratedMeasurement, .contaminantAccounting]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact residual_detection_route_is_semantically_realized context setup
        calibration accounting uncertainty robustness interpretation bridge
    · exact calibrated_measurement_route_is_semantically_realized
        context setup calibration
    · exact contaminant_accounting_route_is_semantically_realized
        context setup calibration accounting
  have stepsSound :
      argument.StepsSound context.interpretAtom skyRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplySkyCharacterizationCalculation,
        .deriveSkyCharacterization]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context
        .supplySkyCharacterizationCalculation .skyCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveSkyCharacterization
        [.detected, .skyCalculation] .skyResult (by decide)
      intro premises
      have detectionFromPremises := atomOfPremise context
        [.detected, .skyCalculation] premises .detected
          .excessBackgroundDetected (by simp) (by rfl)
      have skyCalculationFromPremises := atomOfPremise context
        [.detected, .skyCalculation] premises .skyCalculation
          .skyCharacterizationCalculation (by simp) (by rfl)
      have detected :=
        context.framework.toCalibratedResidualBackgroundContext
          |>.established_detection_exposes_background_detection
            detectionFromPremises.1
      exact atomClaim context .skyResult .skyCharacterization
        (by rfl)
        (context.framework
          |>.detected_excess_and_checks_establish_sky_characterization
            detected skyCalculationFromPremises)
  exact certifyRoute context .skyCharacterization skyRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem proof_stage_spectrum_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.HornRadiometerSetup)
    (calibration : context.framework.ReferenceCalibrationCalculation)
    (accounting : context.framework.ForegroundAccountingCalculation)
    (uncertainty : context.framework.ResidualUncertaintyCalculation)
    (robustness : context.framework.InstrumentAndSkyRobustnessCalculation)
    (interpretation :
      context.framework.ResidualDetectionInterpretationCalculation)
    (bridge : context.framework.ResidualDetectionBridgeCalculation)
    (spectrumCalculation :
      context.framework.ProofStageSpectralExclusionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .proofStageSpectrum := by
  have calculationClaim := atomClaim context .spectrumCalculation
    .proofStageSpectrumCalculation (by rfl) spectrumCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds spectrumRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.residualDetection, .calibratedMeasurement, .contaminantAccounting]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact residual_detection_route_is_semantically_realized context setup
        calibration accounting uncertainty robustness interpretation bridge
    · exact calibrated_measurement_route_is_semantically_realized
        context setup calibration
    · exact contaminant_accounting_route_is_semantically_realized
        context setup calibration accounting
  have stepsSound :
      argument.StepsSound context.interpretAtom spectrumRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyProofStageSpectrumCalculation,
        .deriveRadioSourceExclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context
        .supplyProofStageSpectrumCalculation .spectrumCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveRadioSourceExclusion
        [.detected, .spectrumCalculation] .spectrumResult (by decide)
      intro premises
      have detectionFromPremises := atomOfPremise context
        [.detected, .spectrumCalculation] premises .detected
          .excessBackgroundDetected (by simp) (by rfl)
      have spectrumCalculationFromPremises := atomOfPremise context
        [.detected, .spectrumCalculation] premises .spectrumCalculation
          .proofStageSpectrumCalculation (by simp) (by rfl)
      have detected :=
        context.framework.toCalibratedResidualBackgroundContext
          |>.established_detection_exposes_background_detection
            detectionFromPremises.1
      exact atomClaim context .spectrumResult .knownRadioSourcesExcluded
        (by rfl)
        (context.framework
          |>.proof_note_spectrum_excludes_known_radio_sources
            detected spectrumCalculationFromPremises)
  exact certifyRoute context .proofStageSpectrum spectrumRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

/-- The source-map spectrum atom cannot silently drop the note-added-in-proof
404/4080 Mc/s and `lambda^0.7` formula package. -/
theorem proof_stage_spectrum_atom_retains_reported_formula
    (context : SemanticContext T)
    (spectrum : context.interpretAtom .knownRadioSourcesExcluded) :
    context.framework.ProofStageSpectrumFormulaAt :=
  context.framework.proof_stage_exclusion_retains_reported_spectrum_formula
    spectrum

theorem tentative_companion_explanation_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.HornRadiometerSetup)
    (calibration : context.framework.ReferenceCalibrationCalculation)
    (accounting : context.framework.ForegroundAccountingCalculation)
    (uncertainty : context.framework.ResidualUncertaintyCalculation)
    (robustness : context.framework.InstrumentAndSkyRobustnessCalculation)
    (interpretation :
      context.framework.ResidualDetectionInterpretationCalculation)
    (bridge : context.framework.ResidualDetectionBridgeCalculation)
    (possible :
      context.framework.companionCosmologicalExplanationPossibleAt
        context.framework.excessAntennaTemperature
          context.framework.measurementRegime) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .tentativeCompanionExplanation := by
  have possibleClaim := atomClaim context .companionPossible
    .companionExplanationPossible (by rfl) possible
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds explanationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.residualDetection, .calibratedMeasurement, .contaminantAccounting]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact residual_detection_route_is_semantically_realized context setup
        calibration accounting uncertainty robustness interpretation bridge
    · exact calibrated_measurement_route_is_semantically_realized
        context setup calibration
    · exact contaminant_accounting_route_is_semantically_realized
        context setup calibration accounting
  have stepsSound :
      argument.StepsSound context.interpretAtom explanationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCompanionPossibility, .deriveTentativeExplanation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .stateCompanionPossibility
        .companionPossible (by decide) possibleClaim
    · apply certifyPremiseAwareStep context .deriveTentativeExplanation
        [.detected, .companionPossible] .companionResult (by decide)
      intro premises
      have detectionFromPremises := atomOfPremise context
        [.detected, .companionPossible] premises .detected
          .excessBackgroundDetected (by simp) (by rfl)
      have possibleFromPremises := atomOfPremise context
        [.detected, .companionPossible] premises .companionPossible
          .companionExplanationPossible (by simp) (by rfl)
      have detected :=
        context.framework.toCalibratedResidualBackgroundContext
          |>.established_detection_exposes_background_detection
            detectionFromPremises.1
      exact atomClaim context .companionResult
        .tentativeCompanionExplanation (by rfl)
        (context.framework
          |>.detected_residual_retains_tentative_companion_explanation
            detected possibleFromPremises)
  exact certifyRoute context .tentativeCompanionExplanation
    explanationRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem complete_paper_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.HornRadiometerSetup)
    (calibration : context.framework.ReferenceCalibrationCalculation)
    (accounting : context.framework.ForegroundAccountingCalculation)
    (uncertainty : context.framework.ResidualUncertaintyCalculation)
    (robustness : context.framework.InstrumentAndSkyRobustnessCalculation)
    (interpretation :
      context.framework.ResidualDetectionInterpretationCalculation)
    (bridge : context.framework.ResidualDetectionBridgeCalculation)
    (skyCalculation : context.framework.SkyCharacterizationCalculation)
    (spectrumCalculation :
      context.framework.ProofStageSpectralExclusionCalculation)
    (possible :
      context.framework.companionCosmologicalExplanationPossibleAt
        context.framework.excessAntennaTemperature
          context.framework.measurementRegime) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completePaper := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.calibratedMeasurement, .contaminantAccounting, .residualDetection,
        .skyCharacterization, .proofStageSpectrum,
        .tentativeCompanionExplanation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact calibrated_measurement_route_is_semantically_realized
        context setup calibration
    · exact contaminant_accounting_route_is_semantically_realized
        context setup calibration accounting
    · exact residual_detection_route_is_semantically_realized context setup
        calibration accounting uncertainty robustness interpretation bridge
    · exact sky_characterization_route_is_semantically_realized context setup
        calibration accounting uncertainty robustness interpretation bridge
          skyCalculation
    · exact proof_stage_spectrum_route_is_semantically_realized context setup
        calibration accounting uncertainty robustness interpretation bridge
          spectrumCalculation
    · exact tentative_companion_explanation_route_is_semantically_realized
        context setup calibration accounting uncertainty robustness
          interpretation bridge possible
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom [.deriveCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareStep context .deriveCompleteResult
      [.calibrated, .accounting, .detected, .residualModelEvidence,
        .observationTheoryEvidence, .skyResult, .spectrumResult,
        .companionResult] .completeResult (by decide)
    intro premises
    have calibratedFromPremises := atomOfPremise context
      [.calibrated, .accounting, .detected, .residualModelEvidence,
        .observationTheoryEvidence, .skyResult, .spectrumResult,
        .companionResult] premises .calibrated .calibratedMeasurement
          (by simp) (by rfl)
    have accountingFromPremises := atomOfPremise context
      [.calibrated, .accounting, .detected, .residualModelEvidence,
        .observationTheoryEvidence, .skyResult, .spectrumResult,
        .companionResult] premises .accounting .calibratedAccounting
          (by simp) (by rfl)
    have detectionFromPremises := atomOfPremise context
      [.calibrated, .accounting, .detected, .residualModelEvidence,
        .observationTheoryEvidence, .skyResult, .spectrumResult,
        .companionResult] premises .detected .excessBackgroundDetected
          (by simp) (by rfl)
    have residualEvidenceFromPremises := atomOfPremise context
      [.calibrated, .accounting, .detected, .residualModelEvidence,
        .observationTheoryEvidence, .skyResult, .spectrumResult,
        .companionResult] premises .residualModelEvidence
          .residualModelSupported (by simp) (by rfl)
    have theoryEvidenceFromPremises := atomOfPremise context
      [.calibrated, .accounting, .detected, .residualModelEvidence,
        .observationTheoryEvidence, .skyResult, .spectrumResult,
        .companionResult] premises .observationTheoryEvidence
          .calibratedObservationTheorySupported (by simp) (by rfl)
    have skyFromPremises := atomOfPremise context
      [.calibrated, .accounting, .detected, .residualModelEvidence,
        .observationTheoryEvidence, .skyResult, .spectrumResult,
        .companionResult] premises .skyResult .skyCharacterization
          (by simp) (by rfl)
    have spectrumFromPremises := atomOfPremise context
      [.calibrated, .accounting, .detected, .residualModelEvidence,
        .observationTheoryEvidence, .skyResult, .spectrumResult,
        .companionResult] premises .spectrumResult
          .knownRadioSourcesExcluded (by simp) (by rfl)
    have explanationFromPremises := atomOfPremise context
      [.calibrated, .accounting, .detected, .residualModelEvidence,
        .observationTheoryEvidence, .skyResult, .spectrumResult,
        .companionResult] premises .companionResult
          .tentativeCompanionExplanation (by simp) (by rfl)
    exact atomClaim context .completeResult .completePaperResult
      (by rfl)
      (context.framework
        |>.independent_routes_establish_complete_penzias_wilson_result
          calibratedFromPremises accountingFromPremises
            detectionFromPremises.1 detectionFromPremises.2
              ⟨residualEvidenceFromPremises, theoryEvidenceFromPremises⟩
                skyFromPremises spectrumFromPremises explanationFromPremises)
  exact certifyRoute context .completePaper completeRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

/-- Raw paper-local inputs construct every Penzias-Wilson route in order. -/
theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (setup : context.framework.HornRadiometerSetup)
    (calibration : context.framework.ReferenceCalibrationCalculation)
    (accounting : context.framework.ForegroundAccountingCalculation)
    (uncertainty : context.framework.ResidualUncertaintyCalculation)
    (robustness : context.framework.InstrumentAndSkyRobustnessCalculation)
    (interpretation :
      context.framework.ResidualDetectionInterpretationCalculation)
    (bridge : context.framework.ResidualDetectionBridgeCalculation)
    (skyCalculation : context.framework.SkyCharacterizationCalculation)
    (spectrumCalculation :
      context.framework.ProofStageSpectralExclusionCalculation)
    (possible :
      context.framework.companionCosmologicalExplanationPossibleAt
        context.framework.excessAntennaTemperature
          context.framework.measurementRegime) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  intro routeId _
  cases routeId with
  | calibratedMeasurement =>
      exact calibrated_measurement_route_is_semantically_realized
        context setup calibration
  | contaminantAccounting =>
      exact contaminant_accounting_route_is_semantically_realized
        context setup calibration accounting
  | residualDetection =>
      exact residual_detection_route_is_semantically_realized context setup
        calibration accounting uncertainty robustness interpretation bridge
  | skyCharacterization =>
      exact sky_characterization_route_is_semantically_realized context setup
        calibration accounting uncertainty robustness interpretation bridge
          skyCalculation
  | proofStageSpectrum =>
      exact proof_stage_spectrum_route_is_semantically_realized context setup
        calibration accounting uncertainty robustness interpretation bridge
          spectrumCalculation
  | tentativeCompanionExplanation =>
      exact tentative_companion_explanation_route_is_semantically_realized
        context setup calibration accounting uncertainty robustness
          interpretation bridge possible
  | completePaper =>
      exact complete_paper_route_is_semantically_realized context setup
        calibration accounting uncertainty robustness interpretation bridge
          skyCalculation spectrumCalculation possible

/-- No completed route certificate is needed to cover a route identifier. -/
theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (setup : context.framework.HornRadiometerSetup)
    (calibration : context.framework.ReferenceCalibrationCalculation)
    (accounting : context.framework.ForegroundAccountingCalculation)
    (uncertainty : context.framework.ResidualUncertaintyCalculation)
    (robustness : context.framework.InstrumentAndSkyRobustnessCalculation)
    (interpretation :
      context.framework.ResidualDetectionInterpretationCalculation)
    (bridge : context.framework.ResidualDetectionBridgeCalculation)
    (skyCalculation : context.framework.SkyCharacterizationCalculation)
    (spectrumCalculation :
      context.framework.ProofStageSpectralExclusionCalculation)
    (possible :
      context.framework.companionCosmologicalExplanationPossibleAt
        context.framework.excessAntennaTemperature
          context.framework.measurementRegime) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified context.interpretAtom routeId := by
  have routesCertified :=
    all_routes_are_semantically_realizable context setup calibration
      accounting uncertainty robustness interpretation bridge skyCalculation
        spectrumCalculation possible
  intro routeId
  exact routesCertified routeId (by cases routeId <;> native_decide)

end SemanticContext

end PhysicsLogic.Papers.PenziasWilson1965
