import PhysicsLogic.Logic.Semantics
import PhysicsLogic.Papers.WuEtAl1957
import PhysicsLogic.Papers.WuEtAl1957.SourceMap

/-!
# Semantic Coverage for Wu et al. 1957

Every source-map atom receives proposition-valued paper-local semantics and
every declared route has a checked semantic realization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.WuEtAl1957

open PhysicsLogic.Logic

structure SemanticContext (T : Wu1957Types) where
  framework : WuExperimentFramework T

namespace SemanticContext

variable {T : Wu1957Types}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .experimentAndDecaySetup => context.framework.ExperimentAndDecaySetup
  | .decayClassificationCalculation =>
      context.framework.DecayClassificationCalculation
  | .establishedExperimentAndDecaySetup =>
      context.framework.EstablishedExperimentAndDecaySetup
  | .gammaPolarizationCalibrationCalculation =>
      context.framework.GammaPolarizationCalibrationCalculation
  | .establishedPolarizationCalibration =>
      context.framework.EstablishedPolarizationCalibration
  | .printedGammaFigureAnisotropy =>
      context.framework.figureTwoCountReadout
        |>.PrintedGammaAnisotropyFigureAt
  | .betaAsymmetryObservationCalculation =>
      context.framework.BetaAsymmetryObservationCalculation
  | .establishedBetaAsymmetry =>
      context.framework.EstablishedBetaAsymmetry
  | .printedBetaFieldReversalFigure =>
      context.framework.figureTwoCountReadout
        |>.PrintedBetaFieldReversalFigureAt
  | .controlObservationCalculation =>
      context.framework.ControlObservationCalculation
  | .nullUnpolarizedControlReadouts =>
      context.framework.figureTwoCountReadout
        |>.NullUnpolarizedControlReadoutsAt
  | .artifactExclusionCalculation =>
      context.framework.ArtifactExclusionCalculation
  | .establishedArtifactControls =>
      context.framework.EstablishedArtifactControls
  | .parityConservationPredictionCalculation =>
      context.framework.ParityConservationPredictionCalculation
  | .parityViolationInterpretationCalculation =>
      context.framework.ParityViolationInterpretationCalculation
  | .establishedParityViolation =>
      context.framework.EstablishedParityViolation
  | .asymmetryParameterCalculation =>
      context.framework.AsymmetryParameterCalculation
  | .printedAsymmetryParameterFormula =>
      context.framework.PrintedAsymmetryParameterFormula
  | .signedAsymmetryCoefficientResult =>
      context.framework.SignedAsymmetryCoefficientResult
  | .parameterPrecisionAssessment =>
      context.framework.ParameterPrecisionAssessment
  | .establishedParameterEstimate =>
      context.framework.EstablishedParameterEstimate
  | .tensorCouplingSignCalculation =>
      context.framework.TensorCouplingSignCalculation
  | .importedChargeConjugationInputs =>
      context.framework.ImportedChargeConjugationInputs
  | .chargeConjugationCalculation =>
      context.framework.ChargeConjugationCalculation
  | .experimentalScopeAssessment =>
      context.framework.ExperimentalScopeAssessment
  | .establishedDiscreteSymmetryScope =>
      context.framework.EstablishedDiscreteSymmetryScope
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
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup : argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  PaperArgument.formula_eval_of_claimHolds
    argument context.interpretAtom id (.atom atom)
      formulaLookup (premises id membership)

private theorem atomOfPremiseIn
    (context : SemanticContext T)
    {premiseIds : List ClaimId}
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup : argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  atomOfPremise context premiseIds premises id atom membership formulaLookup

private theorem certifyPremiseAwareAtomStep
    (context : SemanticContext T)
    (id : StepId) (premiseIds : List ClaimId)
    (conclusion : ClaimId) (atom : Atom)
    (stepLookup :
      argument.stepRule? id = some (premiseIds, conclusion))
    (formulaLookup :
      argument.claimFormula? conclusion = some (.atom atom))
    (derive :
      argument.ClaimsHold context.interpretAtom premiseIds ->
        context.interpretAtom atom) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premiseIds conclusion
      (by decide) stepLookup (fun premises =>
        atomClaim context conclusion atom formulaLookup (derive premises))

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

theorem selected_decay_and_test_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.ExperimentAndDecaySetup)
    (classification : context.framework.DecayClassificationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .selectedDecayAndTest := by
  have setupClaim := atomClaim context .experimentSetup
    .experimentAndDecaySetup (by rfl) setup
  have calculationClaim := atomClaim context .decayClassification
    .decayClassificationCalculation (by rfl) classification
  have stepsSound :
      argument.StepsSound context.interpretAtom selectedTestRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateExperimentSetup, .supplyDecayClassification,
        .deriveSelectedTest]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateExperimentSetup
        .experimentSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyDecayClassification
        .decayClassification (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveSelectedTest
        [.experimentSetup, .decayClassification]
        .selectedTest .establishedExperimentAndDecaySetup
          (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .experimentSetup .experimentAndDecaySetup (by simp) (by rfl)
      have selectedClassification := atomOfPremiseIn context premises
        .decayClassification .decayClassificationCalculation
          (by simp) (by rfl)
      exact context.framework.selected_decay_and_test_setup_are_established
        selectedSetup selectedClassification
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds selectedTestRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .selectedDecayAndTest selectedTestRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem polarization_calibration_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.ExperimentAndDecaySetup)
    (classification : context.framework.DecayClassificationCalculation)
    (calibration :
      context.framework.GammaPolarizationCalibrationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .polarizationCalibration := by
  have selectedCertificate :=
    selected_decay_and_test_route_is_semantically_realized
      context setup classification
  have calculationClaim := atomClaim context .calibrationCalculation
    .gammaPolarizationCalibrationCalculation (by rfl) calibration
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds calibrationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.selectedDecayAndTest]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact selectedCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom calibrationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyPolarizationCalibration, .deriveCalibratedPolarization,
        .retainGammaFigureFormula]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyPolarizationCalibration
        .calibrationCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context
        .deriveCalibratedPolarization
        [.selectedTest, .calibrationCalculation]
        .calibratedPolarization .establishedPolarizationCalibration
          (by decide) (by rfl)
      intro premises
      have selectedTest := atomOfPremiseIn context premises
        .selectedTest .establishedExperimentAndDecaySetup
          (by simp) (by rfl)
      have selectedCalibration := atomOfPremiseIn context premises
        .calibrationCalculation .gammaPolarizationCalibrationCalculation
          (by simp) (by rfl)
      exact ⟨selectedTest, selectedCalibration selectedTest⟩
    · apply certifyPremiseAwareAtomStep context
        .retainGammaFigureFormula [.calibratedPolarization]
        .gammaFigureFormula .printedGammaFigureAnisotropy
          (by decide) (by rfl)
      intro premises
      have selectedCalibration := atomOfPremiseIn context premises
        .calibratedPolarization .establishedPolarizationCalibration
          (by simp) (by rfl)
      exact context.framework
        |>.polarization_calibration_retains_figure_two_gamma_quotient
          selectedCalibration.2
  exact certifyRoute context .polarizationCalibration calibrationRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem beta_asymmetry_observation_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.ExperimentAndDecaySetup)
    (classification : context.framework.DecayClassificationCalculation)
    (calibration :
      context.framework.GammaPolarizationCalibrationCalculation)
    (observation : context.framework.BetaAsymmetryObservationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .betaAsymmetryObservation := by
  have calibrationCertificate :=
    polarization_calibration_route_is_semantically_realized
      context setup classification calibration
  have selectedCertificate :=
    selected_decay_and_test_route_is_semantically_realized
      context setup classification
  have calculationClaim := atomClaim context .asymmetryCalculation
    .betaAsymmetryObservationCalculation (by rfl) observation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds asymmetryRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.polarizationCalibration, .selectedDecayAndTest]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact calibrationCertificate
    · exact selectedCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom asymmetryRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyBetaObservation, .deriveBetaAsymmetry,
        .retainBetaFigureFormula]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyBetaObservation
        .asymmetryCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveBetaAsymmetry
        [.calibratedPolarization, .gammaFigureFormula,
          .asymmetryCalculation]
        .betaAsymmetry .establishedBetaAsymmetry (by decide) (by rfl)
      intro premises
      have selectedCalibration := atomOfPremiseIn context premises
        .calibratedPolarization .establishedPolarizationCalibration
          (by simp) (by rfl)
      have selectedObservation := atomOfPremiseIn context premises
        .asymmetryCalculation .betaAsymmetryObservationCalculation
          (by simp) (by rfl)
      have gammaFormula := atomOfPremiseIn context premises
        .gammaFigureFormula .printedGammaFigureAnisotropy
          (by simp) (by rfl)
      have calibratedFigure :
          context.framework.EstablishedPolarizationCalibration ∧
            context.framework.figureTwoCountReadout.PrintedGammaAnisotropyFigureAt :=
        ⟨selectedCalibration, gammaFormula⟩
      exact context.framework
        |>.beta_record_establishes_time_correlated_directional_asymmetry
          calibratedFigure.1 selectedObservation
    · apply certifyPremiseAwareAtomStep context .retainBetaFigureFormula
        [.betaAsymmetry] .betaFigureFormula .printedBetaFieldReversalFigure
          (by decide) (by rfl)
      intro premises
      have selectedAsymmetry := atomOfPremiseIn context premises
        .betaAsymmetry .establishedBetaAsymmetry
          (by simp) (by rfl)
      exact context.framework
        |>.beta_asymmetry_retains_figure_two_field_reversal
          selectedAsymmetry
  exact certifyRoute context .betaAsymmetryObservation asymmetryRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem artifact_controls_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.ExperimentAndDecaySetup)
    (classification : context.framework.DecayClassificationCalculation)
    (calibration :
      context.framework.GammaPolarizationCalibrationCalculation)
    (observation : context.framework.BetaAsymmetryObservationCalculation)
    (controlObservations : context.framework.ControlObservationCalculation)
    (artifactExclusion : context.framework.ArtifactExclusionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .artifactControls := by
  have asymmetryCertificate :=
    beta_asymmetry_observation_route_is_semantically_realized
      context setup classification calibration observation
  have calibrationCertificate :=
    polarization_calibration_route_is_semantically_realized
      context setup classification calibration
  have selectedCertificate :=
    selected_decay_and_test_route_is_semantically_realized
      context setup classification
  have controlClaim := atomClaim context .controlCalculation
    .controlObservationCalculation (by rfl) controlObservations
  have exclusionClaim := atomClaim context .artifactCalculation
    .artifactExclusionCalculation (by rfl) artifactExclusion
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds controlsRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.betaAsymmetryObservation, .polarizationCalibration,
        .selectedDecayAndTest]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact asymmetryCertificate
    · exact calibrationCertificate
    · exact selectedCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom controlsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyControlObservations, .retainNullControlFormula,
        .supplyArtifactExclusion,
        .deriveArtifactControls]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyControlObservations
        .controlCalculation (by decide) controlClaim
    · apply certifyPremiseAwareAtomStep context .retainNullControlFormula
        [.betaAsymmetry, .controlCalculation]
        .nullControlFormula .nullUnpolarizedControlReadouts
          (by decide) (by rfl)
      intro premises
      have selectedAsymmetry := atomOfPremiseIn context premises
        .betaAsymmetry .establishedBetaAsymmetry (by simp) (by rfl)
      have selectedControls := atomOfPremiseIn context premises
        .controlCalculation .controlObservationCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.artifact_observations_retain_both_null_control_readouts
          (selectedControls selectedAsymmetry)
    · exact certifyPremiseFreeStep context .supplyArtifactExclusion
        .artifactCalculation (by decide) exclusionClaim
    · apply certifyPremiseAwareAtomStep context .deriveArtifactControls
        [.betaAsymmetry, .betaFigureFormula, .controlCalculation,
          .nullControlFormula, .artifactCalculation]
        .artifactControls .establishedArtifactControls (by decide) (by rfl)
      intro premises
      have selectedAsymmetry := atomOfPremiseIn context premises
        .betaAsymmetry .establishedBetaAsymmetry (by simp) (by rfl)
      have selectedControls := atomOfPremiseIn context premises
        .controlCalculation .controlObservationCalculation
          (by simp) (by rfl)
      have selectedExclusion := atomOfPremiseIn context premises
        .artifactCalculation .artifactExclusionCalculation
          (by simp) (by rfl)
      have betaFigure := atomOfPremiseIn context premises
        .betaFigureFormula .printedBetaFieldReversalFigure
          (by simp) (by rfl)
      have nullControls := atomOfPremiseIn context premises
        .nullControlFormula .nullUnpolarizedControlReadouts
          (by simp) (by rfl)
      have controlledFigures :
          context.framework.figureTwoCountReadout.PrintedBetaFieldReversalFigureAt ∧
            context.framework.figureTwoCountReadout.NullUnpolarizedControlReadoutsAt :=
        ⟨betaFigure, nullControls⟩
      have sourceControlObservations :
          context.framework.ControlObservationCalculation ∧
            context.framework.figureTwoCountReadout.NullUnpolarizedControlReadoutsAt :=
        ⟨selectedControls, controlledFigures.2⟩
      exact context.framework
        |>.reversal_and_unpolarized_specimens_exclude_selected_artifacts
          selectedAsymmetry sourceControlObservations.1 selectedExclusion
  exact certifyRoute context .artifactControls controlsRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem parity_violation_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.ExperimentAndDecaySetup)
    (classification : context.framework.DecayClassificationCalculation)
    (calibration :
      context.framework.GammaPolarizationCalibrationCalculation)
    (observation : context.framework.BetaAsymmetryObservationCalculation)
    (controlObservations : context.framework.ControlObservationCalculation)
    (artifactExclusion : context.framework.ArtifactExclusionCalculation)
    (prediction :
      context.framework.ParityConservationPredictionCalculation)
    (interpretation :
      context.framework.ParityViolationInterpretationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .parityViolation := by
  have selectedCertificate :=
    selected_decay_and_test_route_is_semantically_realized
      context setup classification
  have asymmetryCertificate :=
    beta_asymmetry_observation_route_is_semantically_realized
      context setup classification calibration observation
  have calibrationCertificate :=
    polarization_calibration_route_is_semantically_realized
      context setup classification calibration
  have controlsCertificate :=
    artifact_controls_route_is_semantically_realized
      context setup classification calibration observation
        controlObservations artifactExclusion
  have predictionClaim := atomClaim context .parityPrediction
    .parityConservationPredictionCalculation (by rfl) prediction
  have interpretationClaim := atomClaim context .parityInterpretation
    .parityViolationInterpretationCalculation (by rfl) interpretation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds parityRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.artifactControls, .betaAsymmetryObservation,
        .polarizationCalibration, .selectedDecayAndTest]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact controlsCertificate
    · exact asymmetryCertificate
    · exact calibrationCertificate
    · exact selectedCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom parityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyParityPrediction, .supplyParityInterpretation,
        .deriveParityViolation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyParityPrediction
        .parityPrediction (by decide) predictionClaim
    · exact certifyPremiseFreeStep context .supplyParityInterpretation
        .parityInterpretation (by decide) interpretationClaim
    · apply certifyPremiseAwareAtomStep context .deriveParityViolation
        [.artifactControls, .parityPrediction, .parityInterpretation]
        .parityViolation .establishedParityViolation (by decide) (by rfl)
      intro premises
      have selectedControls := atomOfPremiseIn context premises
        .artifactControls .establishedArtifactControls (by simp) (by rfl)
      have selectedPrediction := atomOfPremiseIn context premises
        .parityPrediction .parityConservationPredictionCalculation
          (by simp) (by rfl)
      have selectedInterpretation := atomOfPremiseIn context premises
        .parityInterpretation .parityViolationInterpretationCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.controlled_asymmetry_establishes_beta_decay_parity_violation
          selectedControls selectedPrediction selectedInterpretation
  exact certifyRoute context .parityViolation parityRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem rough_parameter_estimate_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.ExperimentAndDecaySetup)
    (classification : context.framework.DecayClassificationCalculation)
    (calibration :
      context.framework.GammaPolarizationCalibrationCalculation)
    (observation : context.framework.BetaAsymmetryObservationCalculation)
    (calculation : context.framework.AsymmetryParameterCalculation)
    (precision : context.framework.ParameterPrecisionAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .roughParameterEstimate := by
  have asymmetryCertificate :=
    beta_asymmetry_observation_route_is_semantically_realized
      context setup classification calibration observation
  have calibrationCertificate :=
    polarization_calibration_route_is_semantically_realized
      context setup classification calibration
  have selectedCertificate :=
    selected_decay_and_test_route_is_semantically_realized
      context setup classification
  have calculationClaim := atomClaim context .parameterCalculation
    .asymmetryParameterCalculation (by rfl) calculation
  have scopeClaim := atomClaim context .precisionScope
    .parameterPrecisionAssessment (by rfl) precision
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds parameterRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.betaAsymmetryObservation, .polarizationCalibration,
        .selectedDecayAndTest]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact asymmetryCertificate
    · exact calibrationCertificate
    · exact selectedCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom parameterRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyParameterCalculation, .retainParameterFormula,
        .deriveSignedCoefficientInference,
        .retainPrecisionScope, .deriveParameterEstimate]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyParameterCalculation
        .parameterCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .retainParameterFormula
        [.betaAsymmetry, .parameterCalculation]
        .parameterFormula .printedAsymmetryParameterFormula
          (by decide) (by rfl)
      intro premises
      have selectedAsymmetry := atomOfPremiseIn context premises
        .betaAsymmetry .establishedBetaAsymmetry (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .parameterCalculation .asymmetryParameterCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.asymmetry_parameter_calculation_retains_printed_formula
          selectedAsymmetry selectedCalculation
    · apply certifyPremiseAwareAtomStep context
        .deriveSignedCoefficientInference
        [.betaAsymmetry, .parameterFormula]
        .signedCoefficientInference .signedAsymmetryCoefficientResult
          (by decide) (by rfl)
      intro premises
      have selectedAsymmetry := atomOfPremiseIn context premises
        .betaAsymmetry .establishedBetaAsymmetry (by simp) (by rfl)
      have selectedFormula := atomOfPremiseIn context premises
        .parameterFormula .printedAsymmetryParameterFormula
          (by simp) (by rfl)
      exact context.framework
        |>.negative_alpha_and_positive_polarization_force_negative_signed_beta
          selectedAsymmetry selectedFormula
    · exact certifyPremiseFreeStep context .retainPrecisionScope
        .precisionScope (by decide) scopeClaim
    · apply certifyPremiseAwareAtomStep context .deriveParameterEstimate
        [.betaAsymmetry, .parameterCalculation, .parameterFormula,
          .signedCoefficientInference, .precisionScope]
        .parameterEstimate .establishedParameterEstimate
          (by decide) (by rfl)
      intro premises
      have selectedAsymmetry := atomOfPremiseIn context premises
        .betaAsymmetry .establishedBetaAsymmetry (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .parameterCalculation .asymmetryParameterCalculation
          (by simp) (by rfl)
      have selectedFormula := atomOfPremiseIn context premises
        .parameterFormula .printedAsymmetryParameterFormula
          (by simp) (by rfl)
      have selectedSignedCoefficients := atomOfPremiseIn context premises
        .signedCoefficientInference .signedAsymmetryCoefficientResult
          (by simp) (by rfl)
      have selectedPrecision := atomOfPremiseIn context premises
        .precisionScope .parameterPrecisionAssessment (by simp) (by rfl)
      exact context.framework
        |>.rough_alpha_and_beta_estimates_retain_missing_exact_evaluation
          selectedAsymmetry selectedCalculation selectedFormula
            selectedSignedCoefficients selectedPrecision
  exact certifyRoute context .roughParameterEstimate parameterRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem discrete_symmetry_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.ExperimentAndDecaySetup)
    (classification : context.framework.DecayClassificationCalculation)
    (calibration :
      context.framework.GammaPolarizationCalibrationCalculation)
    (observation : context.framework.BetaAsymmetryObservationCalculation)
    (controlObservations : context.framework.ControlObservationCalculation)
    (artifactExclusion : context.framework.ArtifactExclusionCalculation)
    (prediction :
      context.framework.ParityConservationPredictionCalculation)
    (interpretation :
      context.framework.ParityViolationInterpretationCalculation)
    (couplings : context.framework.TensorCouplingSignCalculation)
    (imported : context.framework.ImportedChargeConjugationInputs)
    (charge : context.framework.ChargeConjugationCalculation)
    (scope : context.framework.ExperimentalScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .discreteSymmetryScope := by
  have parityCertificate :=
    parity_violation_route_is_semantically_realized
      context setup classification calibration observation
        controlObservations artifactExclusion prediction interpretation
  have selectedCertificate :=
    selected_decay_and_test_route_is_semantically_realized
      context setup classification
  have asymmetryCertificate :=
    beta_asymmetry_observation_route_is_semantically_realized
      context setup classification calibration observation
  have controlsCertificate :=
    artifact_controls_route_is_semantically_realized
      context setup classification calibration observation
        controlObservations artifactExclusion
  have calibrationCertificate :=
    polarization_calibration_route_is_semantically_realized
      context setup classification calibration
  have couplingClaim := atomClaim context .couplingCalculation
    .tensorCouplingSignCalculation (by rfl) couplings
  have importedClaim := atomClaim context .chargeInputs
    .importedChargeConjugationInputs (by rfl) imported
  have chargeClaim := atomClaim context .chargeCalculation
    .chargeConjugationCalculation (by rfl) charge
  have scopeClaim := atomClaim context .openExperimentalScope
    .experimentalScopeAssessment (by rfl) scope
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds discreteRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.parityViolation, .artifactControls, .betaAsymmetryObservation,
        .polarizationCalibration, .selectedDecayAndTest]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact parityCertificate
    · exact controlsCertificate
    · exact asymmetryCertificate
    · exact calibrationCertificate
    · exact selectedCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom discreteRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyCouplingCalculation, .stateImportedChargeInputs,
        .supplyChargeCalculation, .retainOpenExperimentalScope,
        .deriveDiscreteSymmetryScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyCouplingCalculation
        .couplingCalculation (by decide) couplingClaim
    · exact certifyPremiseFreeStep context .stateImportedChargeInputs
        .chargeInputs (by decide) importedClaim
    · exact certifyPremiseFreeStep context .supplyChargeCalculation
        .chargeCalculation (by decide) chargeClaim
    · exact certifyPremiseFreeStep context .retainOpenExperimentalScope
        .openExperimentalScope (by decide) scopeClaim
    · apply certifyPremiseAwareAtomStep context
        .deriveDiscreteSymmetryScope
        [.parityViolation, .couplingCalculation, .chargeInputs,
          .chargeCalculation, .openExperimentalScope]
        .discreteSymmetryScope .establishedDiscreteSymmetryScope
          (by decide) (by rfl)
      intro premises
      have selectedParity := atomOfPremiseIn context premises
        .parityViolation .establishedParityViolation (by simp) (by rfl)
      have selectedCouplings := atomOfPremiseIn context premises
        .couplingCalculation .tensorCouplingSignCalculation
          (by simp) (by rfl)
      have selectedImported := atomOfPremiseIn context premises
        .chargeInputs .importedChargeConjugationInputs (by simp) (by rfl)
      have selectedCharge := atomOfPremiseIn context premises
        .chargeCalculation .chargeConjugationCalculation (by simp) (by rfl)
      have selectedScope := atomOfPremiseIn context premises
        .openExperimentalScope .experimentalScopeAssessment
          (by simp) (by rfl)
      exact context.framework
        |>.imported_comparison_establishes_charge_conjugation_but_not_time_reversal
          selectedParity selectedCouplings selectedImported selectedCharge
            selectedScope
  exact certifyRoute context .discreteSymmetryScope discreteRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem complete_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.ExperimentAndDecaySetup)
    (classification : context.framework.DecayClassificationCalculation)
    (calibration :
      context.framework.GammaPolarizationCalibrationCalculation)
    (observation : context.framework.BetaAsymmetryObservationCalculation)
    (controlObservations : context.framework.ControlObservationCalculation)
    (artifactExclusion : context.framework.ArtifactExclusionCalculation)
    (prediction :
      context.framework.ParityConservationPredictionCalculation)
    (interpretation :
      context.framework.ParityViolationInterpretationCalculation)
    (parameterCalculation : context.framework.AsymmetryParameterCalculation)
    (precision : context.framework.ParameterPrecisionAssessment)
    (couplings : context.framework.TensorCouplingSignCalculation)
    (imported : context.framework.ImportedChargeConjugationInputs)
    (charge : context.framework.ChargeConjugationCalculation)
    (scope : context.framework.ExperimentalScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment := by
  have selectedCertificate :=
    selected_decay_and_test_route_is_semantically_realized
      context setup classification
  have calibrationCertificate :=
    polarization_calibration_route_is_semantically_realized
      context setup classification calibration
  have asymmetryCertificate :=
    beta_asymmetry_observation_route_is_semantically_realized
      context setup classification calibration observation
  have controlsCertificate :=
    artifact_controls_route_is_semantically_realized
      context setup classification calibration observation
        controlObservations artifactExclusion
  have parityCertificate :=
    parity_violation_route_is_semantically_realized
      context setup classification calibration observation
        controlObservations artifactExclusion prediction interpretation
  have parameterCertificate :=
    rough_parameter_estimate_route_is_semantically_realized
      context setup classification calibration observation
        parameterCalculation precision
  have discreteCertificate :=
    discrete_symmetry_scope_route_is_semantically_realized
      context setup classification calibration observation
        controlObservations artifactExclusion prediction interpretation
          couplings imported charge scope
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.selectedDecayAndTest, .polarizationCalibration,
        .betaAsymmetryObservation, .artifactControls, .parityViolation,
        .roughParameterEstimate, .discreteSymmetryScope]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact selectedCertificate
    · exact calibrationCertificate
    · exact asymmetryCertificate
    · exact controlsCertificate
    · exact parityCertificate
    · exact parameterCertificate
    · exact discreteCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.assembleCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareAtomStep context .assembleCompleteResult
      [.selectedTest, .calibratedPolarization, .betaAsymmetry,
        .artifactControls, .parityViolation, .parameterEstimate,
        .discreteSymmetryScope]
      .completeResult .completePaperResult (by decide) (by rfl)
    intro premises
    have selectedTest := atomOfPremiseIn context premises
      .selectedTest .establishedExperimentAndDecaySetup (by simp) (by rfl)
    have selectedCalibration := atomOfPremiseIn context premises
      .calibratedPolarization .establishedPolarizationCalibration
        (by simp) (by rfl)
    have selectedAsymmetry := atomOfPremiseIn context premises
      .betaAsymmetry .establishedBetaAsymmetry (by simp) (by rfl)
    have selectedControls := atomOfPremiseIn context premises
      .artifactControls .establishedArtifactControls (by simp) (by rfl)
    have selectedParity := atomOfPremiseIn context premises
      .parityViolation .establishedParityViolation (by simp) (by rfl)
    have selectedParameters := atomOfPremiseIn context premises
      .parameterEstimate .establishedParameterEstimate (by simp) (by rfl)
    have selectedDiscrete := atomOfPremiseIn context premises
      .discreteSymmetryScope .establishedDiscreteSymmetryScope
        (by simp) (by rfl)
    exact
      ⟨selectedTest, selectedCalibration, selectedAsymmetry,
        selectedControls, selectedParity, selectedParameters,
        selectedDiscrete⟩
  exact certifyRoute context .completeAssessment completeRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

/-- Raw paper-local inputs construct every Wu route in source order. -/
theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (setup : context.framework.ExperimentAndDecaySetup)
    (classification : context.framework.DecayClassificationCalculation)
    (calibration :
      context.framework.GammaPolarizationCalibrationCalculation)
    (observation : context.framework.BetaAsymmetryObservationCalculation)
    (controlObservations : context.framework.ControlObservationCalculation)
    (artifactExclusion : context.framework.ArtifactExclusionCalculation)
    (prediction :
      context.framework.ParityConservationPredictionCalculation)
    (interpretation :
      context.framework.ParityViolationInterpretationCalculation)
    (parameterCalculation : context.framework.AsymmetryParameterCalculation)
    (precision : context.framework.ParameterPrecisionAssessment)
    (couplings : context.framework.TensorCouplingSignCalculation)
    (imported : context.framework.ImportedChargeConjugationInputs)
    (charge : context.framework.ChargeConjugationCalculation)
    (scope : context.framework.ExperimentalScopeAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have selected :=
    selected_decay_and_test_route_is_semantically_realized
      context setup classification
  have calibrationCertificate :=
    polarization_calibration_route_is_semantically_realized
      context setup classification calibration
  have asymmetry :=
    beta_asymmetry_observation_route_is_semantically_realized
      context setup classification calibration observation
  have controls :=
    artifact_controls_route_is_semantically_realized
      context setup classification calibration observation
        controlObservations artifactExclusion
  have parity :=
    parity_violation_route_is_semantically_realized
      context setup classification calibration observation
        controlObservations artifactExclusion prediction interpretation
  have parameters :=
    rough_parameter_estimate_route_is_semantically_realized
      context setup classification calibration observation
        parameterCalculation precision
  have discrete :=
    discrete_symmetry_scope_route_is_semantically_realized
      context setup classification calibration observation
        controlObservations artifactExclusion prediction interpretation
          couplings imported charge scope
  have complete :=
    complete_assessment_route_is_semantically_realized
      context setup classification calibration observation
        controlObservations artifactExclusion prediction interpretation
          parameterCalculation precision couplings imported charge scope
  intro routeId routeMem
  simp [RoutedArgument.routeIds, routedArgument, routes] at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact selected
  · exact calibrationCertificate
  · exact asymmetry
  · exact controls
  · exact parity
  · exact parameters
  · exact discrete
  · exact complete

/-- No completed route certificate is needed to cover a route identifier. -/
theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (setup : context.framework.ExperimentAndDecaySetup)
    (classification : context.framework.DecayClassificationCalculation)
    (calibration :
      context.framework.GammaPolarizationCalibrationCalculation)
    (observation : context.framework.BetaAsymmetryObservationCalculation)
    (controlObservations : context.framework.ControlObservationCalculation)
    (artifactExclusion : context.framework.ArtifactExclusionCalculation)
    (prediction :
      context.framework.ParityConservationPredictionCalculation)
    (interpretation :
      context.framework.ParityViolationInterpretationCalculation)
    (parameterCalculation : context.framework.AsymmetryParameterCalculation)
    (precision : context.framework.ParameterPrecisionAssessment)
    (couplings : context.framework.TensorCouplingSignCalculation)
    (imported : context.framework.ImportedChargeConjugationInputs)
    (charge : context.framework.ChargeConjugationCalculation)
    (scope : context.framework.ExperimentalScopeAssessment) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have routesCertified :=
    all_routes_are_semantically_realizable context setup classification
      calibration observation controlObservations artifactExclusion
        prediction interpretation parameterCalculation precision couplings
          imported charge scope
  intro routeId
  cases routeId with
  | selectedDecayAndTest =>
      exact routesCertified .selectedDecayAndTest (by native_decide)
  | polarizationCalibration =>
      exact routesCertified .polarizationCalibration (by native_decide)
  | betaAsymmetryObservation =>
      exact routesCertified .betaAsymmetryObservation (by native_decide)
  | artifactControls =>
      exact routesCertified .artifactControls (by native_decide)
  | parityViolation =>
      exact routesCertified .parityViolation (by native_decide)
  | roughParameterEstimate =>
      exact routesCertified .roughParameterEstimate (by native_decide)
  | discreteSymmetryScope =>
      exact routesCertified .discreteSymmetryScope (by native_decide)
  | completeAssessment =>
      exact routesCertified .completeAssessment (by native_decide)

end SemanticContext

end PhysicsLogic.Papers.WuEtAl1957
