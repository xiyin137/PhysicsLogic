import PhysicsLogic.Logic.Route

/-!
# Penzias-Wilson 1965 Source Map

Auxiliary provenance, epistemic classification, and route order for the
primary proposition-valued formalization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.PenziasWilson1965

open PhysicsLogic.Logic

inductive Atom where
  | hornRadiometerSetup
  | referenceCalibrationCalculation
  | calibratedMeasurement
  | foregroundAccountingCalculation
  | calibratedAccounting
  | reportedAccountingValues
  | uncertaintyCalculation
  | robustnessCalculation
  | residualDetectionCalculation
  | excessBackgroundDetected
  | residualModelSupported
  | calibratedObservationTheorySupported
  | skyCharacterizationCalculation
  | skyCharacterization
  | proofStageSpectrumCalculation
  | knownRadioSourcesExcluded
  | companionExplanationPossible
  | tentativeCompanionExplanation
  | completePaperResult
deriving DecidableEq, Repr

inductive ClaimId where
  | setup
  | calibrationCalculation
  | calibrated
  | accountingCalculation
  | accounting
  | reportedValues
  | uncertaintyCalculation
  | robustnessCalculation
  | detectionCalculation
  | detected
  | residualModelEvidence
  | observationTheoryEvidence
  | skyCalculation
  | skyResult
  | spectrumCalculation
  | spectrumResult
  | companionPossible
  | companionResult
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateSetup
  | supplyCalibrationCalculation
  | deriveCalibratedMeasurement
  | supplyForegroundAccountingCalculation
  | deriveAccounting
  | deriveReportedValues
  | supplyUncertaintyCalculation
  | supplyRobustnessCalculation
  | supplyResidualDetectionCalculation
  | deriveResidualDetection
  | deriveResidualModelEvidence
  | deriveObservationTheoryEvidence
  | supplySkyCharacterizationCalculation
  | deriveSkyCharacterization
  | supplyProofStageSpectrumCalculation
  | deriveRadioSourceExclusion
  | stateCompanionPossibility
  | deriveTentativeExplanation
  | deriveCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | calibratedMeasurement
  | contaminantAccounting
  | residualDetection
  | skyCharacterization
  | proofStageSpectrum
  | tentativeCompanionExplanation
  | completePaper
deriving DecidableEq, Repr

inductive RouteKind where
  | referenceCalibratedRadiometry
  | atmosphericAndAntennaAccounting
  | robustUnaccountedResidual
  | directionalPolarizationTemporalChecks
  | proofStageSpectralExclusion
  | possibleCompanionInterpretation
  | completeScopedArgument
deriving DecidableEq, Repr

def originalPaper
    (page description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "A. A. Penzias and R. W. Wilson, A Measurement of Excess Antenna Temperature at 4080 Mc/s, Astrophysical Journal 142, 419-421 (1965)"
    locator := "journal page " ++ page ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .setup .hornRadiometerSetup .setupPremise
      [originalPaper "419-420"
        "select the 20-foot horn-reflector, 4080 Mc/s zenith observation, maser radiometer, liquid-helium reference termination, atmospheric and antenna contributions, and instrumental checks"],
    paperClaim .calibrationCalculation .referenceCalibrationCalculation
      .intermediate
      [originalPaper "420"
        "switch between antenna and reference, use the matched system, and assign the absolute-calibration uncertainty to the measured total antenna temperature"],
    paperClaim .calibrated .calibratedMeasurement .mainConclusion
      [originalPaper "420"
        "retain the calibrated total antenna-temperature measurement"
        .normalizedStatement],

    paperClaim .accountingCalculation .foregroundAccountingCalculation
      .intermediate
      [originalPaper "420"
        "calculate the 2.3 K atmospheric absorption by elevation and the secant law, the 0.8 K ohmic contribution and below-0.1 K ground back-lobe bound, and subtract the rounded 0.9 K combined antenna contribution from the 6.7 K total",
       originalPaper "420"
        "the actual nonnegative ground back-lobe lies strictly below 0.1 K, so the 0.9 K rounded antenna allowance strictly exceeds the central 0.8 K ohmic loss plus ground back-lobe"
        .reconstructedStep],
    paperClaim .accounting .calibratedAccounting .mainConclusion
      [originalPaper "420"
        "obtain the remaining 3.5 plus or minus 1.0 K unaccounted antenna temperature at 4080 Mc/s, whose entire stated uncertainty interval remains strictly positive"],
    paperClaim .reportedValues .reportedAccountingValues .intermediate
      [originalPaper "420"
        "retain 6.7 K total, 2.3 K atmosphere, 0.9 K antenna contribution, and the strictly positive 3.5 plus or minus 1.0 K residual interval at 4080 Mc/s",
       originalPaper "420"
        "retain the separate 0.8 K central ohmic contribution, strictly sub-0.1 K actual back-lobe, and distinct 0.3 K calibration, 0.3 K atmosphere, and 0.4 K ohmic uncertainties inside the reported-values conclusion"
        .reconstructedStep],
    paperClaim .uncertaintyCalculation .uncertaintyCalculation .intermediate
      [originalPaper "420"
        "retain the 0.3 K total-calibration and atmospheric uncertainties, 0.4 K ohmic-loss uncertainty, below-0.1 K back-lobe bound, and 1.0 K residual uncertainty",
       originalPaper "420"
        "the reported source values satisfy the conservative arithmetic 0.3 + 0.3 + 0.4 = 1.0 K without attributing an unstated confidence level, statistical independence, or error-propagation prescription to the paper"
        .reconstructedStep],
    paperClaim .robustnessCalculation .robustnessCalculation .intermediate
      [originalPaper "420"
        "use impedance, seam-taping, rotary-joint, leakage, ground-transmitter, and comparison-antenna checks to bound selected instrumental explanations"],
    paperClaim .detectionCalculation .residualDetectionCalculation
      .intermediate
      [originalPaper "420"
        "interpret the calibrated, uncertainty-qualified, tested residual as an excess background component"
        .normalizedStatement],
    paperClaim .detected .excessBackgroundDetected .mainConclusion
      [originalPaper "419-420"
        "the performed radiometer record and calibrated residual functional establish an excess antenna temperature not accounted for by the selected atmospheric and antenna contributions"
        .normalizedStatement],
    paperClaim .residualModelEvidence .residualModelSupported .evidence
      [originalPaper "419-420"
        "the performed calibrated observation and foreground accounting support the excess-residual model"
        .normalizedStatement],
    paperClaim .observationTheoryEvidence
      .calibratedObservationTheorySupported .evidence
      [originalPaper "419-420"
        "the residual-model evidence transfers to the paper's calibrated observational theory; no assessment of cosmological support is supplied or negated by this transfer"
        .reconstructedStep],

    paperClaim .skyCalculation .skyCharacterizationCalculation .intermediate
      [originalPaper "419-420"
        "compare distinct actually observed sky directions and polarization orientations within positive Kelvin tolerances, and compare only the sampled ten-month July-1964-to-April-1965 interval"],
    paperClaim .skyResult .skyCharacterization .mainConclusion
      [originalPaper "419-420"
        "within finite observational limits the excess is directionally uniform, unpolarized across distinct observed orientations, and stable only throughout the sampled ten-month interval; no global sky or future-time uniformity is inferred"],

    paperClaim .spectrumCalculation .proofStageSpectrumCalculation
      .intermediate
      [originalPaper "421, note added in proof"
        "combine the prior 404 Mc/s, 16 K minimum with the 4080 Mc/s, 3.5 K residual, retain the no-steeper-than lambda to the 0.7 power two-frequency ratio, and compare that bound with known radio-source spectra"],
    paperClaim .spectrumResult .knownRadioSourcesExcluded .mainConclusion
      [originalPaper "421, note added in proof"
        "retain the literal 404/4080 Mc/s, 16/3.5 K, lambda-to-the-0.7-power bound and exclude radio-source types then known only after their spectra are identified as much steeper than it"],

    paperClaim .companionPossible .companionExplanationPossible .intermediate
      [originalPaper "420"
        "state that the companion Dicke et al. letter gives a possible explanation"
        .directStatement],
    paperClaim .companionResult .tentativeCompanionExplanation .mainConclusion
      [originalPaper "420"
        "retain the companion cosmological account as a possible explanation rather than a derived identification"
        .normalizedStatement],
    paperClaim .completeResult .completePaperResult .mainConclusion
      [originalPaper "419-421"
        "assemble calibration, accounting, residual detection, sky checks, proof-stage spectrum, and tentative explanation"
        .normalizedStatement]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateSetup, premises := [], conclusion := .setup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyCalibrationCalculation, premises := [],
      conclusion := .calibrationCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveCalibratedMeasurement,
      premises := [.setup, .calibrationCalculation],
      conclusion := .calibrated, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyForegroundAccountingCalculation,
      premises := [],
      conclusion := .accountingCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveAccounting,
      premises := [.setup, .calibrated, .accountingCalculation],
      conclusion := .accounting, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveReportedValues,
      premises := [.accounting], conclusion := .reportedValues,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .supplyUncertaintyCalculation,
      premises := [], conclusion := .uncertaintyCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .supplyRobustnessCalculation,
      premises := [],
      conclusion := .robustnessCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyResidualDetectionCalculation,
      premises := [], conclusion := .detectionCalculation,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .deriveResidualDetection,
      premises := [.accounting, .uncertaintyCalculation,
        .robustnessCalculation, .detectionCalculation],
      conclusion := .detected, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveResidualModelEvidence,
      premises := [.setup, .detected],
      conclusion := .residualModelEvidence,
      inference := .evidentialSupport,
      justification := .paperDerivation },
    { id := .deriveObservationTheoryEvidence,
      premises := [.residualModelEvidence],
      conclusion := .observationTheoryEvidence,
      inference := .evidentialSupport,
      justification := .paperDerivation },

    { id := .supplySkyCharacterizationCalculation, premises := [],
      conclusion := .skyCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveSkyCharacterization,
      premises := [.detected, .skyCalculation], conclusion := .skyResult,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .supplyProofStageSpectrumCalculation, premises := [],
      conclusion := .spectrumCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveRadioSourceExclusion,
      premises := [.detected, .spectrumCalculation],
      conclusion := .spectrumResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateCompanionPossibility, premises := [],
      conclusion := .companionPossible, inference := .introduce,
      justification := .authorExpectation },
    { id := .deriveTentativeExplanation,
      premises := [.detected, .companionPossible],
      conclusion := .companionResult, inference := .logicalComposition,
      justification := .authorExpectation },
    { id := .deriveCompleteResult,
      premises := [.calibrated, .accounting, .detected,
        .residualModelEvidence, .observationTheoryEvidence, .skyResult,
        .spectrumResult, .companionResult],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .paperDerivation }
  ]

def stepSources : StepId -> List SourceRef
  | .stateSetup => [originalPaper "419-420" "horn-radiometer setup"]
  | .supplyCalibrationCalculation =>
      [originalPaper "420" "reference calibration"]
  | .deriveCalibratedMeasurement =>
      [originalPaper "420" "calibrated total temperature"]
  | .supplyForegroundAccountingCalculation =>
      [originalPaper "420" "atmospheric and antenna calculations",
       originalPaper "420"
        "distinguish central 0.8 K ohmic loss and strictly sub-0.1 K ground back-lobe from the rounded conservative 0.9 K antenna allowance"
        .reconstructedStep]
  | .deriveAccounting => [originalPaper "420" "3.5 K residual"]
  | .deriveReportedValues =>
      [originalPaper "420" "retain literal antenna-temperature accounting",
       originalPaper "420"
        "retain actual separate foreground components and the 0.3 K, 0.3 K, and 0.4 K uncertainty readouts rather than only the rounded aggregate values"
        .reconstructedStep]
  | .supplyUncertaintyCalculation =>
      [originalPaper "420" "residual uncertainty"]
  | .supplyRobustnessCalculation =>
      [originalPaper "420" "instrument and back-lobe tests"]
  | .supplyResidualDetectionCalculation =>
      [originalPaper "419-420" "excess-component interpretation"]
  | .deriveResidualDetection =>
      [originalPaper "419-420"
        "connect the performed radiometer record to the calibrated residual value and excess antenna temperature"
        .normalizedStatement]
  | .deriveResidualModelEvidence =>
      [originalPaper "419-420"
        "performed calibrated measurement supports the excess-residual model"
        .normalizedStatement]
  | .deriveObservationTheoryEvidence =>
      [originalPaper "419-420"
        "transfer residual-model support only to the calibrated observational theory"
        .reconstructedStep]
  | .supplySkyCharacterizationCalculation =>
      [originalPaper "419-420" "isotropy, polarization, and season"]
  | .deriveSkyCharacterization =>
      [originalPaper "419-420" "qualified sky characterization"]
  | .supplyProofStageSpectrumCalculation =>
      [originalPaper "421"
        "404 Mc/s minimum, 4080 Mc/s residual, and lambda to the 0.7 bound"]
  | .deriveRadioSourceExclusion =>
      [originalPaper "421"
        "known radio-source spectra are much steeper than the bound"]
  | .stateCompanionPossibility =>
      [originalPaper "420" "possible companion explanation"]
  | .deriveTentativeExplanation =>
      [originalPaper "420" "tentative explanatory assessment"]
  | .deriveCompleteResult =>
      [originalPaper "419-421" "complete paper argument"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def calibrationRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .calibratedMeasurement,
    kind := .referenceCalibratedRadiometry,
    dependsOn := [],
    steps := [.stateSetup, .supplyCalibrationCalculation,
      .deriveCalibratedMeasurement],
    outputs := [.setup, .calibrated] }

def accountingRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .contaminantAccounting,
    kind := .atmosphericAndAntennaAccounting,
    dependsOn := [.calibratedMeasurement],
    steps := [.supplyForegroundAccountingCalculation, .deriveAccounting,
      .deriveReportedValues],
    outputs := [.accounting, .reportedValues] }

def detectionRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .residualDetection,
    kind := .robustUnaccountedResidual,
    dependsOn := [.calibratedMeasurement, .contaminantAccounting],
    steps := [.supplyUncertaintyCalculation,
      .supplyRobustnessCalculation,
      .supplyResidualDetectionCalculation, .deriveResidualDetection,
      .deriveResidualModelEvidence, .deriveObservationTheoryEvidence],
    outputs := [.detected, .residualModelEvidence,
      .observationTheoryEvidence] }

def skyRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .skyCharacterization,
    kind := .directionalPolarizationTemporalChecks,
    dependsOn := [.residualDetection],
    steps := [.supplySkyCharacterizationCalculation,
      .deriveSkyCharacterization],
    outputs := [.skyResult] }

def spectrumRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .proofStageSpectrum,
    kind := .proofStageSpectralExclusion,
    dependsOn := [.residualDetection],
    steps := [.supplyProofStageSpectrumCalculation,
      .deriveRadioSourceExclusion],
    outputs := [.spectrumResult] }

def explanationRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .tentativeCompanionExplanation,
    kind := .possibleCompanionInterpretation,
    dependsOn := [.residualDetection],
    steps := [.stateCompanionPossibility, .deriveTentativeExplanation],
    outputs := [.companionResult] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completePaper,
    kind := .completeScopedArgument,
    dependsOn := [.calibratedMeasurement, .contaminantAccounting,
      .residualDetection, .skyCharacterization, .proofStageSpectrum,
      .tentativeCompanionExplanation],
    steps := [.deriveCompleteResult],
    outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [calibrationRoute, accountingRoute, detectionRoute, skyRoute,
    spectrumRoute, explanationRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Penzias-Wilson excess antenna temperature (1965)"
    sources := [originalPaper "419-421" "complete original article"]
    claims := claims
    steps := steps
    mainConclusion := .detected }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by
  native_decide

theorem argument_auditable : argument.auditable = true := by
  native_decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  native_decide

theorem routes_have_exact_predecessor_graph :
    calibrationRoute.dependsOn = [] ∧
      accountingRoute.dependsOn = [.calibratedMeasurement] ∧
      detectionRoute.dependsOn =
        [.calibratedMeasurement, .contaminantAccounting] ∧
      skyRoute.dependsOn = [.residualDetection] ∧
      spectrumRoute.dependsOn = [.residualDetection] ∧
      explanationRoute.dependsOn = [.residualDetection] ∧
      completeRoute.dependsOn =
        [.calibratedMeasurement, .contaminantAccounting,
          .residualDetection, .skyCharacterization,
          .proofStageSpectrum, .tentativeCompanionExplanation] := by
  native_decide

theorem local_inputs_are_independent_hypotheses :
    argument.stepRule? .stateSetup =
        some ([], .setup) ∧
      argument.stepRule? .stateCompanionPossibility =
        some ([], .companionPossible) := by
  native_decide

-- These implication-shaped experimental calculations are source contracts.
-- Their selected antecedents enter only when the result steps apply them.
theorem calculation_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyCalibrationCalculation =
        some ([], .calibrationCalculation) ∧
      argument.stepRule? .supplyForegroundAccountingCalculation =
        some ([], .accountingCalculation) ∧
      argument.stepRule? .supplyUncertaintyCalculation =
        some ([], .uncertaintyCalculation) ∧
      argument.stepRule? .supplyRobustnessCalculation =
        some ([], .robustnessCalculation) ∧
      argument.stepRule? .supplyResidualDetectionCalculation =
        some ([], .detectionCalculation) ∧
      argument.stepRule? .supplySkyCharacterizationCalculation =
        some ([], .skyCalculation) ∧
      argument.stepRule? .supplyProofStageSpectrumCalculation =
        some ([], .spectrumCalculation) := by
  native_decide

theorem
    calibration_accounting_and_detection_results_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveCalibratedMeasurement =
        some ([.setup, .calibrationCalculation], .calibrated) ∧
      argument.stepRule? .deriveAccounting =
        some ([.setup, .calibrated, .accountingCalculation],
          .accounting) ∧
      argument.stepRule? .deriveReportedValues =
        some ([.accounting], .reportedValues) ∧
      argument.stepRule? .deriveResidualDetection =
        some ([.accounting, .uncertaintyCalculation,
          .robustnessCalculation, .detectionCalculation],
          .detected) ∧
      argument.stepRule? .deriveResidualModelEvidence =
        some ([.setup, .detected], .residualModelEvidence) ∧
      argument.stepRule? .deriveObservationTheoryEvidence =
        some ([.residualModelEvidence], .observationTheoryEvidence) := by
  native_decide

theorem descendant_results_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveSkyCharacterization =
        some ([.detected, .skyCalculation], .skyResult) ∧
      argument.stepRule? .deriveRadioSourceExclusion =
        some ([.detected, .spectrumCalculation], .spectrumResult) ∧
      argument.stepRule? .deriveTentativeExplanation =
        some ([.detected, .companionPossible], .companionResult) ∧
      argument.stepRule? .deriveCompleteResult =
        some ([.calibrated, .accounting, .detected,
          .residualModelEvidence, .observationTheoryEvidence,
          .skyResult, .spectrumResult, .companionResult],
          .completeResult) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .accounting .deriveCalibratedMeasurement ∧
      argument.ClaimReliesOnStep
        .detected .deriveAccounting ∧
      argument.ClaimReliesOnStep
        .residualModelEvidence .deriveResidualDetection ∧
      argument.ClaimReliesOnStep
        .observationTheoryEvidence .deriveResidualModelEvidence ∧
      argument.ClaimReliesOnStep
        .skyResult .deriveResidualDetection ∧
      argument.ClaimReliesOnStep
        .spectrumResult .deriveResidualDetection ∧
      argument.ClaimReliesOnStep
        .companionResult .deriveResidualDetection ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveSkyCharacterization ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveRadioSourceExclusion ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveTentativeExplanation := by
  native_decide

theorem companion_result_retains_author_expectation :
    argument.ClaimReliesOnJustification .companionResult
      .authorExpectation := by
  decide

theorem accounting_route_exposes_reported_temperature_values :
    accountingRoute.outputs = [.accounting, .reportedValues] ∧
      argument.stepRule? .deriveReportedValues =
        some ([.accounting], .reportedValues) ∧
      argument.ClaimReliesOnStep .reportedValues .deriveAccounting := by
  native_decide

end PhysicsLogic.Papers.PenziasWilson1965
