import PhysicsLogic.Logic.Route

/-!
# Wu et al. 1957 Source Map

Auxiliary provenance, paper order, and epistemic classification for
*Experimental Test of Parity Conservation in Beta Decay*. Proposition-valued
experimental and symmetry semantics live in `PhysicsLogic.Papers.WuEtAl1957`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.WuEtAl1957

open PhysicsLogic.Logic

inductive Atom where
  | experimentAndDecaySetup
  | decayClassificationCalculation
  | establishedExperimentAndDecaySetup
  | gammaPolarizationCalibrationCalculation
  | establishedPolarizationCalibration
  | printedGammaFigureAnisotropy
  | betaAsymmetryObservationCalculation
  | establishedBetaAsymmetry
  | printedBetaFieldReversalFigure
  | controlObservationCalculation
  | nullUnpolarizedControlReadouts
  | artifactExclusionCalculation
  | establishedArtifactControls
  | parityConservationPredictionCalculation
  | parityViolationInterpretationCalculation
  | establishedParityViolation
  | asymmetryParameterCalculation
  | printedAsymmetryParameterFormula
  | signedAsymmetryCoefficientResult
  | parameterPrecisionAssessment
  | establishedParameterEstimate
  | tensorCouplingSignCalculation
  | importedChargeConjugationInputs
  | chargeConjugationCalculation
  | experimentalScopeAssessment
  | establishedDiscreteSymmetryScope
  | completePaperResult
deriving DecidableEq, Repr

inductive ClaimId where
  | experimentSetup
  | decayClassification
  | selectedTest
  | calibrationCalculation
  | calibratedPolarization
  | gammaFigureFormula
  | asymmetryCalculation
  | betaAsymmetry
  | betaFigureFormula
  | controlCalculation
  | nullControlFormula
  | artifactCalculation
  | artifactControls
  | parityPrediction
  | parityInterpretation
  | parityViolation
  | parameterCalculation
  | parameterFormula
  | signedCoefficientInference
  | precisionScope
  | parameterEstimate
  | couplingCalculation
  | chargeInputs
  | chargeCalculation
  | openExperimentalScope
  | discreteSymmetryScope
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateExperimentSetup
  | supplyDecayClassification
  | deriveSelectedTest
  | supplyPolarizationCalibration
  | deriveCalibratedPolarization
  | retainGammaFigureFormula
  | supplyBetaObservation
  | deriveBetaAsymmetry
  | retainBetaFigureFormula
  | supplyControlObservations
  | retainNullControlFormula
  | supplyArtifactExclusion
  | deriveArtifactControls
  | supplyParityPrediction
  | supplyParityInterpretation
  | deriveParityViolation
  | supplyParameterCalculation
  | retainParameterFormula
  | deriveSignedCoefficientInference
  | retainPrecisionScope
  | deriveParameterEstimate
  | supplyCouplingCalculation
  | stateImportedChargeInputs
  | supplyChargeCalculation
  | retainOpenExperimentalScope
  | deriveDiscreteSymmetryScope
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | selectedDecayAndTest
  | polarizationCalibration
  | betaAsymmetryObservation
  | artifactControls
  | parityViolation
  | roughParameterEstimate
  | discreteSymmetryScope
  | completeAssessment
deriving DecidableEq, Repr

inductive RouteKind where
  | decaySelectionAndDirectionalTest
  | gammaAnisotropyPolarizationCalibration
  | timeCorrelatedBetaAsymmetry
  | reversalAndUnpolarizedSpecimenControls
  | controlledAngularAsymmetryParityFalsification
  | roughCorrectedCoefficientEstimate
  | conditionalChargeAndOpenTimeReversal
  | completeExperimentalAssessment
deriving DecidableEq, Repr

def originalPaper
    (pages description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "C. S. Wu, E. Ambler, R. W. Hayward, D. D. Hoppes, and R. P. Hudson, Experimental Test of Parity Conservation in Beta Decay, Physical Review 105 (1957), 1413-1415"
    locator := pages ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .experimentSetup .experimentAndDecaySetup .setupPremise
      [originalPaper "p. 1413, both columns and Fig. 1"
        "select the unresolved weak-parity question, allowed cobalt-60 beta decay, the polarized-nucleus angular test, the cryogenic detector arrangement, and the physical spin-momentum parity comparison"],
    paperClaim .decayClassification .decayClassificationCalculation
      .intermediate
      [originalPaper "pp. 1413-1414"
        "classify the allowed spin-one, no-nuclear-parity-change transition as Gamow-Teller"
        .reconstructedStep],
    paperClaim .selectedTest .establishedExperimentAndDecaySetup
      .mainConclusion
      [originalPaper "p. 1413 through p. 1414, first paragraph"
        "obtain the selected cobalt-60 directional parity test without identifying unchanged nuclear-state parity with weak-law parity invariance"
        .normalizedStatement],

    paperClaim .calibrationCalculation
      .gammaPolarizationCalibrationCalculation .intermediate
      [originalPaper "p. 1413, right column, and p. 1414, left column"
        "prepare polarized cobalt-60, perform gamma counting, and use gamma anisotropy as the reliable polarization measure while treating bulk susceptibility as secondary"
        .reconstructedStep],
    paperClaim .calibratedPolarization .establishedPolarizationCalibration
      .evidence
      [originalPaper "p. 1413, right column, and Fig. 2"
        "establish the calibrated polarization record used by the beta experiment"
        .normalizedStatement],
    paperClaim .gammaFigureFormula .printedGammaFigureAnisotropy .intermediate
      [originalPaper "p. 1414, Fig. 2"
        "retain the printed epsilon_gamma = [W(pi/2)-W(0)]/W(pi/2) quotient, its positive cold value, and its vanishing warm value"],

    paperClaim .asymmetryCalculation .betaAsymmetryObservationCalculation
      .intermediate
      [originalPaper "p. 1414, left column and Fig. 2"
        "record the large beta asymmetry, compare its warm-up time with gamma anisotropy, retain the field-independent warm rate, and determine the negative directional sign"
        .reconstructedStep],
    paperClaim .betaAsymmetry .establishedBetaAsymmetry .evidence
      [originalPaper "p. 1414, both columns and Fig. 2"
        "establish a large time-correlated beta asymmetry favoring emission opposite to nuclear spin"
        .normalizedStatement],
    paperClaim .betaFigureFormula .printedBetaFieldReversalFigure .intermediate
      [originalPaper "p. 1414, Fig. 2"
        "retain opposite cold normalized beta-count branches for upward and downward fields and their common warm counting rate"],

    paperClaim .controlCalculation .controlObservationCalculation
      .intermediate
      [originalPaper "p. 1414, both columns"
        "reverse the demagnetization field and run two deliberately unpolarized control specimens"
        .reconstructedStep],
    paperClaim .nullControlFormula .nullUnpolarizedControlReadouts
      .intermediate
      [originalPaper "p. 1414, right column"
        "retain independently zero beta asymmetry for the unpolarized plastic-disk and rubbed-salt control specimens"],
    paperClaim .artifactCalculation .artifactExclusionCalculation
      .intermediate
      [originalPaper "p. 1414, both columns"
        "use the unchanged sign and absent control asymmetries to exclude remanent magnetization, transverse field distortion, and internal electron-path effects"
        .reconstructedStep],
    paperClaim .artifactControls .establishedArtifactControls .evidence
      [originalPaper "p. 1414, both columns"
        "retain the three distinct selected artifact exclusions"
        .normalizedStatement],

    paperClaim .parityPrediction .parityConservationPredictionCalculation
      .intermediate
      [originalPaper "p. 1413, first column"
        "under parity conservation, relate space reflection of polar electron momentum relative to axial nuclear spin to angular-distribution symmetry"
        .reconstructedStep],
    paperClaim .parityInterpretation
      .parityViolationInterpretationCalculation .intermediate
      [originalPaper "p. 1413, first column, and p. 1414"
        "interpret the controlled theta versus 180-degrees-minus-theta asymmetry as failure of parity conservation in beta decay"
        .reconstructedStep],
    paperClaim .parityViolation .establishedParityViolation .mainConclusion
      [originalPaper "p. 1413, first column, and p. 1414, right column"
        "conclude that parity is violated in the selected cobalt-60 beta decay"],

    paperClaim .parameterCalculation .asymmetryParameterCalculation
      .intermediate
      [originalPaper "p. 1414, right column and Fig. 2"
        "apply the backscattering correction, estimate the positive magnitude |alpha| near 0.4 at v/c near 0.6, calculate positive polarization near 0.6, use the signed alpha equals beta times polarization relation, and estimate the positive magnitude |beta| near 0.7 without assigning the printed positive magnitudes to the signed negative coefficients"
        .reconstructedStep],
    paperClaim .parameterFormula .printedAsymmetryParameterFormula
      .intermediate
      [originalPaper "p. 1414, right column"
        "print alpha equals beta times the polarization ratio <I_z>/I before inferring the rough beta lower estimate"],
    paperClaim .signedCoefficientInference
      .signedAsymmetryCoefficientResult .intermediate
      [originalPaper "p. 1414, right column"
        "combine the explicitly negative observed alpha, positive selected polarization, and printed alpha = beta <I_z>/I relation to derive negative signed beta and the corresponding positive absolute-magnitude relation; the nearby 0.4 and 0.7 reports are magnitudes, not positive signed coefficients"
        .reconstructedStep],
    paperClaim .precisionScope .parameterPrecisionAssessment .intermediate
      [originalPaper "p. 1414, right column"
        "require supplementary correction experiments and withhold an accurate alpha value"],
    paperClaim .parameterEstimate .establishedParameterEstimate
      .mainConclusion
      [originalPaper "p. 1414, right column"
        "retain negative signed alpha and beta, their positive rough magnitude estimates near 0.4 and 0.7, the positive polarization and signed printed relation, and the explicitly incomplete precision status"
        .normalizedStatement],

    paperClaim .couplingCalculation .tensorCouplingSignCalculation
      .intermediate
      [originalPaper "p. 1414, right column"
        "infer an actually negative product of the parity-conserving and parity-nonconserving tensor-coupling values while retaining this calculation as a separate source input"
        .reconstructedStep],
    paperClaim .chargeInputs .importedChargeConjugationInputs .setupPremise
      [originalPaper "p. 1414, right column, and p. 1415, footnote 4"
        "import the helium-6 recoil constraint and Lee-Oehme-Yang coefficient comparison"],
    paperClaim .chargeCalculation .chargeConjugationCalculation .intermediate
      [originalPaper "p. 1415, footnote 4"
        "use the imported coefficient comparison to infer charge-conjugation violation in addition to parity violation"
        .reconstructedStep],
    paperClaim .openExperimentalScope .experimentalScopeAssessment
      .intermediate
      [originalPaper "p. 1414, right column"
        "defer the momentum-dependent time-reversal test and report while more rigorous experimental checks are still being initiated"],
    paperClaim .discreteSymmetryScope .establishedDiscreteSymmetryScope
      .mainConclusion
      [originalPaper "p. 1414, right column, and p. 1415, footnote 4"
        "combine the coupling and conditional charge-conjugation conclusions while retaining open time-reversal and follow-up-control obligations"
        .normalizedStatement],

    paperClaim .completeResult .completePaperResult .mainConclusion
      [originalPaper "pp. 1413-1415"
        "assemble the calibrated observation, controls, parity conclusion, rough estimates, imported charge-conjugation inference, and open experimental scope"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateExperimentSetup, premises := [],
      conclusion := .experimentSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyDecayClassification, premises := [],
      conclusion := .decayClassification, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveSelectedTest,
      premises := [.experimentSetup, .decayClassification],
      conclusion := .selectedTest, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .supplyPolarizationCalibration, premises := [],
      conclusion := .calibrationCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveCalibratedPolarization,
      premises := [.selectedTest, .calibrationCalculation],
      conclusion := .calibratedPolarization,
      inference := .evidentialSupport,
      justification := .logicalRule },
    { id := .retainGammaFigureFormula,
      premises := [.calibratedPolarization],
      conclusion := .gammaFigureFormula,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyBetaObservation,
      premises := [],
      conclusion := .asymmetryCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveBetaAsymmetry,
      premises := [.calibratedPolarization, .gammaFigureFormula,
        .asymmetryCalculation],
      conclusion := .betaAsymmetry, inference := .evidentialSupport,
      justification := .logicalRule },
    { id := .retainBetaFigureFormula,
      premises := [.betaAsymmetry],
      conclusion := .betaFigureFormula,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyControlObservations, premises := [],
      conclusion := .controlCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainNullControlFormula,
      premises := [.betaAsymmetry, .controlCalculation],
      conclusion := .nullControlFormula,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyArtifactExclusion,
      premises := [],
      conclusion := .artifactCalculation,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveArtifactControls,
      premises := [.betaAsymmetry, .betaFigureFormula, .controlCalculation,
        .nullControlFormula, .artifactCalculation],
      conclusion := .artifactControls, inference := .evidentialSupport,
      justification := .logicalRule },

    { id := .supplyParityPrediction, premises := [],
      conclusion := .parityPrediction, inference := .computation,
      justification := .physicalPrinciple },
    { id := .supplyParityInterpretation,
      premises := [],
      conclusion := .parityInterpretation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveParityViolation,
      premises := [.artifactControls, .parityPrediction,
        .parityInterpretation],
      conclusion := .parityViolation, inference := .obstruction,
      justification := .logicalRule },

    { id := .supplyParameterCalculation, premises := [],
      conclusion := .parameterCalculation, inference := .approximation,
      justification := .controlledApproximation },
    { id := .retainParameterFormula,
      premises := [.betaAsymmetry, .parameterCalculation],
      conclusion := .parameterFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveSignedCoefficientInference,
      premises := [.betaAsymmetry, .parameterFormula],
      conclusion := .signedCoefficientInference,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .retainPrecisionScope, premises := [],
      conclusion := .precisionScope, inference := .obstruction,
      justification := .openObligation },
    { id := .deriveParameterEstimate,
      premises := [.betaAsymmetry, .parameterCalculation, .parameterFormula,
        .signedCoefficientInference, .precisionScope],
      conclusion := .parameterEstimate, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .supplyCouplingCalculation, premises := [],
      conclusion := .couplingCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .stateImportedChargeInputs, premises := [],
      conclusion := .chargeInputs, inference := .introduce,
      justification := .importedResult },
    { id := .supplyChargeCalculation,
      premises := [],
      conclusion := .chargeCalculation, inference := .computation,
      justification := .importedResult },
    { id := .retainOpenExperimentalScope, premises := [],
      conclusion := .openExperimentalScope, inference := .obstruction,
      justification := .openObligation },
    { id := .deriveDiscreteSymmetryScope,
      premises := [.parityViolation, .couplingCalculation, .chargeInputs,
        .chargeCalculation, .openExperimentalScope],
      conclusion := .discreteSymmetryScope,
      inference := .logicalComposition, justification := .logicalRule },

    { id := .assembleCompleteResult,
      premises := [.selectedTest, .calibratedPolarization, .betaAsymmetry,
        .artifactControls, .parityViolation, .parameterEstimate,
        .discreteSymmetryScope],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .logicalRule }
  ]

def stepSources : StepId -> List SourceRef
  | .stateExperimentSetup =>
      [originalPaper "p. 1413 and Fig. 1"
        "state the selected allowed decay, apparatus, and parity-test kinematics"]
  | .supplyDecayClassification =>
      [originalPaper "pp. 1413-1414"
        "classify the selected allowed transition" .reconstructedStep]
  | .deriveSelectedTest =>
      [originalPaper "pp. 1413-1414"
        "retain the selected experimental test and decay classification"]
  | .supplyPolarizationCalibration =>
      [originalPaper "p. 1413 and Fig. 2"
        "perform and calibrate gamma-anisotropy polarization measurement"
        .reconstructedStep]
  | .deriveCalibratedPolarization =>
      [originalPaper "p. 1413" "establish calibrated polarization"]
  | .retainGammaFigureFormula =>
      [originalPaper "p. 1414, Fig. 2"
        "retain the printed equatorial-minus-polar gamma anisotropy quotient"]
  | .supplyBetaObservation =>
      [originalPaper "p. 1414 and Fig. 2"
        "calculate the time-correlated directional beta asymmetry"
        .reconstructedStep]
  | .deriveBetaAsymmetry =>
      [originalPaper "p. 1414" "establish the beta asymmetry"]
  | .retainBetaFigureFormula =>
      [originalPaper "p. 1414, Fig. 2"
        "retain the opposed cold field-reversal beta branches and common warm count"]
  | .supplyControlObservations =>
      [originalPaper "p. 1414"
        "record field reversal and unpolarized controls"]
  | .retainNullControlFormula =>
      [originalPaper "p. 1414, right column"
        "retain independent zero beta-asymmetry values for both unpolarized controls"]
  | .supplyArtifactExclusion =>
      [originalPaper "p. 1414"
        "exclude the selected artifact explanations" .reconstructedStep]
  | .deriveArtifactControls =>
      [originalPaper "p. 1414" "retain all three artifact controls"]
  | .supplyParityPrediction =>
      [originalPaper "p. 1413"
        "state the parity-conserving angular-symmetry prediction"
        .reconstructedStep]
  | .supplyParityInterpretation =>
      [originalPaper "pp. 1413-1414"
        "interpret the controlled asymmetry as physical parity failure"
        .reconstructedStep]
  | .deriveParityViolation =>
      [originalPaper "pp. 1413-1414"
        "derive parity violation by contradiction"]
  | .supplyParameterCalculation =>
      [originalPaper "p. 1414"
        "calculate the rough alpha, polarization, and beta estimates"
        .reconstructedStep]
  | .retainParameterFormula =>
      [originalPaper "p. 1414"
        "retain the printed alpha equals beta times polarization relation"]
  | .deriveSignedCoefficientInference =>
      [originalPaper "p. 1414, right column"
        "derive negative signed beta and the positive magnitude relation from negative signed alpha, positive polarization, and the printed coefficient formula"
        .reconstructedStep]
  | .retainPrecisionScope =>
      [originalPaper "p. 1414"
        "withhold an accurate alpha pending correction experiments"]
  | .deriveParameterEstimate =>
      [originalPaper "p. 1414" "retain rough rather than exact values"]
  | .supplyCouplingCalculation =>
      [originalPaper "p. 1414"
        "infer the relative tensor-coupling signs" .reconstructedStep]
  | .stateImportedChargeInputs =>
      [originalPaper "p. 1415, footnote 4"
        "state the imported helium-6 and coefficient comparison"]
  | .supplyChargeCalculation =>
      [originalPaper "p. 1415, footnote 4"
        "derive charge-conjugation violation conditionally"
        .reconstructedStep]
  | .retainOpenExperimentalScope =>
      [originalPaper "p. 1414"
        "defer time reversal and retain incomplete follow-up controls"]
  | .deriveDiscreteSymmetryScope =>
      [originalPaper "pp. 1414-1415"
        "assemble the qualified discrete-symmetry assessment"]
  | .assembleCompleteResult =>
      [originalPaper "pp. 1413-1415"
        "collect all routes without erasing calibration, controls, imported inputs, roughness, or open work"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def selectedTestRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .selectedDecayAndTest, kind := .decaySelectionAndDirectionalTest,
    dependsOn := [],
    steps := [.stateExperimentSetup, .supplyDecayClassification,
      .deriveSelectedTest],
    outputs := [.selectedTest] }

def calibrationRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .polarizationCalibration,
    kind := .gammaAnisotropyPolarizationCalibration,
    dependsOn := [.selectedDecayAndTest],
    steps := [.supplyPolarizationCalibration,
      .deriveCalibratedPolarization, .retainGammaFigureFormula],
    outputs := [.calibratedPolarization, .gammaFigureFormula] }

def asymmetryRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .betaAsymmetryObservation, kind := .timeCorrelatedBetaAsymmetry,
    dependsOn := [.polarizationCalibration],
    steps := [.supplyBetaObservation, .deriveBetaAsymmetry,
      .retainBetaFigureFormula],
    outputs := [.betaAsymmetry, .betaFigureFormula] }

def controlsRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .artifactControls, kind := .reversalAndUnpolarizedSpecimenControls,
    dependsOn := [.betaAsymmetryObservation],
    steps := [.supplyControlObservations, .retainNullControlFormula,
      .supplyArtifactExclusion,
      .deriveArtifactControls],
    outputs := [.nullControlFormula, .artifactControls] }

def parityRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .parityViolation,
    kind := .controlledAngularAsymmetryParityFalsification,
    dependsOn := [.artifactControls],
    steps := [.supplyParityPrediction, .supplyParityInterpretation,
      .deriveParityViolation],
    outputs := [.parityViolation] }

def parameterRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .roughParameterEstimate, kind := .roughCorrectedCoefficientEstimate,
    dependsOn := [.betaAsymmetryObservation],
    steps := [.supplyParameterCalculation, .retainParameterFormula,
      .deriveSignedCoefficientInference,
      .retainPrecisionScope, .deriveParameterEstimate],
    outputs := [.parameterEstimate, .precisionScope] }

def discreteRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .discreteSymmetryScope,
    kind := .conditionalChargeAndOpenTimeReversal,
    dependsOn := [.parityViolation],
    steps := [.supplyCouplingCalculation, .stateImportedChargeInputs,
      .supplyChargeCalculation, .retainOpenExperimentalScope,
      .deriveDiscreteSymmetryScope],
    outputs := [.discreteSymmetryScope, .openExperimentalScope] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeAssessment, kind := .completeExperimentalAssessment,
    dependsOn := [.selectedDecayAndTest, .polarizationCalibration,
      .betaAsymmetryObservation, .artifactControls, .parityViolation,
      .roughParameterEstimate, .discreteSymmetryScope],
    steps := [.assembleCompleteResult],
    outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [selectedTestRoute, calibrationRoute, asymmetryRoute, controlsRoute,
    parityRoute, parameterRoute, discreteRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Wu et al. cobalt-60 beta-decay parity test (1957)"
    sources :=
      [originalPaper "pp. 1413-1415"
        "complete original Physical Review letter, including continued footnote 4"]
    claims := claims
    steps := steps
    mainConclusion := .completeResult }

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
    selectedTestRoute.dependsOn = [] ∧
      calibrationRoute.dependsOn = [.selectedDecayAndTest] ∧
      asymmetryRoute.dependsOn = [.polarizationCalibration] ∧
      controlsRoute.dependsOn = [.betaAsymmetryObservation] ∧
      parityRoute.dependsOn = [.artifactControls] ∧
      parameterRoute.dependsOn = [.betaAsymmetryObservation] ∧
      discreteRoute.dependsOn = [.parityViolation] ∧
      completeRoute.dependsOn =
        [.selectedDecayAndTest, .polarizationCalibration,
          .betaAsymmetryObservation, .artifactControls, .parityViolation,
          .roughParameterEstimate, .discreteSymmetryScope] := by
  native_decide

theorem local_experiment_setup_is_independent_hypothesis :
    argument.stepRule? .stateExperimentSetup =
      some ([], .experimentSetup) := by
  native_decide

theorem experimental_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyDecayClassification =
        some ([], .decayClassification) ∧
      argument.stepRule? .supplyPolarizationCalibration =
        some ([], .calibrationCalculation) ∧
      argument.stepRule? .supplyBetaObservation =
        some ([], .asymmetryCalculation) ∧
      argument.stepRule? .supplyControlObservations =
        some ([], .controlCalculation) ∧
      argument.stepRule? .supplyArtifactExclusion =
        some ([], .artifactCalculation) ∧
      argument.stepRule? .supplyParityPrediction =
        some ([], .parityPrediction) ∧
      argument.stepRule? .supplyParityInterpretation =
        some ([], .parityInterpretation) := by
  decide

theorem parameter_and_discrete_scope_inputs_are_independent_hypotheses :
    argument.stepRule? .supplyParameterCalculation =
        some ([], .parameterCalculation) ∧
      argument.stepRule? .retainPrecisionScope =
        some ([], .precisionScope) ∧
      argument.stepRule? .supplyCouplingCalculation =
        some ([], .couplingCalculation) ∧
      argument.stepRule? .stateImportedChargeInputs =
        some ([], .chargeInputs) ∧
      argument.stepRule? .supplyChargeCalculation =
        some ([], .chargeCalculation) ∧
      argument.stepRule? .retainOpenExperimentalScope =
        some ([], .openExperimentalScope) := by
  decide

theorem printed_parameter_formula_step_applies_exact_calculation_inputs :
    argument.stepRule? .retainParameterFormula =
      some ([.betaAsymmetry, .parameterCalculation],
        .parameterFormula) ∧
      argument.stepRule? .deriveSignedCoefficientInference =
        some ([.betaAsymmetry, .parameterFormula],
          .signedCoefficientInference) := by
  decide

theorem source_contracts_are_independent_hypotheses :
    (argument.stepRule? .supplyDecayClassification =
        some ([], .decayClassification) ∧
      argument.stepRule? .supplyPolarizationCalibration =
        some ([], .calibrationCalculation) ∧
      argument.stepRule? .supplyBetaObservation =
        some ([], .asymmetryCalculation) ∧
      argument.stepRule? .supplyControlObservations =
        some ([], .controlCalculation) ∧
      argument.stepRule? .supplyArtifactExclusion =
        some ([], .artifactCalculation) ∧
      argument.stepRule? .supplyParityPrediction =
        some ([], .parityPrediction) ∧
      argument.stepRule? .supplyParityInterpretation =
        some ([], .parityInterpretation)) ∧
      (argument.stepRule? .supplyParameterCalculation =
          some ([], .parameterCalculation) ∧
        argument.stepRule? .retainPrecisionScope =
          some ([], .precisionScope) ∧
        argument.stepRule? .supplyCouplingCalculation =
          some ([], .couplingCalculation) ∧
        argument.stepRule? .stateImportedChargeInputs =
          some ([], .chargeInputs) ∧
        argument.stepRule? .supplyChargeCalculation =
          some ([], .chargeCalculation) ∧
        argument.stepRule? .retainOpenExperimentalScope =
          some ([], .openExperimentalScope)) := by
  exact
    ⟨experimental_contracts_are_independent_hypotheses,
      parameter_and_discrete_scope_inputs_are_independent_hypotheses⟩

theorem established_results_consume_selected_inputs_and_contracts :
    argument.stepRule? .deriveSelectedTest =
        some ([.experimentSetup, .decayClassification], .selectedTest) ∧
      argument.stepRule? .deriveCalibratedPolarization =
        some ([.selectedTest, .calibrationCalculation],
          .calibratedPolarization) ∧
      argument.stepRule? .deriveBetaAsymmetry =
        some ([.calibratedPolarization, .gammaFigureFormula,
          .asymmetryCalculation],
          .betaAsymmetry) ∧
      argument.stepRule? .deriveArtifactControls =
        some ([.betaAsymmetry, .betaFigureFormula, .controlCalculation,
          .nullControlFormula, .artifactCalculation],
          .artifactControls) ∧
      argument.stepRule? .deriveParityViolation =
        some ([.artifactControls, .parityPrediction,
          .parityInterpretation], .parityViolation) ∧
      argument.stepRule? .deriveParameterEstimate =
        some ([.betaAsymmetry, .parameterCalculation, .parameterFormula,
          .signedCoefficientInference, .precisionScope],
          .parameterEstimate) ∧
      argument.stepRule? .deriveDiscreteSymmetryScope =
        some ([.parityViolation, .couplingCalculation, .chargeInputs,
          .chargeCalculation, .openExperimentalScope],
          .discreteSymmetryScope) := by
  decide

/-- Figure 2's measured gamma quotient, field-resolved beta branches, and
separate null specimens all remain explicit dependencies of parity failure. -/
theorem parity_violation_retains_figure_two_and_null_control_evidence :
    argument.ClaimReliesOnStep
        .parityViolation .retainGammaFigureFormula ∧
      argument.ClaimReliesOnStep
          .parityViolation .retainBetaFigureFormula ∧
        argument.ClaimReliesOnStep
          .parityViolation .retainNullControlFormula := by
  decide

theorem parity_route_consumes_controls_without_repeating_embedded_evidence :
    argument.stepRule? .deriveParityViolation =
        some ([.artifactControls, .parityPrediction,
          .parityInterpretation], .parityViolation) ∧
      parityRoute.dependsOn = [.artifactControls] := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .calibratedPolarization .deriveSelectedTest ∧
      argument.ClaimReliesOnStep
        .betaAsymmetry .deriveCalibratedPolarization ∧
      argument.ClaimReliesOnStep
        .artifactControls .deriveBetaAsymmetry ∧
      argument.ClaimReliesOnStep
        .parityViolation .deriveArtifactControls ∧
      argument.ClaimReliesOnStep
        .parameterEstimate .deriveBetaAsymmetry ∧
      argument.ClaimReliesOnStep
        .discreteSymmetryScope .deriveParityViolation := by
  native_decide

theorem parameter_result_retains_printed_formula_step :
    argument.ClaimReliesOnStep
        .parameterEstimate .retainParameterFormula ∧
      argument.ClaimReliesOnStep
        .parameterEstimate .deriveSignedCoefficientInference := by
  native_decide

theorem complete_result_depends_on_every_scoped_branch :
    argument.ClaimReliesOnStep
        .completeResult .deriveSelectedTest ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveCalibratedPolarization ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveBetaAsymmetry ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveArtifactControls ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveParityViolation ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveParameterEstimate ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveDiscreteSymmetryScope := by
  native_decide

theorem parity_result_retains_physical_and_interpretive_bridges :
    argument.ClaimReliesOnJustification
        .parityViolation .physicalPrinciple ∧
      argument.ClaimReliesOnJustification
        .parityViolation .interpretiveInference := by
  decide

theorem parameter_result_retains_approximation_and_open_precision :
    argument.ClaimReliesOnJustification
        .parameterEstimate .controlledApproximation ∧
      argument.ClaimReliesOnJustification
        .parameterEstimate .openObligation := by
  decide

theorem discrete_result_retains_imported_input_and_open_scope :
    argument.ClaimReliesOnJustification
        .discreteSymmetryScope .importedResult ∧
      argument.ClaimReliesOnJustification
        .discreteSymmetryScope .openObligation := by
  decide

theorem complete_result_retains_evidence_approximation_import_and_open_scope :
    argument.ClaimReliesOnJustification
        .completeResult .paperDerivation ∧
      argument.ClaimReliesOnJustification
          .completeResult .controlledApproximation ∧
        argument.ClaimReliesOnJustification
            .completeResult .importedResult ∧
          argument.ClaimReliesOnJustification
            .completeResult .openObligation := by
  decide

end PhysicsLogic.Papers.WuEtAl1957
