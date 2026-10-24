import PhysicsLogic.Logic.Route

/-!
# Fixsen et al. 1996 Source Map

Auxiliary provenance, epistemic classification, and route order for the
primary proposition-valued formalization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.FixsenEtAl1996

open PhysicsLogic.Logic

inductive Atom where
  | firasObservationSetup
  | fullDataReductionCalculation
  | fullDataReduction
  | componentSeparationCalculation
  | uncertaintyCalculation
  | alternateAnalysisRobustnessCalculation
  | monopoleDetectionCalculation
  | microwaveBackgroundDetected
  | blackbodySpectrumCalculation
  | linearFitFormula
  | blackbodySpectrum
  | temperatureScaleCalculation
  | temperatureScaleResult
  | dipoleAnalysisCalculation
  | dipoleAnalysis
  | distortionLimitCalculation
  | distortionFormula
  | distortionLimits
  | wrightInterpretationImported
  | energyReleaseInterpretationCalculation
  | energyReleaseInterpretation
  | calibratorAccountDeferred
  | completePaperResult
deriving DecidableEq, Repr

inductive ClaimId where
  | setup
  | reductionCalculation
  | reductionResult
  | separationCalculation
  | uncertaintyCalculation
  | robustnessCalculation
  | detectionCalculation
  | detectionResult
  | blackbodyCalculation
  | linearFormula
  | blackbodyResult
  | temperatureCalculation
  | temperatureResult
  | dipoleCalculation
  | dipoleResult
  | distortionCalculation
  | distortionFormula
  | distortionResult
  | importedInterpretation
  | energyReleaseCalculation
  | energyReleaseResult
  | calibratorDeferred
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateSetup
  | calculateDataReduction
  | deriveDataReduction
  | calculateComponentSeparation
  | calculateUncertainty
  | calculateAlternateRobustness
  | calculateMonopoleDetection
  | deriveMonopoleDetection
  | calculateBlackbodyFit
  | retainLinearFitFormula
  | deriveBlackbodyResult
  | calculateTemperatureScale
  | deriveTemperatureResult
  | calculateDipole
  | deriveDipoleResult
  | calculateDistortionLimits
  | retainDistortionFormula
  | deriveDistortionLimits
  | importWrightInterpretation
  | supplyEnergyReleaseInterpretationCalculation
  | deriveEnergyReleaseResult
  | retainCalibratorDeferral
  | deriveCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | fullDataReduction
  | monopoleDetection
  | blackbodySpectrum
  | temperatureScale
  | dipoleAnalysis
  | distortionLimits
  | energyReleaseInterpretation
  | qualifiedScope
  | completePaper
deriving DecidableEq, Repr

inductive RouteKind where
  | calibratedFullMissionPipeline
  | spatiallySeparatedRobustMonopole
  | planckSpectrumAndResidual
  | threeMethodTemperatureAssessment
  | thermalDipoleAssessment
  | chemicalPotentialAndComptonBounds
  | importedCosmologicalConversion
  | deferredCalibrationDetail
  | completeScopedArgument
deriving DecidableEq, Repr

def originalPaper
    (part description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "D. J. Fixsen et al., The Cosmic Microwave Background Spectrum from the Full COBE FIRAS Data Set, Astrophysical Journal 473, 576-587 (1996), astro-ph/9605054v1"
    locator := part ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .setup .firasObservationSetup .setupPremise
      [originalPaper "Sections 1-2"
        "select the differential FIRAS instrument, 2-to-21 inverse-centimeter band, 320 rather than 256 spectral samples, external blackbody emissivity above 0.99997, Galactic and instrument components, and alternate-analysis suite"],
    paperClaim .reductionCalculation .fullDataReductionCalculation
      .intermediate
      [originalPaper "Section 3"
        "sort, deglitch, weight, transform, calibrate, barycenter-correct, and destripe the sky data while propagating covariance"],
    paperClaim .reductionResult .fullDataReduction .mainConclusion
      [originalPaper "Sections 2-3"
        "produce calibrated destriped spectra for the observed sky pixels"
        .normalizedStatement],

    paperClaim .separationCalculation .componentSeparationCalculation
      .intermediate
      [originalPaper "Section 5, eq. (2)"
        "fit monopole, dipole, and one or two Galactic spatial components independently at each frequency"],
    paperClaim .uncertaintyCalculation .uncertaintyCalculation .intermediate
      [originalPaper "Sections 3.3 and 5"
        "propagate statistical covariance and component-fit uncertainty to the monopole spectrum"],
    paperClaim .robustnessCalculation
      .alternateAnalysisRobustnessCalculation .intermediate
      [originalPaper "Section 5"
        "vary Galactic templates, cuts, subsets, and chi-square thresholds and use the cloud of solutions to assess systematics"],
    paperClaim .detectionCalculation .monopoleDetectionCalculation
      .intermediate
      [originalPaper "Sections 5 and 6"
        "interpret the calibrated, spatially separated, robustness-tested monopole as the microwave background component"
        .normalizedStatement],
    paperClaim .detectionResult .microwaveBackgroundDetected .mainConclusion
      [originalPaper "Sections 5 and 6"
        "retain the detected CMBR monopole spectrum after Galactic component separation"],

    paperClaim .blackbodyCalculation .blackbodySpectrumCalculation
      .intermediate
      [originalPaper "Section 6, eq. (3)"
        "fit every selected frequency to Planck intensity plus a retained residual from temperature shift, residual Galactic term, and optional distortion"],
    paperClaim .linearFormula .linearFitFormula .intermediate
      [originalPaper "Section 6, eq. (3)"
        "retain the printed I_0 linear fit with temperature-shift, residual-Galactic, and one selected distortion-derivative terms"],
    paperClaim .blackbodyResult .blackbodySpectrum .mainConclusion
      [originalPaper "Abstract; Sections 6 and 8"
        "the monopole is well fit, not exactly equal, to a blackbody with weighted rms deviations below 50 parts per million of peak brightness",
       originalPaper "Table 4"
        "at 2.27 inverse centimeters retain the 5 kJy/sr residual, 14 kJy/sr one-sigma uncertainty, and nonzero 4 kJy/sr Galactic foreground at the pole",
       originalPaper "dipole-spectrum figure caption"
        "use the approximately 400 MJy/sr uniform-background peak only as an approximate scale, not an exact calibrated intensity"],

    paperClaim .temperatureCalculation .temperatureScaleCalculation
      .intermediate
      [originalPaper "Section 4"
        "compare external thermometry 2.730 +/- 0.001 K, color temperature 2.7255 +/- 0.0009 K, and dipole temperature 2.717 +/- 0.007 K; the color and dipole methods share a frequency calibration"],
    paperClaim .temperatureResult .temperatureScaleResult .mainConclusion
      [originalPaper "Sections 3-6"
        "record, calibrate, and spatially separate the spectra and fit the detected monopole by a Planck spectrum",
       originalPaper "Section 4"
        "establish the adopted CMBR value of 2.728 plus or minus 0.004 K at 95 percent confidence while retaining systematics domination, nonstatistical status, and apparently remaining systematic errors"],

    paperClaim .dipoleCalculation .dipoleAnalysisCalculation .intermediate
      [originalPaper "Section 5.2 and Table 2"
        "correct the 3.369 mK raw dipole by 0.003 mK to 3.372 mK; retain 0.004 mK statistical and 0.006 mK Galactic systematic errors and their rounded 0.007 mK result"],
    paperClaim .dipoleResult .dipoleAnalysis .mainConclusion
      [originalPaper "Sections 5.2 and 8"
        "obtain Galactic direction (264.14,48.26) degrees with distinct 0.15-degree one-sigma and 0.30-degree 95-percent intervals; 371 km/s requires the separate Doppler interpretation"],

    paperClaim .distortionCalculation .distortionLimitCalculation
      .intermediate
      [originalPaper "Sections 6.2-6.3"
        "fit chemical-potential and Comptonization deviations separately, not jointly; chemical-potential distortions occupy 10^5 < z < 3 times 10^6 while Compton distortions occupy z < 10^5"],
    paperClaim .distortionFormula .distortionFormula .intermediate
      [originalPaper "Sections 6.2-6.3, eqs. (4)-(7)"
        "retain the Bose-Einstein spectrum, its chemical-potential derivative, the optical-depth definition of y, and the Compton distortion shape"],
    paperClaim .distortionResult .distortionLimits .mainConclusion
      [originalPaper "Abstract; Sections 6 and 8"
        "derive the 95 percent limits absolute mu below 9 times 10 to the minus 5 and absolute y below 15 times 10 to the minus 6"],

    paperClaim .importedInterpretation .wrightInterpretationImported
      .intermediate
      [originalPaper "Section 7"
        "import the Wright et al. fractional-energy conversions Delta U / U = 0.71 mu and Delta U / U = 4 y"],
    paperClaim .energyReleaseCalculation
      .energyReleaseInterpretationCalculation .intermediate
      [originalPaper "Section 7"
        "apply the imported conversion to the FIRAS distortion limits to interpret the allowed post-Big-Bang energy release"
        .normalizedStatement],
    paperClaim .energyReleaseResult .energyReleaseInterpretation
      .mainConclusion
      [originalPaper "Sections 6.3 and 7"
        "use the imported conversion to constrain post-Big-Bang energy release"],
    paperClaim .calibratorDeferred .calibratorAccountDeferred .intermediate
      [originalPaper "Section 2"
        "state that the full external-calibrator account will be covered in a future paper"],
    paperClaim .completeResult .completePaperResult .mainConclusion
      [originalPaper "Sections 1-8"
        "assemble the full-data reduction, monopole, blackbody, temperature, dipole, distortion, interpretation, and scope routes"
        .normalizedStatement]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateSetup, premises := [], conclusion := .setup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .calculateDataReduction, premises := [],
      conclusion := .reductionCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveDataReduction,
      premises := [.setup, .reductionCalculation],
      conclusion := .reductionResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .calculateComponentSeparation,
      premises := [], conclusion := .separationCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .calculateUncertainty,
      premises := [],
      conclusion := .uncertaintyCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .calculateAlternateRobustness,
      premises := [],
      conclusion := .robustnessCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .calculateMonopoleDetection,
      premises := [], conclusion := .detectionCalculation,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .deriveMonopoleDetection,
      premises := [.reductionResult, .separationCalculation,
        .uncertaintyCalculation, .robustnessCalculation,
        .detectionCalculation],
      conclusion := .detectionResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .calculateBlackbodyFit, premises := [],
      conclusion := .blackbodyCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainLinearFitFormula,
      premises := [.detectionResult, .blackbodyCalculation],
      conclusion := .linearFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveBlackbodyResult,
      premises := [.detectionResult, .blackbodyCalculation,
        .linearFormula],
      conclusion := .blackbodyResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .calculateTemperatureScale,
      premises := [],
      conclusion := .temperatureCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveTemperatureResult,
      premises := [.reductionResult, .detectionResult, .blackbodyResult,
        .temperatureCalculation],
      conclusion := .temperatureResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .calculateDipole, premises := [],
      conclusion := .dipoleCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveDipoleResult,
      premises := [.reductionResult, .dipoleCalculation],
      conclusion := .dipoleResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .calculateDistortionLimits, premises := [],
      conclusion := .distortionCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainDistortionFormula,
      premises := [.blackbodyResult, .distortionCalculation],
      conclusion := .distortionFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveDistortionLimits,
      premises := [.blackbodyResult, .distortionCalculation,
        .distortionFormula],
      conclusion := .distortionResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .importWrightInterpretation, premises := [],
      conclusion := .importedInterpretation, inference := .introduce,
      justification := .importedResult },
    { id := .supplyEnergyReleaseInterpretationCalculation, premises := [],
      conclusion := .energyReleaseCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveEnergyReleaseResult,
      premises := [.distortionResult, .importedInterpretation,
        .energyReleaseCalculation],
      conclusion := .energyReleaseResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainCalibratorDeferral, premises := [],
      conclusion := .calibratorDeferred, inference := .introduce,
      justification := .deferredCalculation },

    { id := .deriveCompleteResult,
      premises := [.reductionResult, .detectionResult, .blackbodyResult,
        .temperatureResult, .dipoleResult, .distortionResult,
        .energyReleaseResult, .calibratorDeferred],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .paperDerivation }
  ]

def stepSources : StepId -> List SourceRef
  | .stateSetup => [originalPaper "Sections 1-2" "FIRAS setup"]
  | .calculateDataReduction =>
      [originalPaper "Section 3" "full data-reduction pipeline"]
  | .deriveDataReduction =>
      [originalPaper "Sections 3-5" "calibrated pixel spectra"]
  | .calculateComponentSeparation =>
      [originalPaper "Section 5" "spatial template fit"]
  | .calculateUncertainty =>
      [originalPaper "Sections 3.3 and 5" "propagated uncertainty"]
  | .calculateAlternateRobustness =>
      [originalPaper "Section 5" "alternate analysis cloud"]
  | .calculateMonopoleDetection =>
      [originalPaper "Sections 5 and 6" "monopole interpretation"]
  | .deriveMonopoleDetection =>
      [originalPaper "Sections 5 and 6" "detected CMBR monopole"]
  | .calculateBlackbodyFit =>
      [originalPaper "Section 6" "Planck-spectrum fit"]
  | .retainLinearFitFormula =>
      [originalPaper "Section 6, eq. (3)"
        "retain the selected linear-fit formula before the blackbody result"]
  | .deriveBlackbodyResult =>
      [originalPaper "Abstract; Section 8" "blackbody result"]
  | .calculateTemperatureScale =>
      [originalPaper "Section 4" "three temperature methods"]
  | .deriveTemperatureResult =>
      [originalPaper "Sections 3-6"
        "recorded calibrated monopole and Planck fit",
       originalPaper "Section 4"
        "operationally established systematics-dominated CMBR temperature"]
  | .calculateDipole => [originalPaper "Section 5.2" "dipole calculation"]
  | .deriveDipoleResult => [originalPaper "Section 8" "dipole result"]
  | .calculateDistortionLimits =>
      [originalPaper "Sections 6.2-6.3" "mu and y fits"]
  | .retainDistortionFormula =>
      [originalPaper "Sections 6.2-6.3, eqs. (4)-(7)"
        "retain the selected distortion formulas before the limit result"]
  | .deriveDistortionLimits =>
      [originalPaper "Abstract; Section 8" "distortion limits"]
  | .importWrightInterpretation =>
      [originalPaper "Section 7" "imported energy-release conversion"]
  | .supplyEnergyReleaseInterpretationCalculation =>
      [originalPaper "Section 7" "energy-release interpretation calculation"]
  | .deriveEnergyReleaseResult =>
      [originalPaper "Sections 6.3 and 7" "energy-release bounds"]
  | .retainCalibratorDeferral =>
      [originalPaper "Section 2" "future calibrator paper"]
  | .deriveCompleteResult =>
      [originalPaper "Sections 1-8" "complete paper argument"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def reductionRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .fullDataReduction,
    kind := .calibratedFullMissionPipeline,
    dependsOn := [],
    steps := [.stateSetup, .calculateDataReduction, .deriveDataReduction],
    outputs := [.setup, .reductionResult] }

def detectionRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .monopoleDetection,
    kind := .spatiallySeparatedRobustMonopole,
    dependsOn := [.fullDataReduction],
    steps := [.calculateComponentSeparation, .calculateUncertainty,
      .calculateAlternateRobustness, .calculateMonopoleDetection,
      .deriveMonopoleDetection],
    outputs := [.detectionResult] }

def blackbodyRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .blackbodySpectrum,
    kind := .planckSpectrumAndResidual,
    dependsOn := [.monopoleDetection],
    steps := [.calculateBlackbodyFit, .retainLinearFitFormula,
      .deriveBlackbodyResult],
    outputs := [.linearFormula, .blackbodyResult] }

def temperatureRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .temperatureScale,
    kind := .threeMethodTemperatureAssessment,
    dependsOn := [.fullDataReduction, .blackbodySpectrum],
    steps := [.calculateTemperatureScale, .deriveTemperatureResult],
    outputs := [.temperatureResult] }

def dipoleRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .dipoleAnalysis,
    kind := .thermalDipoleAssessment,
    dependsOn := [.fullDataReduction],
    steps := [.calculateDipole, .deriveDipoleResult],
    outputs := [.dipoleResult] }

def distortionRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .distortionLimits,
    kind := .chemicalPotentialAndComptonBounds,
    dependsOn := [.blackbodySpectrum],
    steps := [.calculateDistortionLimits, .retainDistortionFormula,
      .deriveDistortionLimits],
    outputs := [.distortionFormula, .distortionResult] }

def energyRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .energyReleaseInterpretation,
    kind := .importedCosmologicalConversion,
    dependsOn := [.distortionLimits],
    steps := [.importWrightInterpretation,
      .supplyEnergyReleaseInterpretationCalculation,
      .deriveEnergyReleaseResult],
    outputs := [.energyReleaseResult] }

def scopeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .qualifiedScope,
    kind := .deferredCalibrationDetail,
    dependsOn := [],
    steps := [.retainCalibratorDeferral],
    outputs := [.calibratorDeferred] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completePaper,
    kind := .completeScopedArgument,
    dependsOn := [.fullDataReduction, .monopoleDetection,
      .blackbodySpectrum, .temperatureScale, .dipoleAnalysis,
      .distortionLimits, .energyReleaseInterpretation, .qualifiedScope],
    steps := [.deriveCompleteResult],
    outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [reductionRoute, detectionRoute, blackbodyRoute, temperatureRoute,
    dipoleRoute, distortionRoute, energyRoute, scopeRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Full COBE FIRAS microwave-background spectrum (1996)"
    sources := [originalPaper "Sections 1-8" "complete author version"]
    claims := claims
    steps := steps
    mainConclusion := .blackbodyResult }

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
    reductionRoute.dependsOn = [] ∧
      detectionRoute.dependsOn = [.fullDataReduction] ∧
      blackbodyRoute.dependsOn = [.monopoleDetection] ∧
      temperatureRoute.dependsOn =
        [.fullDataReduction, .blackbodySpectrum] ∧
      dipoleRoute.dependsOn = [.fullDataReduction] ∧
      distortionRoute.dependsOn = [.blackbodySpectrum] ∧
      energyRoute.dependsOn = [.distortionLimits] ∧
      scopeRoute.dependsOn = [] ∧
      completeRoute.dependsOn =
        [.fullDataReduction, .monopoleDetection,
          .blackbodySpectrum, .temperatureScale, .dipoleAnalysis,
          .distortionLimits, .energyReleaseInterpretation,
          .qualifiedScope] := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .detectionResult .deriveDataReduction ∧
      argument.ClaimReliesOnStep
        .linearFormula .deriveMonopoleDetection ∧
      argument.ClaimReliesOnStep
        .blackbodyResult .deriveMonopoleDetection ∧
      argument.ClaimReliesOnStep
        .blackbodyResult .retainLinearFitFormula ∧
      argument.ClaimReliesOnStep
        .temperatureResult .deriveDataReduction ∧
      argument.ClaimReliesOnStep
        .temperatureResult .deriveMonopoleDetection ∧
      argument.ClaimReliesOnStep
        .temperatureResult .deriveBlackbodyResult ∧
      argument.ClaimReliesOnStep
        .dipoleResult .deriveDataReduction ∧
      argument.ClaimReliesOnStep
        .distortionFormula .deriveBlackbodyResult ∧
      argument.ClaimReliesOnStep
        .distortionResult .deriveBlackbodyResult ∧
      argument.ClaimReliesOnStep
        .distortionResult .retainDistortionFormula ∧
      argument.ClaimReliesOnStep
        .energyReleaseResult .deriveDistortionLimits ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveDataReduction ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveMonopoleDetection ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveBlackbodyResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveTemperatureResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveDipoleResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveDistortionLimits ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveEnergyReleaseResult ∧
      argument.ClaimReliesOnStep
        .completeResult .retainCalibratorDeferral := by
  native_decide

theorem energy_release_result_retains_imported_interpretation :
    argument.ClaimReliesOnJustification .energyReleaseResult
      .importedResult := by
  decide

theorem calculation_contracts_are_independent_hypotheses :
    argument.stepRule? .calculateDataReduction =
        some ([], .reductionCalculation) ∧
      argument.stepRule? .calculateComponentSeparation =
        some ([], .separationCalculation) ∧
      argument.stepRule? .calculateUncertainty =
        some ([], .uncertaintyCalculation) ∧
      argument.stepRule? .calculateAlternateRobustness =
        some ([], .robustnessCalculation) ∧
      argument.stepRule? .calculateMonopoleDetection =
        some ([], .detectionCalculation) ∧
      argument.stepRule? .calculateBlackbodyFit =
        some ([], .blackbodyCalculation) ∧
      argument.stepRule? .calculateTemperatureScale =
        some ([], .temperatureCalculation) ∧
      argument.stepRule? .calculateDipole =
        some ([], .dipoleCalculation) ∧
      argument.stepRule? .calculateDistortionLimits =
        some ([], .distortionCalculation) ∧
      argument.stepRule?
          .supplyEnergyReleaseInterpretationCalculation =
        some ([], .energyReleaseCalculation) := by
  native_decide

theorem result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveDataReduction =
        some ([.setup, .reductionCalculation], .reductionResult) ∧
      argument.stepRule? .deriveMonopoleDetection =
        some ([.reductionResult, .separationCalculation,
          .uncertaintyCalculation, .robustnessCalculation,
          .detectionCalculation], .detectionResult) ∧
      argument.stepRule? .retainLinearFitFormula =
        some ([.detectionResult, .blackbodyCalculation],
          .linearFormula) ∧
      argument.stepRule? .deriveBlackbodyResult =
        some ([.detectionResult, .blackbodyCalculation,
          .linearFormula],
          .blackbodyResult) ∧
      argument.stepRule? .deriveTemperatureResult =
        some ([.reductionResult, .detectionResult, .blackbodyResult,
          .temperatureCalculation], .temperatureResult) ∧
      argument.stepRule? .deriveDipoleResult =
        some ([.reductionResult, .dipoleCalculation], .dipoleResult) ∧
      argument.stepRule? .retainDistortionFormula =
        some ([.blackbodyResult, .distortionCalculation],
          .distortionFormula) ∧
      argument.stepRule? .deriveDistortionLimits =
        some ([.blackbodyResult, .distortionCalculation,
          .distortionFormula],
          .distortionResult) ∧
      argument.stepRule? .deriveEnergyReleaseResult =
        some ([.distortionResult, .importedInterpretation,
          .energyReleaseCalculation], .energyReleaseResult) ∧
      argument.stepRule? .deriveCompleteResult =
        some ([.reductionResult, .detectionResult, .blackbodyResult,
          .temperatureResult, .dipoleResult, .distortionResult,
          .energyReleaseResult, .calibratorDeferred],
          .completeResult) := by
  native_decide

theorem blackbody_and_distortion_routes_expose_section_six_formulas :
    argument.stepRule? .retainLinearFitFormula =
        some ([.detectionResult, .blackbodyCalculation],
          .linearFormula) ∧
      blackbodyRoute.outputs.contains .linearFormula = true ∧
        argument.stepRule? .retainDistortionFormula =
          some ([.blackbodyResult, .distortionCalculation],
            .distortionFormula) ∧
          distortionRoute.outputs.contains .distortionFormula = true := by
  native_decide

theorem complete_result_retains_deferred_calibrator_account :
    argument.ClaimReliesOnJustification .completeResult
      .deferredCalculation := by
  decide

end PhysicsLogic.Papers.FixsenEtAl1996
