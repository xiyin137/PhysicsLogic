import PhysicsLogic.Logic.Route

/-!
# Epelbaum-Gloeckle-Meissner 1999 Source Map

Auxiliary primary-source provenance and argument order for the paper-local
semantic formalization. This graph does not supply any physics premise.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.EpelbaumGloeckleMeissner1999

open PhysicsLogic.Logic

inductive Atom where
  | potentialInputSetup
  | finitePotentialCalculation
  | finitePotentialResult
  | regulatorSetup
  | regulatorCalculation
  | regulatorFormulaPackage
  | regulatedPotentialResult
  | iterationSetup
  | lippmannSchwingerCalculation
  | lippmannSchwingerFormulaPackage
  | iteratedDynamicsResult
  | calibrationSetup
  | lowWaveFitCalculation
  | nineContactsFixed
  | lowWaveAgreement
  | calibrationResult
  | predictionSetup
  | targetExcludedFromFit
  | targetParameterFree
  | partialWaveCalculation
  | partialWaveAgreement
  | predictionResult
  | deuteronCalculation
  | bindingEnergyNotFitted
  | dStateProbabilityNotObservable
  | spuriousStatesOutsideRegime
  | deuteronResult
  | selectedNnloPotential
  | deltaCalculation
  | deltaExtensionIncomplete
  | deltaQuantitativeConclusionOpen
  | deltaResult
  | higherOrderRepairExpectation
  | completeScopedResult
deriving DecidableEq, Repr

inductive ClaimId where
  | potentialSetup
  | potentialCalculation
  | potentialResult
  | regulatorSetup
  | regulatorCalculation
  | regulatorFormula
  | regulatorResult
  | iterationSetup
  | iterationCalculation
  | lippmannSchwingerFormula
  | dynamicsResult
  | calibrationSetup
  | fitCalculation
  | contactsFixed
  | fitAgreement
  | calibrationResult
  | predictionSetup
  | targetExcluded
  | targetParameterFree
  | predictionCalculation
  | targetAgreement
  | predictionResult
  | deuteronCalculation
  | bindingNotFitted
  | dStateNotObservable
  | spuriousOutside
  | deuteronResult
  | selectedNnloPotential
  | deltaCalculation
  | deltaIncomplete
  | deltaOpen
  | deltaResult
  | higherOrderExpectation
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | statePotentialSetup
  | supplyPotentialCalculation
  | derivePotentialResult
  | stateRegulatorSetup
  | supplyRegulatorCalculation
  | retainRegulatorFormula
  | deriveRegulatorResult
  | stateIterationSetup
  | supplyIterationCalculation
  | retainLippmannSchwingerFormula
  | deriveDynamicsResult
  | stateCalibrationSetup
  | supplyFitCalculation
  | deriveContactsFixed
  | deriveFitAgreement
  | deriveCalibrationResult
  | statePredictionSetup
  | retainTargetExcluded
  | retainTargetParameterFree
  | supplyPredictionCalculation
  | deriveTargetAgreement
  | derivePredictionResult
  | supplyDeuteronCalculation
  | retainBindingNotFitted
  | retainDStateNotObservable
  | retainSpuriousOutside
  | deriveDeuteronResult
  | stateSelectedNnloPotential
  | supplyDeltaCalculation
  | retainDeltaIncomplete
  | retainDeltaOpen
  | deriveDeltaResult
  | retainHigherOrderExpectation
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | finitePotential
  | regulatedPotential
  | iteratedDynamics
  | lowWaveCalibration
  | uncalibratedPrediction
  | deuteronAssessment
  | deltaAssessment
  | completeScopedResult
deriving DecidableEq, Repr

inductive RouteKind where
  | importedPotentialAndRenormalization
  | cutoffRegularization
  | nonperturbativeLippmannSchwinger
  | selectedPartialWaveCalibration
  | postCalibrationPartialWavePrediction
  | scopedBoundStateCalculation
  | incompleteExplicitDeltaExtension
  | completePaperAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "E. Epelbaum, W. Gloeckle, and U.-G. Meissner, Nuclear forces from chiral Lagrangians using the method of unitary transformation II: The two-nucleon system, arXiv:nucl-th/9910064v1 (1999)"
    locator := locator ++ ": " ++ description
    relation := relation }

def page
    (number : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper ("preprint p. " ++ toString number) description relation

def sectionRef
    (sectionLocator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper ("section " ++ sectionLocator) description relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .potentialSetup .potentialInputSetup .setupPremise
      [page 2 "import the Part-I energy-independent chiral potential and extend it to NNLO",
        page 3 "retain one-pion exchange at LO and two-derivative contacts at NLO"],
    paperClaim .potentialCalculation .finitePotentialCalculation .intermediate
      [sectionRef "2 and appendix A"
        "renormalize one- and two-pion exchange and contact terms through NNLO"
        .reconstructedStep],
    paperClaim .potentialResult .finitePotentialResult .mainConclusion
      [sectionRef "6, preprint pp. 18-19"
        "summarize the nonvacuously counted NNLO potential and its contact and pion-exchange content"],

    paperClaim .regulatorSetup .regulatorSetup .setupPremise
      [page 7
        "large-momentum behavior is outside the EFT and requires a symmetry-compatible cutoff"],
    paperClaim .regulatorCalculation .regulatorCalculation .intermediate
      [sectionRef "2, equations (2.17)-(2.19)"
        "apply sharp and exponential regulators and classify the exponential modification as beyond NNLO"
        .reconstructedStep],
    paperClaim .regulatorFormula .regulatorFormulaPackage .intermediate
      [sectionRef "2, equations (2.17)-(2.19)"
        "retain V-to-fVf, sharp theta cutoff, and exponential cutoff formulas as selected values"],
    paperClaim .regulatorResult .regulatedPotentialResult .mainConclusion
      [page 10
        "state the NLO and NNLO cutoff windows and the finite low-energy scope"],

    paperClaim .iterationSetup .iterationSetup .setupPremise
      [page 3
        "shallow states require resummation and pions are included at leading order and treated nonperturbatively"],
    paperClaim .iterationCalculation .lippmannSchwingerCalculation .intermediate
      [sectionRef "3, equations (3.1)-(3.9)"
        "project, solve, and interpret the regularized Lippmann-Schwinger equations"
        .reconstructedStep],
    paperClaim .lippmannSchwingerFormula
      .lippmannSchwingerFormulaPackage .intermediate
      [sectionRef "3, equations (3.1) and (3.9)"
        "retain the projected scattering and homogeneous deuteron equations with their radial measures and denominators"],
    paperClaim .dynamicsResult .iteratedDynamicsResult .mainConclusion
      [sectionRef "3, preprint pp. 7-9"
        "obtain scattering and bound-state dynamics by all-orders iteration of the regulated potential"],

    paperClaim .calibrationSetup .calibrationSetup .setupPremise
      [page 9
        "select the two S waves, four P waves, and epsilon-one below 100 MeV"],
    paperClaim .fitCalculation .lowWaveFitCalculation .intermediate
      [sectionRef "4"
        "fit the channel-separated contact combinations and compare fit procedures and cutoff choices"
        .reconstructedStep],
    paperClaim .contactsFixed .nineContactsFixed .mainConclusion
      [sectionRef "2, equations (2.3)-(2.10), and section 4, table 1"
        "retain the two S-wave pairs, four P-wave coefficients, shared directional S-D mixing coefficient, 4 + 4 + 1 count, printed NNLO coefficients, and order-specific fit and regulator choices"],
    paperClaim .fitAgreement .lowWaveAgreement .evidence
      [page 10 "the fit improves from LO to NLO to NNLO in the selected channels"],
    paperClaim .calibrationResult .calibrationResult .mainConclusion
      [sectionRef "4, preprint pp. 9-10"
        "summarize unique low-wave contact calibration below 100 MeV"],

    paperClaim .predictionSetup .predictionSetup .setupPremise
      [page 12
        "after calibration, higher energies and all other partial waves are predictions"],
    paperClaim .targetExcluded .targetExcludedFromFit .setupPremise
      [page 15
        "the three-D-one wave has no fitted NNLO contact and is parameter free"],
    paperClaim .targetParameterFree .targetParameterFree .setupPremise
      [page 15
        "the first D-wave contact appears only at the next order"],
    paperClaim .predictionCalculation .partialWaveCalculation .intermediate
      [sectionRef "5.1"
        "calculate S through peripheral phase shifts after the low-wave calibration"
        .reconstructedStep],
    paperClaim .targetAgreement .partialWaveAgreement .evidence
      [page 15
        "the parameter-free three-D-one prediction is described as very accurate"],
    paperClaim .predictionResult .predictionResult .mainConclusion
      [sectionRef "6, preprint p. 19"
        "separate fitted low waves from parameter-free higher-wave predictions"],

    paperClaim .deuteronCalculation .deuteronCalculation .intermediate
      [sectionRef "5.2 and appendix C"
        "solve the homogeneous equation and calculate the deuteron observables"
        .reconstructedStep],
    paperClaim .bindingNotFitted .bindingEnergyNotFitted .setupPremise
      [page 15 "footnote 15 explicitly excludes the deuteron binding energy from fitting the potential parameters"],
    paperClaim .dStateNotObservable .dStateProbabilityNotObservable
      .intermediate
      [page 16 "the D-state probability is explicitly classified as nonobservable and has no experimental table-6 entry"],
    paperClaim .spuriousOutside .spuriousStatesOutsideRegime .intermediate
      [page 17
        "the 47.1 GeV and 2.5 GeV deep NNLO states exceed the 1.05 GeV cutoff and do not affect the selected below-350-MeV observables"],
    paperClaim .deuteronResult .deuteronResult .mainConclusion
      [sectionRef "5.2, preprint p. 16, table 6"
        "retain the NLO, NNLO, and experimental binding-energy, quadrupole, asymptotic-ratio, radius, normalization, and nonobservable D-probability values"],

    paperClaim .selectedNnloPotential .selectedNnloPotential .setupPremise
      [page 17
        "retain the ordinary NNLO potential as the comparison point for the explicit-Delta extension"],
    paperClaim .deltaCalculation .deltaCalculation .intermediate
      [sectionRef "5.3 and appendix B"
        "refit and iterate the explicit-Delta potential"
        .reconstructedStep],
    paperClaim .deltaIncomplete .deltaExtensionIncomplete .setupPremise
      [page 17
        "the NNLO-Delta construction omits dimension-two pion-nucleon interactions not generated by the isobar"],
    paperClaim .deltaOpen .deltaQuantitativeConclusionOpen .setupPremise
      [page 18
        "a systematic small-scale-expansion study is required before quantitative conclusions"],
    paperClaim .deltaResult .deltaResult .mainConclusion
      [page 18
        "retain the Delta comparison as a qualified incomplete extension"],

    paperClaim .higherOrderExpectation .higherOrderRepairExpectation
      .intermediate
      [page 15
        "expect next-order contact interactions to repair overly strong selected higher partial waves"],
    paperClaim .completeResult .completeScopedResult .mainConclusion
      [sectionRef "6"
        "assemble the finite-order potential, iteration, calibration, predictions, deuteron calculation, and qualified limitations"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .statePotentialSetup, premises := [], conclusion := .potentialSetup,
      inference := .introduce, justification := .importedResult },
    { id := .supplyPotentialCalculation, premises := [],
      conclusion := .potentialCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .derivePotentialResult,
      premises := [.potentialSetup, .potentialCalculation],
      conclusion := .potentialResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateRegulatorSetup, premises := [.potentialResult],
      conclusion := .regulatorSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyRegulatorCalculation, premises := [],
      conclusion := .regulatorCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .retainRegulatorFormula,
      premises := [.regulatorSetup, .regulatorCalculation],
      conclusion := .regulatorFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveRegulatorResult,
      premises := [.regulatorSetup, .regulatorCalculation, .regulatorFormula],
      conclusion := .regulatorResult, inference := .logicalComposition,
      justification := .controlledApproximation },

    { id := .stateIterationSetup,
      premises := [.potentialResult, .regulatorResult],
      conclusion := .iterationSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyIterationCalculation, premises := [],
      conclusion := .iterationCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .retainLippmannSchwingerFormula,
      premises := [.iterationSetup, .iterationCalculation],
      conclusion := .lippmannSchwingerFormula,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .deriveDynamicsResult,
      premises := [.iterationSetup, .iterationCalculation,
        .lippmannSchwingerFormula],
      conclusion := .dynamicsResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateCalibrationSetup, premises := [.dynamicsResult],
      conclusion := .calibrationSetup, inference := .introduce,
      justification := .paperDerivation },
    { id := .supplyFitCalculation, premises := [],
      conclusion := .fitCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveContactsFixed,
      premises := [.calibrationSetup, .fitCalculation],
      conclusion := .contactsFixed, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveFitAgreement,
      premises := [.calibrationSetup, .fitCalculation],
      conclusion := .fitAgreement, inference := .evidentialSupport,
      justification := .paperDerivation },
    { id := .deriveCalibrationResult,
      premises := [.calibrationSetup, .fitCalculation, .contactsFixed,
        .fitAgreement],
      conclusion := .calibrationResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .statePredictionSetup,
      premises := [.dynamicsResult, .calibrationResult],
      conclusion := .predictionSetup, inference := .introduce,
      justification := .paperDerivation },
    { id := .retainTargetExcluded, premises := [],
      conclusion := .targetExcluded, inference := .introduce,
      justification := .paperDerivation },
    { id := .retainTargetParameterFree, premises := [],
      conclusion := .targetParameterFree, inference := .introduce,
      justification := .paperDerivation },
    { id := .supplyPredictionCalculation,
      premises := [],
      conclusion := .predictionCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveTargetAgreement,
      premises := [.predictionSetup, .targetExcluded, .targetParameterFree,
        .predictionCalculation],
      conclusion := .targetAgreement, inference := .evidentialSupport,
      justification := .paperDerivation },
    { id := .derivePredictionResult,
      premises := [.predictionSetup, .targetExcluded, .targetParameterFree,
        .predictionCalculation, .targetAgreement],
      conclusion := .predictionResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyDeuteronCalculation,
      premises := [],
      conclusion := .deuteronCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .retainBindingNotFitted,
      premises := [.dynamicsResult, .calibrationResult, .deuteronCalculation],
      conclusion := .bindingNotFitted, inference := .introduce,
      justification := .paperDerivation },
    { id := .retainDStateNotObservable,
      premises := [.dynamicsResult, .calibrationResult, .deuteronCalculation],
      conclusion := .dStateNotObservable, inference := .introduce,
      justification := .interpretiveInference },
    { id := .retainSpuriousOutside,
      premises := [.dynamicsResult, .calibrationResult, .deuteronCalculation],
      conclusion := .spuriousOutside, inference := .introduce,
      justification := .interpretiveInference },
    { id := .deriveDeuteronResult,
      premises := [.dynamicsResult, .calibrationResult, .deuteronCalculation,
        .bindingNotFitted, .dStateNotObservable, .spuriousOutside],
      conclusion := .deuteronResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateSelectedNnloPotential, premises := [],
      conclusion := .selectedNnloPotential, inference := .introduce,
      justification := .importedResult },
    { id := .supplyDeltaCalculation,
      premises := [],
      conclusion := .deltaCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .retainDeltaIncomplete,
      premises := [.dynamicsResult, .selectedNnloPotential,
        .deltaCalculation],
      conclusion := .deltaIncomplete, inference := .introduce,
      justification := .openObligation },
    { id := .retainDeltaOpen,
      premises := [.dynamicsResult, .selectedNnloPotential,
        .deltaCalculation],
      conclusion := .deltaOpen, inference := .introduce,
      justification := .openObligation },
    { id := .deriveDeltaResult,
      premises := [.dynamicsResult, .selectedNnloPotential,
        .deltaCalculation, .deltaIncomplete, .deltaOpen],
      conclusion := .deltaResult, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .retainHigherOrderExpectation, premises := [],
      conclusion := .higherOrderExpectation, inference := .introduce,
      justification := .authorExpectation },
    { id := .assembleCompleteResult,
      premises := [.potentialResult, .regulatorResult, .dynamicsResult,
        .calibrationResult, .predictionResult, .deuteronResult,
        .deltaResult, .higherOrderExpectation],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .paperDerivation }
  ]

def stepSources : StepId → List SourceRef
  | .statePotentialSetup => [page 2 "import and select the Part-I potential"]
  | .supplyPotentialCalculation =>
      [sectionRef "2 and appendix A" "perform finite-order renormalization"
        .reconstructedStep]
  | .derivePotentialResult =>
      [sectionRef "6, preprint pp. 18-19" "summarize the NNLO interaction"]
  | .stateRegulatorSetup => [page 7 "identify invalid high-momentum behavior"]
  | .supplyRegulatorCalculation =>
      [page 7 "apply sharp and exponential regulator functions"
        .reconstructedStep]
  | .retainRegulatorFormula =>
      [sectionRef "2, equations (2.17)-(2.19)"
        "retain the selected regularized-potential and regulator formula package"]
  | .deriveRegulatorResult => [page 10 "retain finite cutoff windows"]
  | .stateIterationSetup => [page 3 "require nonperturbative pion treatment"]
  | .supplyIterationCalculation =>
      [sectionRef "3" "solve the scattering and bound-state equations"
        .reconstructedStep]
  | .retainLippmannSchwingerFormula =>
      [sectionRef "3, equations (3.1) and (3.9)"
        "retain the selected scattering and bound-state LS formula package"]
  | .deriveDynamicsResult =>
      [sectionRef "3, preprint pp. 7-9" "obtain iterated full dynamics"]
  | .stateCalibrationSetup => [page 9 "select the calibration channels"]
  | .supplyFitCalculation =>
      [sectionRef "4" "perform the contact fits" .reconstructedStep]
  | .deriveContactsFixed => [page 10 "fix the nine table-1 contact combinations"]
  | .deriveFitAgreement => [page 10 "compare fit residuals by order"]
  | .deriveCalibrationResult =>
      [sectionRef "4, preprint pp. 9-10" "summarize calibration"]
  | .statePredictionSetup => [page 12 "separate fit and prediction regions"]
  | .retainTargetExcluded => [page 15 "identify three-D-one as unfitted"]
  | .retainTargetParameterFree => [page 15 "locate its contact at N-cubed-LO"]
  | .supplyPredictionCalculation =>
      [sectionRef "5.1" "calculate the post-fit partial waves"
        .reconstructedStep]
  | .deriveTargetAgreement => [page 15 "compare the target with analyses"]
  | .derivePredictionResult =>
      [sectionRef "6, preprint p. 19" "retain parameter-free predictions"]
  | .supplyDeuteronCalculation =>
      [sectionRef "5.2 and appendix C" "calculate deuteron properties"
        .reconstructedStep]
  | .retainBindingNotFitted => [page 15 "state the footnote-15 binding-energy exclusion"]
  | .retainDStateNotObservable => [page 16 "state the observability caveat"]
  | .retainSpuriousOutside => [page 17 "classify the 47.1/2.5 GeV states by EFT regime"]
  | .deriveDeuteronResult => [page 16 "assemble the table-6 bound-state assessment"]
  | .stateSelectedNnloPotential =>
      [page 17 "select the ordinary NNLO comparison potential"]
  | .supplyDeltaCalculation =>
      [sectionRef "5.3 and appendix B" "calculate the Delta variant"
        .reconstructedStep]
  | .retainDeltaIncomplete => [page 17 "state omitted operators"]
  | .retainDeltaOpen => [page 18 "defer a systematic quantitative study"]
  | .deriveDeltaResult => [page 18 "retain only a qualified comparison"]
  | .retainHigherOrderExpectation =>
      [page 15 "expect next-order contacts to repair selected waves"]
  | .assembleCompleteResult =>
      [sectionRef "6" "combine the seven scoped conclusions"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def finitePotentialRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .finitePotential, kind := .importedPotentialAndRenormalization,
    dependsOn := [],
    steps := [.statePotentialSetup, .supplyPotentialCalculation,
      .derivePotentialResult],
    outputs := [.potentialResult] }

def regulatedPotentialRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .regulatedPotential, kind := .cutoffRegularization,
    dependsOn := [.finitePotential],
    steps := [.stateRegulatorSetup, .supplyRegulatorCalculation,
      .retainRegulatorFormula, .deriveRegulatorResult],
    outputs := [.regulatorFormula, .regulatorResult] }

def iteratedDynamicsRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .iteratedDynamics, kind := .nonperturbativeLippmannSchwinger,
    dependsOn := [.finitePotential, .regulatedPotential],
    steps := [.stateIterationSetup, .supplyIterationCalculation,
      .retainLippmannSchwingerFormula, .deriveDynamicsResult],
    outputs := [.lippmannSchwingerFormula, .dynamicsResult] }

def calibrationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .lowWaveCalibration, kind := .selectedPartialWaveCalibration,
    dependsOn := [.iteratedDynamics],
    steps := [.stateCalibrationSetup, .supplyFitCalculation,
      .deriveContactsFixed, .deriveFitAgreement, .deriveCalibrationResult],
    outputs := [.calibrationResult] }

def predictionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .uncalibratedPrediction,
    kind := .postCalibrationPartialWavePrediction,
    dependsOn := [.iteratedDynamics, .lowWaveCalibration],
    steps := [.statePredictionSetup, .retainTargetExcluded,
      .retainTargetParameterFree, .supplyPredictionCalculation,
      .deriveTargetAgreement, .derivePredictionResult],
    outputs := [.predictionResult] }

def deuteronRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .deuteronAssessment, kind := .scopedBoundStateCalculation,
    dependsOn := [.iteratedDynamics, .lowWaveCalibration],
    steps := [.supplyDeuteronCalculation, .retainBindingNotFitted,
      .retainDStateNotObservable, .retainSpuriousOutside,
      .deriveDeuteronResult],
    outputs := [.deuteronResult] }

def deltaRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .deltaAssessment, kind := .incompleteExplicitDeltaExtension,
    dependsOn := [.iteratedDynamics],
    steps := [.stateSelectedNnloPotential, .supplyDeltaCalculation,
      .retainDeltaIncomplete,
      .retainDeltaOpen, .deriveDeltaResult],
    outputs := [.deltaResult] }

def completeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeScopedResult, kind := .completePaperAssessment,
    dependsOn := [.finitePotential, .regulatedPotential, .iteratedDynamics,
      .lowWaveCalibration, .uncalibratedPrediction, .deuteronAssessment,
      .deltaAssessment],
    steps := [.retainHigherOrderExpectation, .assembleCompleteResult],
    outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [finitePotentialRoute, regulatedPotentialRoute, iteratedDynamicsRoute,
    calibrationRoute, predictionRoute, deuteronRoute, deltaRoute,
    completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title :=
      "Epelbaum-Gloeckle-Meissner chiral two-nucleon calculation"
    sources :=
      [originalPaper "complete arXiv v1 preprint"
        "original 41-page paper and author TeX"]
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
    finitePotentialRoute.dependsOn = [] ∧
      regulatedPotentialRoute.dependsOn = [.finitePotential] ∧
      iteratedDynamicsRoute.dependsOn =
        [.finitePotential, .regulatedPotential] ∧
      calibrationRoute.dependsOn = [.iteratedDynamics] ∧
      predictionRoute.dependsOn =
        [.iteratedDynamics, .lowWaveCalibration] ∧
      deuteronRoute.dependsOn =
        [.iteratedDynamics, .lowWaveCalibration] ∧
      deltaRoute.dependsOn = [.iteratedDynamics] ∧
      completeRoute.dependsOn =
        [.finitePotential, .regulatedPotential, .iteratedDynamics,
          .lowWaveCalibration, .uncalibratedPrediction,
          .deuteronAssessment, .deltaAssessment] := by
  native_decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds finitePotentialRoute = [] ∧
      routedArgument.routeDependencyIds regulatedPotentialRoute =
        [.finitePotential] ∧
      routedArgument.routeDependencyIds iteratedDynamicsRoute =
        [.finitePotential, .regulatedPotential] ∧
      routedArgument.routeDependencyIds calibrationRoute =
        [.iteratedDynamics, .finitePotential, .regulatedPotential] ∧
      routedArgument.routeDependencyIds predictionRoute =
        [.iteratedDynamics, .lowWaveCalibration, .finitePotential,
          .regulatedPotential] ∧
      routedArgument.routeDependencyIds deuteronRoute =
        [.iteratedDynamics, .lowWaveCalibration, .finitePotential,
          .regulatedPotential] ∧
      routedArgument.routeDependencyIds deltaRoute =
        [.iteratedDynamics, .finitePotential, .regulatedPotential] ∧
      routedArgument.routeDependencyIds completeRoute =
        [.finitePotential, .regulatedPotential, .iteratedDynamics,
          .lowWaveCalibration, .uncalibratedPrediction,
          .deuteronAssessment, .deltaAssessment] := by
  native_decide

-- Each calculation is an implication-valued source contract. The application
-- steps below supply its selected setup and any local classifications.
theorem calculation_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyPotentialCalculation =
        some ([], .potentialCalculation) ∧
      argument.stepRule? .supplyRegulatorCalculation =
        some ([], .regulatorCalculation) ∧
      argument.stepRule? .supplyIterationCalculation =
        some ([], .iterationCalculation) ∧
      argument.stepRule? .supplyFitCalculation =
        some ([], .fitCalculation) ∧
      argument.stepRule? .supplyPredictionCalculation =
        some ([], .predictionCalculation) ∧
      argument.stepRule? .supplyDeuteronCalculation =
        some ([], .deuteronCalculation) ∧
      argument.stepRule? .supplyDeltaCalculation =
        some ([], .deltaCalculation) := by
  native_decide

theorem finite_potential_retains_imported_part_i_status :
    argument.ClaimReliesOnJustification
      .potentialResult .importedResult := by
  native_decide

theorem regulated_result_retains_controlled_approximation_status :
    argument.ClaimReliesOnJustification
      .regulatorResult .controlledApproximation := by
  native_decide

theorem deuteron_result_retains_deferred_calculation_and_interpretation :
    argument.ClaimReliesOnJustification
        .deuteronResult .deferredCalculation ∧
      argument.ClaimReliesOnJustification
        .deuteronResult .interpretiveInference := by
  native_decide

theorem delta_result_retains_open_obligation :
    argument.ClaimReliesOnJustification
      .deltaResult .openObligation := by
  native_decide

theorem complete_result_retains_higher_order_expectation :
    argument.ClaimReliesOnJustification
      .completeResult .authorExpectation := by
  native_decide

theorem dependent_routes_have_exact_predecessor_graph :
    regulatedPotentialRoute.dependsOn = [.finitePotential] ∧
      iteratedDynamicsRoute.dependsOn =
        [.finitePotential, .regulatedPotential] ∧
      calibrationRoute.dependsOn = [.iteratedDynamics] ∧
      predictionRoute.dependsOn =
        [.iteratedDynamics, .lowWaveCalibration] ∧
      deuteronRoute.dependsOn =
        [.iteratedDynamics, .lowWaveCalibration] ∧
      deltaRoute.dependsOn = [.iteratedDynamics] ∧
      completeRoute.dependsOn =
        [.finitePotential, .regulatedPotential, .iteratedDynamics,
          .lowWaveCalibration, .uncalibratedPrediction,
          .deuteronAssessment, .deltaAssessment] := by
  native_decide

theorem dependent_setup_steps_name_inherited_outputs :
    argument.stepRule? .stateRegulatorSetup =
        some ([.potentialResult], .regulatorSetup) ∧
      argument.stepRule? .stateIterationSetup =
        some ([.potentialResult, .regulatorResult], .iterationSetup) ∧
      argument.stepRule? .stateCalibrationSetup =
        some ([.dynamicsResult], .calibrationSetup) ∧
      argument.stepRule? .statePredictionSetup =
        some ([.dynamicsResult, .calibrationResult],
          .predictionSetup) := by
  native_decide

theorem formula_packages_are_retained_from_exact_stage_inputs :
    argument.stepRule? .retainRegulatorFormula =
        some ([.regulatorSetup, .regulatorCalculation],
          .regulatorFormula) ∧
      argument.stepRule? .retainLippmannSchwingerFormula =
        some ([.iterationSetup, .iterationCalculation],
          .lippmannSchwingerFormula) := by
  native_decide

theorem result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .derivePotentialResult =
        some ([.potentialSetup, .potentialCalculation],
          .potentialResult) ∧
      argument.stepRule? .deriveRegulatorResult =
        some ([.regulatorSetup, .regulatorCalculation, .regulatorFormula],
          .regulatorResult) ∧
      argument.stepRule? .deriveDynamicsResult =
        some ([.iterationSetup, .iterationCalculation,
          .lippmannSchwingerFormula],
          .dynamicsResult) ∧
      argument.stepRule? .deriveContactsFixed =
        some ([.calibrationSetup, .fitCalculation],
          .contactsFixed) ∧
      argument.stepRule? .deriveFitAgreement =
        some ([.calibrationSetup, .fitCalculation],
          .fitAgreement) ∧
      argument.stepRule? .deriveCalibrationResult =
        some ([.calibrationSetup, .fitCalculation, .contactsFixed,
          .fitAgreement], .calibrationResult) ∧
      argument.stepRule? .deriveTargetAgreement =
        some ([.predictionSetup, .targetExcluded, .targetParameterFree,
          .predictionCalculation], .targetAgreement) ∧
      argument.stepRule? .derivePredictionResult =
        some ([.predictionSetup, .targetExcluded, .targetParameterFree,
          .predictionCalculation, .targetAgreement],
          .predictionResult) ∧
      argument.stepRule? .retainBindingNotFitted =
        some ([.dynamicsResult, .calibrationResult,
          .deuteronCalculation], .bindingNotFitted) ∧
      argument.stepRule? .retainDStateNotObservable =
        some ([.dynamicsResult, .calibrationResult,
          .deuteronCalculation], .dStateNotObservable) ∧
      argument.stepRule? .retainSpuriousOutside =
        some ([.dynamicsResult, .calibrationResult,
          .deuteronCalculation], .spuriousOutside) ∧
      argument.stepRule? .deriveDeuteronResult =
        some ([.dynamicsResult, .calibrationResult, .deuteronCalculation,
          .bindingNotFitted, .dStateNotObservable, .spuriousOutside],
          .deuteronResult) ∧
      argument.stepRule? .retainDeltaIncomplete =
        some ([.dynamicsResult, .selectedNnloPotential,
          .deltaCalculation], .deltaIncomplete) ∧
      argument.stepRule? .retainDeltaOpen =
        some ([.dynamicsResult, .selectedNnloPotential,
          .deltaCalculation], .deltaOpen) ∧
      argument.stepRule? .deriveDeltaResult =
        some ([.dynamicsResult, .selectedNnloPotential,
          .deltaCalculation, .deltaIncomplete, .deltaOpen],
          .deltaResult) ∧
      argument.stepRule? .assembleCompleteResult =
        some ([.potentialResult, .regulatorResult, .dynamicsResult,
          .calibrationResult, .predictionResult, .deuteronResult,
          .deltaResult, .higherOrderExpectation],
          .completeResult) := by
  repeat' constructor

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.stepRule? .stateRegulatorSetup =
        some ([.potentialResult], .regulatorSetup) ∧
      argument.stepRule? .stateIterationSetup =
        some ([.potentialResult, .regulatorResult], .iterationSetup) ∧
      argument.stepRule? .stateCalibrationSetup =
        some ([.dynamicsResult], .calibrationSetup) ∧
      argument.stepRule? .statePredictionSetup =
        some ([.dynamicsResult, .calibrationResult],
          .predictionSetup) ∧
      argument.stepRule? .retainBindingNotFitted =
        some ([.dynamicsResult, .calibrationResult,
          .deuteronCalculation], .bindingNotFitted) ∧
      argument.stepRule? .retainDeltaIncomplete =
        some ([.dynamicsResult, .selectedNnloPotential,
          .deltaCalculation], .deltaIncomplete) ∧
      argument.stepRule? .assembleCompleteResult =
        some ([.potentialResult, .regulatorResult, .dynamicsResult,
          .calibrationResult, .predictionResult, .deuteronResult,
          .deltaResult, .higherOrderExpectation],
          .completeResult) := by
  native_decide

theorem paper_local_classifications_do_not_claim_unearned_predecessors :
    argument.stepRule? .retainTargetExcluded =
        some ([], .targetExcluded) ∧
      argument.stepRule? .retainTargetParameterFree =
        some ([], .targetParameterFree) ∧
      argument.stepRule? .stateSelectedNnloPotential =
        some ([], .selectedNnloPotential) ∧
      argument.stepRule? .retainHigherOrderExpectation =
        some ([], .higherOrderExpectation) := by
  native_decide

end PhysicsLogic.Papers.EpelbaumGloeckleMeissner1999
