import PhysicsLogic.Logic.Route

/-!
# Choptuik 1993 Source Map

Auxiliary provenance and route order for the paper-local semantic
formalization. Numerical evidence, conjecture, and interpretation remain
distinct justification classes.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Choptuik1993

open PhysicsLogic.Logic

inductive Atom where
  | thresholdSetup
  | thresholdOutcomeCalculation
  | massScalingCalculation
  | massScalingConjectureAssessment
  | massScalingConjectureStatus
  | vanishingMassBridge
  | qualifiedCriticalScaling
  | massScalingFormulaPackage
  | echoingEvidenceSetup
  | echoingEvidenceCalculation
  | qualifiedEchoingEvidence
  | universalityEvidenceSetup
  | universalityEvidenceCalculation
  | qualifiedUniversalityEvidence
  | infinitesimalOnsetBridge
  | infinitesimalOnsetInterpretation
  | completePaperConclusions
deriving DecidableEq, Repr

inductive ClaimId where
  | thresholdSetup
  | outcomeCalculation
  | massCalculation
  | massAssessment
  | massConjectureStatus
  | limitBridge
  | criticalScaling
  | massFormula
  | echoSetup
  | echoCalculation
  | echoEvidence
  | universalitySetup
  | universalityCalculation
  | universalityEvidence
  | onsetBridge
  | onsetInterpretation
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateThresholdSetup
  | calculateThresholdOutcomes
  | fitBlackHoleMassScaling
  | stateMassScalingConjectureAssessment
  | retainMassScalingConjectureStatus
  | stateVanishingMassBridge
  | inferCriticalScaling
  | retainMassScalingFormulaPackage
  | stateEchoingSetup
  | compareRescaledProfiles
  | inferQualifiedEchoingEvidence
  | stateUniversalitySetup
  | compareFamilies
  | inferQualifiedUniversalityEvidence
  | stateOnsetBridge
  | interpretInfinitesimalOnset
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | thresholdScaling
  | echoingEvidence
  | universalityEvidence
  | infinitesimalOnset
  | completeAssessment
deriving DecidableEq, Repr

inductive RouteKind where
  | numericalThresholdAndMassFit
  | discreteEchoProfileComparison
  | crossFamilyComparison
  | thresholdLimitInterpretation
  | completePaperAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "M. W. Choptuik, Universality and Scaling in Gravitational Collapse of a Massless Scalar Field, Physical Review Letters 70, 9-12 (1993)"
    locator := locator ++ ": " ++ description
    relation := relation }

def journalPage
    (page description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper ("journal page " ++ page) description relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .thresholdSetup .thresholdSetup .setupPremise
      [journalPage "9-10"
        "select spherical collapse of a massless scalar field, a one-parameter initial-data family, scale-free field equations, subcritical and supercritical evolutions, adaptive refinement, and a numerically located threshold"],
    paperClaim .outcomeCalculation .thresholdOutcomeCalculation .intermediate
      [journalPage "9-10"
        "numerically evolve data on both sides of the threshold and obtain dispersal below it and black-hole formation above it"
        .reconstructedStep],
    paperClaim .massCalculation .massScalingCalculation .intermediate
      [journalPage "10-11, equation (12), Table II and Fig. 4"
        "preserve the printed p. 10 relation M_BH = 2 r_BH as a separately recorded erroneous value, distinguish it from the preceding apparent-horizon criterion 2 M_BH = r_BH at positive radius, use only the physically normalized mass M_BH = r_BH / 2 in the supercritical fit c_f |p - p*|^gamma with an explicit approximate-fit tolerance, and keep the Table II fitted range 0.366-0.380 while leaving an exact exponent value unestablished; a zero residual for one selected family does not establish the mass law for every family"
        .reconstructedStep],
    paperClaim .massAssessment .massScalingConjectureAssessment
      .setupPremise
      [journalPage "9, abstract; 11, Table II and Fig. 4"
        "retain the authors' bridge from the numerical fit to supported-but-not-proved conjectural status"
        .reconstructedStep],
    paperClaim .massConjectureStatus .massScalingConjectureStatus .evidence
      [journalPage "9, abstract; 11, Table II and Fig. 4"
        "retain the black-hole mass power law as a conjecture supported by numerical fits rather than a mathematically established law"
        .reconstructedStep],
    paperClaim .limitBridge .vanishingMassBridge .intermediate
      [journalPage "10-11, equation (12), Table II"
        "supply a reconstructed sufficient continuum extrapolation: one common positive-gap neighborhood, one finite relative-error factor for the same family coefficient and exponent, and a separate near-threshold family of physical black-hole evolutions with matching masses and horizons; neither quantified input nor the exact physical threshold is certified by the finite least-squares samples"
        .reconstructedStep],
    paperClaim .criticalScaling .qualifiedCriticalScaling .evidence
      [journalPage "10-11"
        "derive the actual one-sided mass limit and arbitrarily small positive black holes in the selected family from explicit continuum control and physical realization, while retaining the finite formula package and supported-but-not-proved mass-law status; no theorem of the Einstein-scalar equations or all-family genericity is claimed"
        .reconstructedStep],
    paperClaim .massFormula .massScalingFormulaPackage .intermediate
      [journalPage "10-11, equation (12), Table II and Fig. 4"
        "retain the physical apparent-horizon mass M_BH = r_BH / 2, classify the distinct printed value 2 r_BH as a source discrepancy, and preserve the tolerance-bounded equation-(12) and Table-II exponent-range formula package"],

    paperClaim .echoSetup .echoingEvidenceSetup .setupPremise
      [journalPage "10-11, Figs. 1 and 3"
        "select profiles from separated near-critical scales for rescaled comparison"],
    paperClaim .echoCalculation .echoingEvidenceCalculation .intermediate
      [journalPage "10-11, Fig. 3"
        "compare selected rescaled profiles, estimate the approximately 3.44 logarithmic echoing period, and retain that agreement at one scale does not establish exact echoing at every scale"
        .reconstructedStep],
    paperClaim .echoEvidence .qualifiedEchoingEvidence .evidence
      [journalPage "11"
        "state discrete self-similarity as a conjecture supported by numerical profile agreement, not as a mathematical result"],

    paperClaim .universalitySetup .universalityEvidenceSetup .setupPremise
      [journalPage "11"
        "compare critical profiles and fitted exponents across distinct one-parameter initial-data families"],
    paperClaim .universalityCalculation .universalityEvidenceCalculation
      .intermediate
      [journalPage "11"
        "numerically compare family-dependent profiles and scaling exponents; a fitted exponent for one initial-data family does not establish agreement for another family or all families"
        .reconstructedStep],
    paperClaim .universalityEvidence .qualifiedUniversalityEvidence .evidence
      [journalPage "11-12"
        "present universality as a conjecture supported by the cross-family comparisons rather than as a proved theorem"],

    paperClaim .onsetBridge .infinitesimalOnsetBridge .intermediate
      [journalPage "11"
        "retain the author's joint use of mass scaling (12) and echoing (11) to strongly suggest generic infinitesimal onset; a conditional selected-family mass limit alone supplies neither this interpretation nor a naked-singularity visibility witness"
        .reconstructedStep],
    paperClaim .onsetInterpretation .infinitesimalOnsetInterpretation
      .mainConclusion
      [journalPage "11-12"
        "combine the qualified mass-scaling result with separately supported echoing to interpret onset as infinitesimal rather than finite mass, without proving genericity or inferring a visible naked singularity"
        .reconstructedStep],
    paperClaim .completeResult .completePaperConclusions .mainConclusion
      [originalPaper "complete article"
        "assemble the threshold, mass-scaling, echoing, universality, and onset routes with their stated epistemic qualifications"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateThresholdSetup, premises := [],
      conclusion := .thresholdSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .calculateThresholdOutcomes, premises := [],
      conclusion := .outcomeCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .fitBlackHoleMassScaling, premises := [],
      conclusion := .massCalculation, inference := .approximation,
      justification := .controlledApproximation },
    { id := .stateMassScalingConjectureAssessment, premises := [],
      conclusion := .massAssessment, inference := .introduce,
      justification := .conjecture },
    { id := .retainMassScalingConjectureStatus,
      premises := [.thresholdSetup, .massCalculation, .massAssessment],
      conclusion := .massConjectureStatus, inference := .evidentialSupport,
      justification := .conjecture },
    { id := .stateVanishingMassBridge, premises := [],
      conclusion := .limitBridge, inference := .introduce,
      justification := .conjecture },
    { id := .inferCriticalScaling,
      premises := [.thresholdSetup, .outcomeCalculation, .massCalculation,
        .massConjectureStatus, .limitBridge],
      conclusion := .criticalScaling, inference := .evidentialSupport,
      justification := .conjecture },
    { id := .retainMassScalingFormulaPackage,
      premises := [.thresholdSetup, .massCalculation],
      conclusion := .massFormula, inference := .logicalComposition,
      justification := .controlledApproximation },

    { id := .stateEchoingSetup, premises := [], conclusion := .echoSetup,
      inference := .introduce, justification := .definition },
    { id := .compareRescaledProfiles, premises := [],
      conclusion := .echoCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .inferQualifiedEchoingEvidence,
      premises := [.echoSetup, .echoCalculation],
      conclusion := .echoEvidence, inference := .evidentialSupport,
      justification := .conjecture },

    { id := .stateUniversalitySetup, premises := [],
      conclusion := .universalitySetup, inference := .introduce,
      justification := .definition },
    { id := .compareFamilies, premises := [],
      conclusion := .universalityCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .inferQualifiedUniversalityEvidence,
      premises := [.universalitySetup, .universalityCalculation],
      conclusion := .universalityEvidence, inference := .evidentialSupport,
      justification := .conjecture },

    { id := .stateOnsetBridge, premises := [],
      conclusion := .onsetBridge, inference := .introduce,
      justification := .interpretiveInference },
    { id := .interpretInfinitesimalOnset,
      premises := [.criticalScaling, .echoEvidence, .onsetBridge],
      conclusion := .onsetInterpretation, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .assembleCompleteResult,
      premises := [.criticalScaling, .thresholdSetup, .massCalculation,
        .echoEvidence, .universalitySetup, .universalityEvidence,
        .onsetInterpretation],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .logicalRule }
  ]

def stepSources : StepId -> List SourceRef
  | .stateThresholdSetup =>
      [journalPage "9-10" "state the scale-free spherical scalar-collapse setup and numerical threshold search"]
  | .calculateThresholdOutcomes =>
      [journalPage "9-10" "calculate dispersal and black-hole outcomes on opposite sides of the threshold"]
  | .fitBlackHoleMassScaling =>
      [journalPage "10-11, equation (12), Table II and Fig. 4"
        "retain the printed M_BH = 2 r_BH separately from the apparent-horizon criterion 2 M_BH = r_BH, classify the distinct printed value as a source discrepancy, and fit the physically normalized near-threshold black-hole mass to c_f |p - p*|^gamma with Table II range 0.366-0.380"]
  | .stateMassScalingConjectureAssessment =>
      [journalPage "9, abstract; 11"
        "supply the supported-but-not-proved conjectural-status bridge"]
  | .retainMassScalingConjectureStatus =>
      [journalPage "9, abstract; 11"
        "retain the fitted mass law as supported conjecture rather than proof"
        .reconstructedStep]
  | .stateVanishingMassBridge =>
      [journalPage "10-11, equation (12) and Table II"
        "state the sufficient common relative-error control and physical-family continuation as conjectural extrapolation inputs, not a supplied zero-mass limit or a consequence of finite fits"
        .reconstructedStep]
  | .inferCriticalScaling =>
      [journalPage "10-11"
        "form the qualified critical-scaling conclusion from the numerical results and retained conjectural status"
        .reconstructedStep]
  | .retainMassScalingFormulaPackage =>
      [journalPage "10-11, equation (12), Table II and Fig. 4"
        "retain the selected numerical formula package directly from the threshold setup and mass calculation, independently of continuum extrapolation or onset interpretation"
        .reconstructedStep]
  | .stateEchoingSetup =>
      [journalPage "10-11" "select separated profiles and scales for comparison"]
  | .compareRescaledProfiles =>
      [journalPage "10-11, Fig. 3" "compare rescaled profiles and estimate the echoing period"]
  | .inferQualifiedEchoingEvidence =>
      [journalPage "11" "retain echoing as a numerically supported conjecture"]
  | .stateUniversalitySetup =>
      [journalPage "11" "select independent initial-data families for comparison"]
  | .compareFamilies =>
      [journalPage "11" "compare critical profiles and mass exponents across families"]
  | .inferQualifiedUniversalityEvidence =>
      [journalPage "11-12" "retain universality as a numerically supported conjecture"]
  | .stateOnsetBridge =>
      [journalPage "11, paragraph following equation (12)"
        "state the joint mass-scaling and echoing interpretation bridge"
        .reconstructedStep]
  | .interpretInfinitesimalOnset =>
      [journalPage "11, paragraph following equation (12)"
        "retain both equation (12) mass scaling and equation (11) echoing as predecessors of the qualified infinitesimal-onset interpretation"
        .reconstructedStep]
  | .assembleCompleteResult =>
      [originalPaper "complete article" "assemble the independent qualified routes"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def thresholdRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .thresholdScaling, kind := .numericalThresholdAndMassFit,
    dependsOn := [],
    steps := [.stateThresholdSetup, .calculateThresholdOutcomes,
      .fitBlackHoleMassScaling, .stateMassScalingConjectureAssessment,
      .retainMassScalingConjectureStatus,
      .stateVanishingMassBridge, .inferCriticalScaling,
      .retainMassScalingFormulaPackage],
    outputs := [.thresholdSetup, .outcomeCalculation, .massCalculation,
      .massConjectureStatus, .limitBridge, .massFormula, .criticalScaling] }

def echoRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .echoingEvidence, kind := .discreteEchoProfileComparison,
    dependsOn := [],
    steps := [.stateEchoingSetup, .compareRescaledProfiles,
      .inferQualifiedEchoingEvidence],
    outputs := [.echoSetup, .echoCalculation, .echoEvidence] }

def universalityRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .universalityEvidence, kind := .crossFamilyComparison,
    dependsOn := [],
    steps := [.stateUniversalitySetup, .compareFamilies,
      .inferQualifiedUniversalityEvidence],
    outputs := [.universalitySetup, .universalityCalculation,
      .universalityEvidence] }

def onsetRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .infinitesimalOnset, kind := .thresholdLimitInterpretation,
    dependsOn := [.thresholdScaling, .echoingEvidence],
    steps := [.stateOnsetBridge, .interpretInfinitesimalOnset],
    outputs := [.onsetBridge, .onsetInterpretation] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeAssessment, kind := .completePaperAssessment,
    dependsOn := [.thresholdScaling, .echoingEvidence,
      .universalityEvidence, .infinitesimalOnset],
    steps := [.assembleCompleteResult], outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [thresholdRoute, echoRoute, universalityRoute, onsetRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Choptuik critical scalar collapse (1993)"
    sources := [originalPaper "complete original article" "original Physical Review Letters article"]
    claims := claims
    steps := steps
    mainConclusion := .completeResult }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by decide

theorem argument_auditable : argument.auditable = true := by decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by decide

theorem mass_scaling_route_exposes_equation_twelve_formula_package :
    thresholdRoute.steps =
        [.stateThresholdSetup, .calculateThresholdOutcomes,
          .fitBlackHoleMassScaling, .stateMassScalingConjectureAssessment,
          .retainMassScalingConjectureStatus,
          .stateVanishingMassBridge, .inferCriticalScaling,
          .retainMassScalingFormulaPackage] /\
      thresholdRoute.outputs =
        [.thresholdSetup, .outcomeCalculation, .massCalculation,
          .massConjectureStatus, .limitBridge, .massFormula,
          .criticalScaling] /\
      argument.stepRule? .retainMassScalingFormulaPackage =
        some ([.thresholdSetup, .massCalculation], .massFormula) /\
      argument.ClaimReliesOnStep
        .massFormula .fitBlackHoleMassScaling /\
      ¬argument.ClaimReliesOnStep .massFormula .stateVanishingMassBridge := by
  native_decide

theorem routes_have_exact_predecessor_graph :
    thresholdRoute.dependsOn = [] /\
      echoRoute.dependsOn = [] /\
      universalityRoute.dependsOn = [] /\
      onsetRoute.dependsOn = [.thresholdScaling, .echoingEvidence] /\
      completeRoute.dependsOn =
        [.thresholdScaling, .echoingEvidence, .universalityEvidence,
          .infinitesimalOnset] := by
  decide

theorem calculation_assessment_and_bridge_contracts_are_independent_hypotheses :
    argument.stepRule? .calculateThresholdOutcomes =
        some ([], .outcomeCalculation) /\
      argument.stepRule? .fitBlackHoleMassScaling =
        some ([], .massCalculation) /\
      argument.stepRule? .stateMassScalingConjectureAssessment =
        some ([], .massAssessment) /\
      argument.stepRule? .stateVanishingMassBridge =
        some ([], .limitBridge) /\
      argument.stepRule? .compareRescaledProfiles =
        some ([], .echoCalculation) /\
      argument.stepRule? .compareFamilies =
        some ([], .universalityCalculation) /\
      argument.stepRule? .stateOnsetBridge =
        some ([], .onsetBridge) := by
  native_decide

theorem result_steps_apply_exact_numerical_and_interpretive_inputs :
    argument.stepRule? .retainMassScalingConjectureStatus =
        some ([.thresholdSetup, .massCalculation, .massAssessment],
          .massConjectureStatus) /\
      argument.stepRule? .inferCriticalScaling =
        some ([.thresholdSetup, .outcomeCalculation, .massCalculation,
          .massConjectureStatus, .limitBridge], .criticalScaling) /\
      argument.stepRule? .retainMassScalingFormulaPackage =
        some ([.thresholdSetup, .massCalculation], .massFormula) /\
      argument.stepRule? .inferQualifiedEchoingEvidence =
        some ([.echoSetup, .echoCalculation], .echoEvidence) /\
      argument.stepRule? .inferQualifiedUniversalityEvidence =
        some ([.universalitySetup, .universalityCalculation],
          .universalityEvidence) /\
      argument.stepRule? .interpretInfinitesimalOnset =
        some ([.criticalScaling, .echoEvidence, .onsetBridge], .onsetInterpretation) /\
      argument.stepRule? .assembleCompleteResult =
        some ([.criticalScaling, .thresholdSetup, .massCalculation,
          .echoEvidence, .universalitySetup, .universalityEvidence,
          .onsetInterpretation], .completeResult) := by
  native_decide

theorem scaling_result_retains_numerical_and_conjectural_status :
    argument.ClaimReliesOnStep
        .criticalScaling .retainMassScalingConjectureStatus /\
      argument.ClaimReliesOnJustification
          .criticalScaling .controlledApproximation /\
        argument.ClaimReliesOnJustification
          .criticalScaling .conjecture := by
  decide

theorem echo_result_retains_numerical_and_conjectural_status :
    argument.ClaimReliesOnJustification
        .echoEvidence .controlledApproximation /\
      argument.ClaimReliesOnJustification .echoEvidence .conjecture := by
  decide

theorem universality_result_retains_numerical_and_conjectural_status :
    argument.ClaimReliesOnJustification
        .universalityEvidence .controlledApproximation /\
      argument.ClaimReliesOnJustification
        .universalityEvidence .conjecture := by
  decide

theorem onset_result_retains_interpretive_status :
    argument.ClaimReliesOnJustification
      .onsetInterpretation .interpretiveInference := by
  decide

end PhysicsLogic.Papers.Choptuik1993
