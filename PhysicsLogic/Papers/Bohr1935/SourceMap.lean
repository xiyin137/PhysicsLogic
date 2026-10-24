import PhysicsLogic.Logic.Route

/-!
# Bohr 1935 Source Map

Auxiliary provenance and route order for Bohr's original reply to EPR. The
physical semantics live in `PhysicsLogic.Papers.Bohr1935`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Bohr1935

open PhysicsLogic.Logic

inductive Atom where
  | fixedDiaphragmSetup
  | fixedDiaphragmCalculation
  | fixedDiaphragmResult
  | recoilControlledSetup
  | recoilControlledCalculation
  | recoilControlledResult
  | slitComplementarityAssessment
  | slitComplementarityResult
  | eprPairSetup
  | eprArrangementCalculation
  | eprArrangementResult
  | eprCriterionAssessment
  | eprReplyResult
  | timeEnergySetup
  | timeEnergyCalculation
  | timeEnergyResult
  | classicalDescriptionSetup
  | classicalDescriptionAssessment
  | classicalDescriptionResult
  | furtherTreatmentDeferred
  | contextualRepresentationCalculation
  | contextualCompleteness
  | usesAllUnambiguousPredictions
  | completenessAssessment
  | scopedCompletenessResult
  | completePaperResult
deriving DecidableEq, Repr

inductive ClaimId where
  | fixedSetup
  | fixedCalculation
  | fixedResult
  | recoilSetup
  | recoilCalculation
  | recoilResult
  | complementarityAssessment
  | complementarityResult
  | eprSetup
  | eprCalculation
  | eprArrangementResult
  | eprAssessment
  | eprReply
  | timeSetup
  | timeCalculation
  | timeResult
  | classicalSetup
  | classicalAssessment
  | classicalResult
  | deferredTreatment
  | representationCalculation
  | contextualCompleteness
  | usesAllPredictions
  | completenessAssessment
  | scopedCompleteness
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateFixedSetup
  | supplyFixedCalculation
  | deriveFixedResult
  | stateRecoilSetup
  | supplyRecoilCalculation
  | deriveRecoilResult
  | supplyComplementarityAssessment
  | deriveComplementarity
  | stateEPRSetup
  | supplyEPRCalculation
  | deriveEPRArrangement
  | supplyEPRAssessment
  | deriveEPRReply
  | stateTimeSetup
  | supplyTimeCalculation
  | deriveTimeResult
  | stateClassicalSetup
  | supplyClassicalAssessment
  | deriveClassicalResult
  | retainDeferredTreatment
  | supplyRepresentationCalculation
  | realizeContextualCompleteness
  | stateUsesAllPredictions
  | supplyCompletenessAssessment
  | deriveScopedCompleteness
  | assembleCompletePaper
deriving DecidableEq, Repr

inductive RouteId where
  | fixedDiaphragm
  | recoilControlled
  | slitComplementarity
  | eprReply
  | timeEnergy
  | classicalDescription
  | scopedCompleteness
  | completePaper
deriving DecidableEq, Repr

inductive RouteKind where
  | positionArrangement
  | momentumArrangement
  | complementaryArrangements
  | eprCriterionReply
  | timeEnergyExtension
  | classicalApparatusInterpretation
  | contextualCompletenessDefense
  | completeArgument
deriving DecidableEq, Repr

def originalPaper
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "N. Bohr, Can Quantum-Mechanical Description of Physical Reality Be Considered Complete?, Physical Review 48 (1935) 696-702"
    locator :=
      "Physical Review p. " ++ toString page ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .fixedSetup .fixedDiaphragmSetup .setupPremise
      [originalPaper 697
        "fix the slit diaphragm and the rest of the apparatus rigidly to a support defining the spatial frame"],
    paperClaim .fixedCalculation .fixedDiaphragmCalculation .intermediate
      [originalPaper 697
        "derive position localization and interference from the slit width larger than the de Broglie wavelength, retain local particle-diaphragm momentum exchange, and keep the original printed qualitative Delta p Delta q ~ h while exchanged momentum is not separately controlled"
        .reconstructedStep],
    paperClaim .fixedResult .fixedDiaphragmResult .mainConclusion
      [originalPaper 697
        "the fixed arrangement gives an unambiguous position description, the original de Broglie/diffraction Delta p Delta q ~ h relation, and no separate momentum bookkeeping"],

    paperClaim .recoilSetup .recoilControlledSetup .setupPremise
      [originalPaper 698
        "measure diaphragm momentum before and after passage and apply momentum conservation"],
    paperClaim .recoilCalculation .recoilControlledCalculation .intermediate
      [originalPaper 698
        "derive particle momentum while losing the diaphragm position needed for the spatial account"
        .reconstructedStep],
    paperClaim .recoilResult .recoilControlledResult .mainConclusion
      [originalPaper 698
        "momentum control makes the position arrangement unavailable and wipes out interference"],

    paperClaim .complementarityAssessment .slitComplementarityAssessment
      .intermediate
      [originalPaper 699
        "distinguish mutually exclusive arrangements rather than unknown simultaneous values"],
    paperClaim .complementarityResult .slitComplementarityResult
      .mainConclusion
      [originalPaper 699
        "position and momentum concepts are unambiguous in different complementary arrangements and not jointly defined"],

    paperClaim .eprSetup .eprPairSetup .setupPremise
      [originalPaper 699
        "send two independently incident particles through distinct narrow slits, measure the shared preparation-diaphragm momentum before and after passage, fix their position difference and outgoing momentum sum, and leave the conjugate position sum and momentum difference undetermined"],
    paperClaim .eprCalculation .eprArrangementCalculation .intermediate
      [originalPaper 699
        "use mutually exclusive local procedures to infer q2 = q1 - (q1-q2) or p2 = (p1+p2) - p1 without performing a joint position-momentum measurement",
       originalPaper 700
        "analyze the different rigid-frame and conservation conditions needed by the two predictions"],
    paperClaim .eprArrangementResult .eprArrangementResult .intermediate
      [originalPaper 700
        "the position choice removes the momentum prediction basis and conversely, without direct remote interference"
        .normalizedStatement],
    paperClaim .eprAssessment .eprCriterionAssessment .intermediate
      [originalPaper 700
        "diagnose an ambiguity in the phrase without in any way disturbing a system"],
    paperClaim .eprReply .eprReplyResult .mainConclusion
      [originalPaper 700
        "deny mechanical disturbance but identify an influence on the conditions defining possible predictions, so EPR's incompleteness conclusion is not justified"],

    paperClaim .timeSetup .timeEnergySetup .setupPremise
      [originalPaper 700
        "introduce moving clock-like parts for a more accurate time description"],
    paperClaim .timeCalculation .timeEnergyCalculation .intermediate
      [originalPaper 701
        "relate time control to an uncontrollable energy exchange with the clock mechanism"
        .reconstructedStep],
    paperClaim .timeResult .timeEnergyResult .mainConclusion
      [originalPaper 701
        "extend the complementarity analysis from position-momentum to time-energy descriptions"],

    paperClaim .classicalSetup .classicalDescriptionSetup .setupPremise
      [originalPaper 701
        "distinguish object from measuring instrument and describe the apparatus in classical terms"],
    paperClaim .classicalAssessment .classicalDescriptionAssessment
      .intermediate
      [originalPaper 701
        "allow a movable cut only where quantum and classical descriptions are effectively equivalent",
       originalPaper 702
        "compare arrangement dependence with reference-system dependence and defer fuller mathematical treatment"],
    paperClaim .classicalResult .classicalDescriptionResult .mainConclusion
      [originalPaper 701
        "interpret quantum symbols only through rules predicting outcomes for a classically described arrangement"],
    paperClaim .deferredTreatment .furtherTreatmentDeferred .intermediate
      [originalPaper 701
        "defer the fuller relativistic and mathematical treatment to a paper under preparation",
       originalPaper 702
        "state that the omitted arrangements require further development"],

    paperClaim .representationCalculation
      .contextualRepresentationCalculation .intermediate
      [originalPaper 700
        "use every unambiguous prediction available in each selected arrangement"
        .reconstructedStep],
    paperClaim .contextualCompleteness .contextualCompleteness .intermediate
      [originalPaper 700
        "represent every quantity that is unambiguously meaningful in its arrangement"
        .normalizedStatement,
       originalPaper 701
        "the time-energy and classically described apparatus discussion supplies concrete arrangement-relative quantities"],
    paperClaim .usesAllPredictions .usesAllUnambiguousPredictions
      .setupPremise
      [originalPaper 700
        "characterize the description as rationally utilizing every possibility of unambiguous interpretation"],
    paperClaim .completenessAssessment .completenessAssessment .intermediate
      [originalPaper 696
        "state that quantum mechanics within its scope would appear to satisfy rational demands of completeness"
        .normalizedStatement],
    paperClaim .scopedCompleteness .scopedCompletenessResult
      .mainConclusion
      [originalPaper 700
        "defend completeness only within the arrangement-relative scope of unambiguous predictions"],

    paperClaim .completeResult .completePaperResult .mainConclusion
      [originalPaper 696
        "organize the criterion diagnosis, examples, EPR reply, and scoped completeness defense",
       originalPaper 702
        "close with the arrangement-dependent revision of physical reality"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateFixedSetup, premises := [], conclusion := .fixedSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyFixedCalculation, premises := [],
      conclusion := .fixedCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveFixedResult,
      premises := [.fixedSetup, .fixedCalculation],
      conclusion := .fixedResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateRecoilSetup, premises := [], conclusion := .recoilSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyRecoilCalculation, premises := [],
      conclusion := .recoilCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveRecoilResult,
      premises := [.recoilSetup, .recoilCalculation],
      conclusion := .recoilResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyComplementarityAssessment, premises := [],
      conclusion := .complementarityAssessment,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveComplementarity,
      premises := [.fixedResult, .recoilResult,
        .complementarityAssessment],
      conclusion := .complementarityResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateEPRSetup, premises := [], conclusion := .eprSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyEPRCalculation, premises := [],
      conclusion := .eprCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveEPRArrangement,
      premises := [.eprSetup, .eprCalculation],
      conclusion := .eprArrangementResult,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyEPRAssessment, premises := [],
      conclusion := .eprAssessment, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveEPRReply,
      premises := [.complementarityResult, .eprArrangementResult,
        .eprAssessment],
      conclusion := .eprReply, inference := .obstruction,
      justification := .paperDerivation },

    { id := .stateTimeSetup, premises := [], conclusion := .timeSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyTimeCalculation, premises := [],
      conclusion := .timeCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveTimeResult,
      premises := [.timeSetup, .timeCalculation],
      conclusion := .timeResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateClassicalSetup, premises := [],
      conclusion := .classicalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyClassicalAssessment, premises := [],
      conclusion := .classicalAssessment,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveClassicalResult,
      premises := [.timeResult, .classicalSetup, .classicalAssessment],
      conclusion := .classicalResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainDeferredTreatment,
      premises := [.classicalResult],
      conclusion := .deferredTreatment,
      inference := .logicalComposition,
      justification := .openObligation },

    { id := .supplyRepresentationCalculation, premises := [],
      conclusion := .representationCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .realizeContextualCompleteness,
      premises := [.representationCalculation, .classicalResult],
      conclusion := .contextualCompleteness,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateUsesAllPredictions, premises := [],
      conclusion := .usesAllPredictions, inference := .introduce,
      justification := .interpretiveInference },
    { id := .supplyCompletenessAssessment, premises := [],
      conclusion := .completenessAssessment,
      inference := .logicalComposition,
      justification := .authorExpectation },
    { id := .deriveScopedCompleteness,
      premises := [.classicalResult, .eprReply,
        .contextualCompleteness, .usesAllPredictions,
        .completenessAssessment],
      conclusion := .scopedCompleteness,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .assembleCompletePaper,
      premises := [.fixedResult, .recoilResult, .complementarityResult,
        .eprReply, .timeResult, .classicalResult, .scopedCompleteness],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .paperDerivation }
  ]

def stepSources : StepId -> List SourceRef
  | .stateFixedSetup => [originalPaper 697 "fix the diaphragm to the spatial support"]
  | .supplyFixedCalculation => [originalPaper 697 "calculate the fixed-diaphragm consequences"]
  | .deriveFixedResult => [originalPaper 697 "retain position and interference scope"]
  | .stateRecoilSetup => [originalPaper 698 "control diaphragm recoil momentum"]
  | .supplyRecoilCalculation => [originalPaper 698 "apply momentum conservation and uncertainty"]
  | .deriveRecoilResult => [originalPaper 698 "retain momentum and erased-interference scope"]
  | .supplyComplementarityAssessment => [originalPaper 699 "interpret the arrangements as complementary"]
  | .deriveComplementarity => [originalPaper 699 "exclude a merely ignorant joint-value reading"]
  | .stateEPRSetup => [originalPaper 699 "reproduce the EPR correlated-pair setup"]
  | .supplyEPRCalculation => [originalPaper 700 "analyze both possible remote predictions"]
  | .deriveEPRArrangement => [originalPaper 700 "separate the two prediction conditions"]
  | .supplyEPRAssessment => [originalPaper 700 "diagnose the criterion's ambiguity"]
  | .deriveEPRReply => [originalPaper 700 "reject the incompleteness inference"]
  | .stateTimeSetup => [originalPaper 700 "introduce clock-controlled arrangements"]
  | .supplyTimeCalculation => [originalPaper 701 "analyze time-energy exchange"]
  | .deriveTimeResult => [originalPaper 701 "extend complementarity to time and energy"]
  | .stateClassicalSetup => [originalPaper 701 "require a classical apparatus description"]
  | .supplyClassicalAssessment => [originalPaper 701 "analyze the flexible object-apparatus cut"]
  | .deriveClassicalResult => [originalPaper 701 "state the arrangement-relative interpretation rule"]
  | .retainDeferredTreatment => [originalPaper 701 "retain the promised fuller treatment as deferred"]
  | .supplyRepresentationCalculation => [originalPaper 700 "represent each unambiguous quantity"]
  | .realizeContextualCompleteness =>
      [originalPaper 700 "realize arrangement-relative completeness",
       originalPaper 701
        "retain concrete time-energy meaning inside the classical apparatus scope"]
  | .stateUsesAllPredictions => [originalPaper 700 "retain all unambiguous prediction possibilities"]
  | .supplyCompletenessAssessment => [originalPaper 696 "retain the within-scope completeness assessment"]
  | .deriveScopedCompleteness => [originalPaper 700 "derive the scoped defense"]
  | .assembleCompletePaper => [originalPaper 702 "assemble the complete argument"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def fixedRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .fixedDiaphragm, kind := .positionArrangement,
    dependsOn := [],
    steps := [.stateFixedSetup, .supplyFixedCalculation,
      .deriveFixedResult],
    outputs := [.fixedSetup, .fixedCalculation, .fixedResult] }

def recoilRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .recoilControlled, kind := .momentumArrangement,
    dependsOn := [],
    steps := [.stateRecoilSetup, .supplyRecoilCalculation,
      .deriveRecoilResult],
    outputs := [.recoilSetup, .recoilCalculation, .recoilResult] }

def complementarityRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .slitComplementarity, kind := .complementaryArrangements,
    dependsOn := [.fixedDiaphragm, .recoilControlled],
    steps := [.supplyComplementarityAssessment,
      .deriveComplementarity],
    outputs := [.complementarityAssessment, .complementarityResult] }

def eprRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .eprReply, kind := .eprCriterionReply,
    dependsOn := [.slitComplementarity],
    steps := [.stateEPRSetup, .supplyEPRCalculation,
      .deriveEPRArrangement, .supplyEPRAssessment, .deriveEPRReply],
    outputs := [.eprSetup, .eprCalculation, .eprArrangementResult,
      .eprAssessment, .eprReply] }

def timeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .timeEnergy, kind := .timeEnergyExtension,
    dependsOn := [],
    steps := [.stateTimeSetup, .supplyTimeCalculation, .deriveTimeResult],
    outputs := [.timeSetup, .timeCalculation, .timeResult] }

def classicalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .classicalDescription, kind := .classicalApparatusInterpretation,
    dependsOn := [.timeEnergy],
    steps := [.stateClassicalSetup, .supplyClassicalAssessment,
      .deriveClassicalResult, .retainDeferredTreatment],
    outputs := [.classicalSetup, .classicalAssessment, .classicalResult,
      .deferredTreatment] }

def completenessRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scopedCompleteness, kind := .contextualCompletenessDefense,
    dependsOn := [.eprReply, .classicalDescription],
    steps := [.supplyRepresentationCalculation,
      .realizeContextualCompleteness, .stateUsesAllPredictions,
      .supplyCompletenessAssessment, .deriveScopedCompleteness],
    outputs := [.representationCalculation, .contextualCompleteness,
      .usesAllPredictions, .completenessAssessment, .scopedCompleteness] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completePaper, kind := .completeArgument,
    dependsOn := [.fixedDiaphragm, .recoilControlled,
      .slitComplementarity, .eprReply, .timeEnergy,
      .classicalDescription, .scopedCompleteness],
    steps := [.assembleCompletePaper], outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [fixedRoute, recoilRoute, complementarityRoute, eprRoute,
    timeRoute, classicalRoute, completenessRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Bohr's arrangement-relative completeness reply (1935)"
    sources := [originalPaper 696 "complete original paper, pp. 696-702"]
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
    fixedRoute.dependsOn = [] ∧
      recoilRoute.dependsOn = [] ∧
      complementarityRoute.dependsOn =
        [.fixedDiaphragm, .recoilControlled] ∧
      eprRoute.dependsOn = [.slitComplementarity] ∧
      timeRoute.dependsOn = [] ∧
      classicalRoute.dependsOn = [.timeEnergy] ∧
      completenessRoute.dependsOn =
        [.eprReply, .classicalDescription] ∧
      completeRoute.dependsOn =
        [.fixedDiaphragm, .recoilControlled, .slitComplementarity,
          .eprReply, .timeEnergy, .classicalDescription,
          .scopedCompleteness] := by
  native_decide

theorem local_setups_are_independent_hypotheses :
    argument.stepRule? .stateFixedSetup = some ([], .fixedSetup) ∧
      argument.stepRule? .stateRecoilSetup = some ([], .recoilSetup) ∧
      argument.stepRule? .stateEPRSetup = some ([], .eprSetup) ∧
      argument.stepRule? .stateTimeSetup = some ([], .timeSetup) ∧
      argument.stepRule? .stateClassicalSetup =
        some ([], .classicalSetup) := by
  native_decide

-- Implication-shaped calculations and assessments are source contracts.
-- Downstream result steps apply them to the selected physical inputs.
theorem calculation_and_assessment_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyFixedCalculation =
        some ([], .fixedCalculation) ∧
      argument.stepRule? .supplyRecoilCalculation =
        some ([], .recoilCalculation) ∧
      argument.stepRule? .supplyComplementarityAssessment =
        some ([], .complementarityAssessment) ∧
      argument.stepRule? .supplyEPRCalculation =
        some ([], .eprCalculation) ∧
      argument.stepRule? .supplyEPRAssessment =
        some ([], .eprAssessment) ∧
      argument.stepRule? .supplyTimeCalculation =
        some ([], .timeCalculation) ∧
      argument.stepRule? .supplyClassicalAssessment =
        some ([], .classicalAssessment) ∧
      argument.stepRule? .supplyRepresentationCalculation =
        some ([], .representationCalculation) ∧
      argument.stepRule? .stateUsesAllPredictions =
        some ([], .usesAllPredictions) ∧
      argument.stepRule? .supplyCompletenessAssessment =
        some ([], .completenessAssessment) := by
  native_decide

theorem early_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveFixedResult =
        some ([.fixedSetup, .fixedCalculation], .fixedResult) ∧
      argument.stepRule? .deriveRecoilResult =
        some ([.recoilSetup, .recoilCalculation], .recoilResult) ∧
      argument.stepRule? .deriveComplementarity =
        some ([.fixedResult, .recoilResult,
          .complementarityAssessment], .complementarityResult) ∧
      argument.stepRule? .deriveEPRArrangement =
        some ([.eprSetup, .eprCalculation], .eprArrangementResult) ∧
      argument.stepRule? .deriveEPRReply =
        some ([.complementarityResult, .eprArrangementResult,
          .eprAssessment], .eprReply) ∧
      argument.stepRule? .deriveTimeResult =
        some ([.timeSetup, .timeCalculation], .timeResult) := by
  native_decide

theorem late_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveClassicalResult =
        some ([.timeResult, .classicalSetup, .classicalAssessment],
          .classicalResult) ∧
      argument.stepRule? .retainDeferredTreatment =
        some ([.classicalResult], .deferredTreatment) ∧
      argument.stepRule? .realizeContextualCompleteness =
        some ([.representationCalculation, .classicalResult],
          .contextualCompleteness) ∧
      argument.stepRule? .deriveScopedCompleteness =
        some ([.classicalResult, .eprReply,
          .contextualCompleteness, .usesAllPredictions,
          .completenessAssessment], .scopedCompleteness) ∧
      argument.stepRule? .assembleCompletePaper =
        some ([.fixedResult, .recoilResult, .complementarityResult,
          .eprReply, .timeResult, .classicalResult,
          .scopedCompleteness], .completeResult) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.stepRule? .deriveComplementarity =
        some ([.fixedResult, .recoilResult,
          .complementarityAssessment], .complementarityResult) ∧
      argument.stepRule? .deriveEPRReply =
        some ([.complementarityResult, .eprArrangementResult,
          .eprAssessment], .eprReply) ∧
      argument.stepRule? .deriveClassicalResult =
        some ([.timeResult, .classicalSetup, .classicalAssessment],
          .classicalResult) ∧
      argument.stepRule? .realizeContextualCompleteness =
        some ([.representationCalculation, .classicalResult],
          .contextualCompleteness) ∧
      argument.stepRule? .deriveScopedCompleteness =
        some ([.classicalResult, .eprReply,
          .contextualCompleteness, .usesAllPredictions,
          .completenessAssessment], .scopedCompleteness) ∧
      argument.stepRule? .assembleCompletePaper =
        some ([.fixedResult, .recoilResult, .complementarityResult,
          .eprReply, .timeResult, .classicalResult,
          .scopedCompleteness], .completeResult) := by
  native_decide

theorem epr_reply_retains_interpretive_basis :
    argument.ClaimReliesOnJustification
      .eprReply .interpretiveInference := by
  decide

theorem scoped_completeness_retains_author_qualification :
    argument.ClaimReliesOnJustification
      .scopedCompleteness .authorExpectation := by
  decide

theorem classical_scope_retains_deferred_extension :
    argument.ClaimReliesOnJustification
      .deferredTreatment .openObligation := by
  decide

end PhysicsLogic.Papers.Bohr1935
