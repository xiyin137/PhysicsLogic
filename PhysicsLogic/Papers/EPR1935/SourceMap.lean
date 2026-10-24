import PhysicsLogic.Logic.Route

/-!
# Einstein-Podolsky-Rosen 1935 Source Map

This auxiliary module records provenance and paper order for *Can
Quantum-Mechanical Description of Physical Reality Be Considered Complete?*
The proposition-valued semantics remain in `PhysicsLogic.Papers.EPR1935`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.EPR1935

open PhysicsLogic.Logic

inductive Atom where
  | empiricalCorrectnessCriterion
  | satisfactionRequiresCorrectnessAndCompleteness
  | completenessQuestionSelectedForStudy
  | sufficientRealityCriterion
  | completenessCondition
  | singleSystemQuantumCalculation
  | singleSystemRepresentationObstructionCalculation
  | wavefunctionAlternative
  | separatedSystemsSetup
  | conditionalStateCalculation
  | concretePositionMomentumCalculation
  | remoteCorrelationCalculation
  | predictionReadoutPrinciple
  | separationNonDisturbancePrinciple
  | sharedRemoteCorrelationPrediction
  | sameRemoteRealityTransferPrinciple
  | commonRemoteRealityBridge
  | jointRepresentationObstructionCalculation
  | wavefunctionDescriptionIncomplete
  | simultaneousMeasurementRealityRestriction
  | distantChoiceDependenceCalculation
  | distantChoiceDependenceResult
  | reasonableRealityExcludesDistantChoiceDependence
  | simultaneousMeasurementObjectionRejected
  | alternativeTheoryAssessment
  | completeAlternativeTheoryNotSupplied
  | completeAlternativeTheoryExpected
deriving DecidableEq, Repr

inductive ClaimId where
  | correctnessCriterion
  | satisfactionRequirement
  | selectedQuestionScope
  | realityCriterion
  | completenessCondition
  | singleSystemCalculation
  | singleSystemObstructionCalculation
  | alternativeResult
  | separatedSetup
  | conditionalCalculation
  | concretePairCalculation
  | remoteCorrelationCalculation
  | predictionPrinciple
  | nonDisturbancePrinciple
  | sharedPredictionResult
  | sameRealityTransferPrinciple
  | commonRealityBridge
  | obstructionCalculation
  | incompletenessResult
  | simultaneousRestriction
  | dependenceCalculation
  | dependenceResult
  | realityIndependence
  | objectionResult
  | theoryAssessment
  | noTheorySupplied
  | theoryExpected
deriving DecidableEq, Repr

inductive StepId where
  | defineEmpiricalCorrectness
  | stateSatisfactionRequirement
  | stateSelectedQuestionScope
  | stateRealityCriterion
  | defineCompletenessCondition
  | supplySingleSystemCalculation
  | supplySingleSystemObstructionCalculation
  | deriveAlternative
  | stateSeparatedSetup
  | supplyConditionalCalculation
  | supplyConcretePairCalculation
  | deriveRemoteCorrelations
  | statePredictionPrinciple
  | stateNonDisturbancePrinciple
  | realizeSharedPrediction
  | stateSameRealityTransferPrinciple
  | deriveCommonRemoteReality
  | supplyObstructionCalculation
  | deriveIncompleteness
  | stateSimultaneousRestriction
  | supplyDependenceCalculation
  | deriveDistantChoiceDependence
  | stateRealityIndependence
  | rejectObjection
  | stateTheoryAssessment
  | retainNoTheorySupplied
  | retainTheoryExpectation
deriving DecidableEq, Repr

inductive RouteId where
  | criteria
  | singleSystemAlternative
  | separatedConditionalStates
  | remotePrediction
  | commonRemoteReality
  | incompleteness
  | simultaneousMeasurementObjection
  | alternativeTheoryScope
deriving DecidableEq, Repr

inductive RouteKind where
  | conceptualCriteria
  | noncommutingSingleSystemAlternative
  | separatedSystemStateAssignment
  | remoteCorrelationInference
  | procedureIndependentRemoteReality
  | completenessReductio
  | objectionAssessment
  | openTheoryAssessment
deriving DecidableEq, Repr

def originalPaper
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "A. Einstein, B. Podolsky, and N. Rosen, Can Quantum-Mechanical Description of Physical Reality Be Considered Complete?, Physical Review 47 (1935) 777-780"
    locator :=
      "Physical Review p. " ++ toString page ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .correctnessCriterion .empiricalCorrectnessCriterion
      .termDefinition
      [originalPaper 777
        "correctness is judged by the degree of agreement between theoretical conclusions and human experience in experiment and measurement"],
    paperClaim .satisfactionRequirement
      .satisfactionRequiresCorrectnessAndCompleteness .setupPremise
      [originalPaper 777
        "the concepts of a theory are satisfactory only if both correctness and completeness receive positive answers"],
    paperClaim .selectedQuestionScope
      .completenessQuestionSelectedForStudy .setupPremise
      [originalPaper 777
        "the paper selects the second question, completeness, for study as applied to quantum mechanics"],
    paperClaim .realityCriterion .sufficientRealityCriterion
      .setupPremise
      [originalPaper 777
        "certainty without disturbance is a sufficient, explicitly nonexhaustive criterion of physical reality"],
    paperClaim .completenessCondition .completenessCondition
      .termDefinition
      [originalPaper 777
        "a complete theory contains a counterpart for every element of physical reality",
       originalPaper 780
        "the separated-system argument supplies concrete position and momentum elements of reality to which the completeness condition is applied"],

    paperClaim .singleSystemCalculation .singleSystemQuantumCalculation
      .intermediate
      [originalPaper 778
        "an eigenstate fixes one quantity while the complementary noncommuting quantity is not predictable and its measurement changes the state"],
    paperClaim .singleSystemObstructionCalculation
      .singleSystemRepresentationObstructionCalculation
      .intermediate
      [originalPaper 778
        "the single-system eigenstate example supplies the obstruction to jointly representing the noncommuting pair"
        .reconstructedStep],
    paperClaim .alternativeResult .wavefunctionAlternative
      .mainConclusion
      [originalPaper 778
        "either the wave-function description is incomplete or noncommuting quantities cannot have simultaneous reality"],

    paperClaim .separatedSetup .separatedSystemsSetup
      .setupPremise
      [originalPaper 779
        "distinct systems I and II interact only during preparation and no longer interact when the later measurement on system I is performed"],
    paperClaim .conditionalCalculation .conditionalStateCalculation
      .intermediate
      [originalPaper 779
        "equations (7) and (8) expand one joint wave function in two alternative bases, whose measurements assign different conditional wave functions to system II while describing the same remote reality"],
    paperClaim .concretePairCalculation
      .concretePositionMomentumCalculation .intermediate
      [originalPaper 779
        "equations (9)-(10) begin the continuous-variable position-momentum specialization",
       originalPaper 780
        "equations (11)-(18) retain the remote momentum and position conditional wave functions, eigenvalues, and noncommutator",
       originalPaper 779
        "the unrestricted continuum state in equation (9) is a nonzero distributional idealization rather than a square-normalizable prepared state"
        .reconstructedStep,
       originalPaper 780
        "the Dirac delta in equations (14) and (16) acts by evaluating test functions, with the remote position conditional distribution carrying the printed factor h"
        .reconstructedStep,
       originalPaper 780
        "the exact position-momentum argument supplies no finite-resolution regularization or transfer to an approximately prepared state"
        .reconstructedStep],

    paperClaim .remoteCorrelationCalculation .remoteCorrelationCalculation
      .intermediate
      [originalPaper 780
        "either remote momentum or remote position can be predicted exactly from the corresponding measurement on system I"
        .reconstructedStep],
    paperClaim .predictionPrinciple .predictionReadoutPrinciple
      .setupPremise
      [originalPaper 780
        "the conditional eigenvalue calculation is read as a certainty prediction for system II"],
    paperClaim .nonDisturbancePrinciple
      .separationNonDisturbancePrinciple .setupPremise
      [originalPaper 779
        "state that no real change can occur in system II after interaction ends",
       originalPaper 780
        "apply non-disturbance to either remote prediction"],
    paperClaim .sharedPredictionResult
      .sharedRemoteCorrelationPrediction .intermediate
      [originalPaper 780
        "both alternative remote quantities satisfy certainty and non-disturbance under their respective procedures"
        .normalizedStatement],

    paperClaim .sameRealityTransferPrinciple
      .sameRemoteRealityTransferPrinciple .setupPremise
      [originalPaper 779
        "the two conditional wave functions are assigned to the same reality of system II",
       originalPaper 780
        "the reality attributed to system II cannot depend on which non-disturbing procedure is chosen on system I"],
    paperClaim .commonRealityBridge .commonRemoteRealityBridge
      .intermediate
      [originalPaper 779
        "alternative conditional descriptions concern one remote physical reality"
        .reconstructedStep,
       originalPaper 780
        "procedure-relative reality attributions are combined as simultaneous elements of that remote reality"
        .reconstructedStep],

    paperClaim .obstructionCalculation
      .jointRepresentationObstructionCalculation .intermediate
      [originalPaper 778
        "a complete wave-function description would have to contain both definite values"
        .reconstructedStep,
       originalPaper 780
        "apply the joint-representation obstruction to the concrete pair"
        .reconstructedStep],
    paperClaim .incompletenessResult
      .wavefunctionDescriptionIncomplete .mainConclusion
      [originalPaper 780
        "assuming wave-function completeness makes both alternatives real and contradicts the earlier alternative, so the wave-function description is incomplete"],

    paperClaim .simultaneousRestriction
      .simultaneousMeasurementRealityRestriction .setupPremise
      [originalPaper 780
        "objection: quantities count as simultaneous elements of reality only when simultaneously measured or predicted"],
    paperClaim .dependenceCalculation
      .distantChoiceDependenceCalculation .intermediate
      [originalPaper 780
        "reason from the simultaneous-measurement restriction and the established remote prediction to distant-choice dependence"
        .reconstructedStep],
    paperClaim .dependenceResult
      .distantChoiceDependenceResult .intermediate
      [originalPaper 780
        "the objection would make the reality of system-II quantities depend on which measurement is chosen on system I"
        .reconstructedStep],
    paperClaim .realityIndependence
      .reasonableRealityExcludesDistantChoiceDependence .setupPremise
      [originalPaper 780
        "a reasonable definition of reality cannot permit dependence on a remote procedure that does not disturb the system"],
    paperClaim .objectionResult
      .simultaneousMeasurementObjectionRejected .mainConclusion
      [originalPaper 780
        "the simultaneous-measurement restriction is rejected because it makes reality depend on the distant measurement choice"],

    paperClaim .theoryAssessment .alternativeTheoryAssessment
      .intermediate
      [originalPaper 780
        "the paper has not constructed a complete alternative theory but states belief that one is possible"],
    paperClaim .noTheorySupplied .completeAlternativeTheoryNotSupplied
      .intermediate
      [originalPaper 780
        "whether such a complete description exists is explicitly left open"],
    paperClaim .theoryExpected .completeAlternativeTheoryExpected
      .intermediate
      [originalPaper 780
        "the authors state their belief that such a theory is possible"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .defineEmpiricalCorrectness, premises := [],
      conclusion := .correctnessCriterion, inference := .introduce,
      justification := .definition },
    { id := .stateSatisfactionRequirement, premises := [],
      conclusion := .satisfactionRequirement, inference := .introduce,
      justification := .definition },
    { id := .stateSelectedQuestionScope, premises := [],
      conclusion := .selectedQuestionScope, inference := .introduce,
      justification := .definition },
    { id := .stateRealityCriterion, premises := [],
      conclusion := .realityCriterion, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .defineCompletenessCondition, premises := [],
      conclusion := .completenessCondition, inference := .introduce,
      justification := .definition },

    { id := .supplySingleSystemCalculation, premises := [],
      conclusion := .singleSystemCalculation, inference := .computation,
      justification := .importedResult },
    { id := .supplySingleSystemObstructionCalculation,
      premises := [],
      conclusion := .singleSystemObstructionCalculation,
      inference := .computation,
      justification := .paperDerivation },
    { id := .deriveAlternative,
      premises := [.singleSystemCalculation,
        .singleSystemObstructionCalculation],
      conclusion := .alternativeResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateSeparatedSetup, premises := [],
      conclusion := .separatedSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyConditionalCalculation, premises := [],
      conclusion := .conditionalCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyConcretePairCalculation, premises := [],
      conclusion := .concretePairCalculation, inference := .computation,
      justification := .paperDerivation },

    { id := .deriveRemoteCorrelations,
      premises := [.conditionalCalculation, .concretePairCalculation],
      conclusion := .remoteCorrelationCalculation,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .statePredictionPrinciple, premises := [],
      conclusion := .predictionPrinciple, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateNonDisturbancePrinciple, premises := [],
      conclusion := .nonDisturbancePrinciple, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .realizeSharedPrediction,
      premises := [.separatedSetup, .remoteCorrelationCalculation,
        .predictionPrinciple, .nonDisturbancePrinciple],
      conclusion := .sharedPredictionResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateSameRealityTransferPrinciple, premises := [],
      conclusion := .sameRealityTransferPrinciple,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .deriveCommonRemoteReality,
      premises := [.conditionalCalculation, .sameRealityTransferPrinciple],
      conclusion := .commonRealityBridge,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyObstructionCalculation, premises := [],
      conclusion := .obstructionCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveIncompleteness,
      premises := [.realityCriterion, .separatedSetup,
        .conditionalCalculation, .concretePairCalculation,
        .predictionPrinciple, .nonDisturbancePrinciple,
        .commonRealityBridge, .obstructionCalculation],
      conclusion := .incompletenessResult,
      inference := .obstruction,
      justification := .paperDerivation },

    { id := .stateSimultaneousRestriction, premises := [],
      conclusion := .simultaneousRestriction, inference := .introduce,
      justification := .reductioHypothesis },
    { id := .supplyDependenceCalculation, premises := [],
      conclusion := .dependenceCalculation,
      inference := .computation,
      justification := .paperDerivation },
    { id := .deriveDistantChoiceDependence,
      premises := [.sharedPredictionResult, .simultaneousRestriction,
        .dependenceCalculation],
      conclusion := .dependenceResult,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateRealityIndependence, premises := [],
      conclusion := .realityIndependence, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .rejectObjection,
      premises := [.dependenceResult, .realityIndependence],
      conclusion := .objectionResult,
      inference := .obstruction,
      justification := .logicalRule,
      discharges := [.stateSimultaneousRestriction] },

    { id := .stateTheoryAssessment, premises := [],
      conclusion := .theoryAssessment, inference := .introduce,
      justification := .authorExpectation },
    { id := .retainNoTheorySupplied, premises := [.theoryAssessment],
      conclusion := .noTheorySupplied, inference := .logicalComposition,
      justification := .openObligation },
    { id := .retainTheoryExpectation, premises := [.theoryAssessment],
      conclusion := .theoryExpected, inference := .logicalComposition,
      justification := .authorExpectation }
  ]

def stepSources : StepId → List SourceRef
  | .defineEmpiricalCorrectness =>
      [originalPaper 777
        "define empirical correctness by agreement of theory conclusions with experience"]
  | .stateSatisfactionRequirement =>
      [originalPaper 777
        "require positive correctness and completeness judgments for satisfactory concepts"]
  | .stateSelectedQuestionScope =>
      [originalPaper 777
        "select completeness, not the empirical-correctness assessment, as the paper's question"]
  | .stateRealityCriterion =>
      [originalPaper 777 "state the sufficient reality criterion"]
  | .defineCompletenessCondition =>
      [originalPaper 777
        "define completeness by representation of every reality element",
       originalPaper 780
        "apply that definition to concrete position and momentum reality elements"]
  | .supplySingleSystemCalculation =>
      [originalPaper 778 "analyze momentum eigenstate and complementary position"]
  | .supplySingleSystemObstructionCalculation =>
      [originalPaper 778
        "calculate the obstruction to jointly representing the noncommuting pair"]
  | .deriveAlternative =>
      [originalPaper 778 "state the two alternatives"]
  | .stateSeparatedSetup =>
      [originalPaper 779 "prepare interacting systems and then separate them"]
  | .supplyConditionalCalculation =>
      [originalPaper 779
        "retain equations (7) and (8), the two alternative basis expansions of one joint state"]
  | .supplyConcretePairCalculation =>
      [originalPaper 779
        "retain equations (9) and (10), the correlated continuum state and momentum basis",
       originalPaper 780
        "retain equations (11)-(18), the momentum and position conditional states, eigenvalues, and noncommutator"]
  | .deriveRemoteCorrelations =>
      [originalPaper 780 "read exact remote values from the conditional eigenstates"]
  | .statePredictionPrinciple =>
      [originalPaper 780 "interpret the eigenvalue readout as certainty"]
  | .stateNonDisturbancePrinciple =>
      [originalPaper 779 "state absence of later interaction",
       originalPaper 780 "use it as non-disturbance"]
  | .realizeSharedPrediction =>
      [originalPaper 780 "establish both alternative remote predictions"]
  | .stateSameRealityTransferPrinciple =>
      [originalPaper 779 "identify both conditional descriptions with the same remote reality",
       originalPaper 780 "exclude dependence of remote reality on the non-disturbing distant choice"]
  | .deriveCommonRemoteReality =>
      [originalPaper 780 "combine the two procedure-relative reality attributions in one remote reality"]
  | .supplyObstructionCalculation =>
      [originalPaper 778
        "formulate the joint-representation obstruction",
       originalPaper 780
        "apply it to the remote noncommuting pair"]
  | .deriveIncompleteness =>
      [originalPaper 780 "complete the reductio against wave-function completeness"]
  | .stateSimultaneousRestriction =>
      [originalPaper 780 "introduce the simultaneous-measurement objection"]
  | .supplyDependenceCalculation =>
      [originalPaper 780
        "retain the distant-choice dependence argument as a source contract"
        .reconstructedStep]
  | .deriveDistantChoiceDependence =>
      [originalPaper 780
        "apply the dependence argument under the objection"
        .reconstructedStep]
  | .stateRealityIndependence =>
      [originalPaper 780 "require remote-choice independence of reality"]
  | .rejectObjection =>
      [originalPaper 780 "reject the objection"]
  | .stateTheoryAssessment =>
      [originalPaper 780 "separate the open construction problem from author belief"]
  | .retainNoTheorySupplied =>
      [originalPaper 780 "leave existence of a complete theory open"]
  | .retainTheoryExpectation =>
      [originalPaper 780 "record belief in a possible complete theory"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def criteriaRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .criteria
    kind := .conceptualCriteria
    dependsOn := []
    steps := [.defineEmpiricalCorrectness, .stateSatisfactionRequirement,
      .stateSelectedQuestionScope, .stateRealityCriterion,
      .defineCompletenessCondition]
    outputs := [.correctnessCriterion, .satisfactionRequirement,
      .selectedQuestionScope, .realityCriterion, .completenessCondition] }

def singleSystemRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .singleSystemAlternative
    kind := .noncommutingSingleSystemAlternative
    dependsOn := []
    steps := [.supplySingleSystemCalculation,
      .supplySingleSystemObstructionCalculation, .deriveAlternative]
    outputs := [.alternativeResult] }

def separatedRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .separatedConditionalStates
    kind := .separatedSystemStateAssignment
    dependsOn := []
    steps := [.stateSeparatedSetup, .supplyConditionalCalculation,
      .supplyConcretePairCalculation]
    outputs := [.separatedSetup, .conditionalCalculation,
      .concretePairCalculation] }

def remotePredictionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .remotePrediction
    kind := .remoteCorrelationInference
    dependsOn := [.separatedConditionalStates]
    steps := [.deriveRemoteCorrelations, .statePredictionPrinciple,
      .stateNonDisturbancePrinciple, .realizeSharedPrediction]
    outputs := [.remoteCorrelationCalculation, .predictionPrinciple,
      .nonDisturbancePrinciple, .sharedPredictionResult] }

def commonRealityRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .commonRemoteReality
    kind := .procedureIndependentRemoteReality
    dependsOn := [.separatedConditionalStates]
    steps := [.stateSameRealityTransferPrinciple,
      .deriveCommonRemoteReality]
    outputs := [.sameRealityTransferPrinciple, .commonRealityBridge] }

def incompletenessRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .incompleteness
    kind := .completenessReductio
    dependsOn := [.criteria, .remotePrediction, .commonRemoteReality]
    steps := [.supplyObstructionCalculation, .deriveIncompleteness]
    outputs := [.incompletenessResult] }

def objectionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .simultaneousMeasurementObjection
    kind := .objectionAssessment
    dependsOn := [.remotePrediction]
    steps := [.stateSimultaneousRestriction,
      .supplyDependenceCalculation, .deriveDistantChoiceDependence,
      .stateRealityIndependence, .rejectObjection]
    outputs := [.objectionResult] }

def theoryScopeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .alternativeTheoryScope
    kind := .openTheoryAssessment
    dependsOn := []
    steps := [.stateTheoryAssessment, .retainNoTheorySupplied,
      .retainTheoryExpectation]
    outputs := [.noTheorySupplied, .theoryExpected] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [criteriaRoute, singleSystemRoute, separatedRoute,
    remotePredictionRoute, commonRealityRoute, incompletenessRoute,
    objectionRoute, theoryScopeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Einstein-Podolsky-Rosen completeness argument (1935)"
    sources := [originalPaper 777 "complete original paper, pp. 777-780"]
    claims := claims
    steps := steps
    mainConclusion := .incompletenessResult }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by
  native_decide

theorem argument_auditable : argument.auditable = true := by
  native_decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  native_decide

theorem separated_conditional_route_exposes_equations_seven_through_eighteen :
    separatedRoute.steps.contains .supplyConditionalCalculation = true /\
      separatedRoute.steps.contains .supplyConcretePairCalculation = true /\
        separatedRoute.outputs.contains .conditionalCalculation = true /\
          separatedRoute.outputs.contains .concretePairCalculation = true /\
            remotePredictionRoute.steps.contains .deriveRemoteCorrelations =
              true /\
              remotePredictionRoute.outputs.contains
                .remoteCorrelationCalculation = true := by
  native_decide

theorem routes_have_exact_predecessor_graph :
    criteriaRoute.dependsOn = [] ∧
      singleSystemRoute.dependsOn = [] ∧
      separatedRoute.dependsOn = [] ∧
      remotePredictionRoute.dependsOn = [.separatedConditionalStates] ∧
      commonRealityRoute.dependsOn = [.separatedConditionalStates] ∧
      incompletenessRoute.dependsOn =
        [.criteria, .remotePrediction, .commonRemoteReality] ∧
      objectionRoute.dependsOn = [.remotePrediction] ∧
      theoryScopeRoute.dependsOn = [] := by
  native_decide

theorem definitions_and_local_inputs_are_independent_hypotheses :
    argument.stepRule? .defineEmpiricalCorrectness =
        some ([], .correctnessCriterion) ∧
      argument.stepRule? .stateSatisfactionRequirement =
        some ([], .satisfactionRequirement) ∧
      argument.stepRule? .stateSelectedQuestionScope =
        some ([], .selectedQuestionScope) ∧
      argument.stepRule? .stateRealityCriterion =
        some ([], .realityCriterion) ∧
      argument.stepRule? .defineCompletenessCondition =
        some ([], .completenessCondition) ∧
      argument.stepRule? .stateSeparatedSetup =
        some ([], .separatedSetup) ∧
      argument.stepRule? .stateSimultaneousRestriction =
        some ([], .simultaneousRestriction) ∧
      argument.stepRule? .stateRealityIndependence =
        some ([], .realityIndependence) ∧
      argument.stepRule? .stateTheoryAssessment =
        some ([], .theoryAssessment) := by
  native_decide

-- Source calculations and implication-valued bridge contracts are not
-- manufactured from their eventual inputs. Later steps apply them.
theorem source_calculations_and_bridge_contracts_are_independent_hypotheses :
    argument.stepRule? .supplySingleSystemCalculation =
        some ([], .singleSystemCalculation) ∧
      argument.stepRule? .supplySingleSystemObstructionCalculation =
        some ([], .singleSystemObstructionCalculation) ∧
      argument.stepRule? .supplyConditionalCalculation =
        some ([], .conditionalCalculation) ∧
      argument.stepRule? .supplyConcretePairCalculation =
        some ([], .concretePairCalculation) ∧
      argument.stepRule? .statePredictionPrinciple =
        some ([], .predictionPrinciple) ∧
      argument.stepRule? .stateNonDisturbancePrinciple =
        some ([], .nonDisturbancePrinciple) ∧
      argument.stepRule? .stateSameRealityTransferPrinciple =
        some ([], .sameRealityTransferPrinciple) ∧
      argument.stepRule? .supplyObstructionCalculation =
        some ([], .obstructionCalculation) ∧
      argument.stepRule? .supplyDependenceCalculation =
        some ([], .dependenceCalculation) := by
  native_decide

theorem early_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveAlternative =
        some ([.singleSystemCalculation,
          .singleSystemObstructionCalculation], .alternativeResult) ∧
      argument.stepRule? .deriveRemoteCorrelations =
        some ([.conditionalCalculation, .concretePairCalculation],
          .remoteCorrelationCalculation) ∧
      argument.stepRule? .realizeSharedPrediction =
        some ([.separatedSetup, .remoteCorrelationCalculation,
          .predictionPrinciple, .nonDisturbancePrinciple],
          .sharedPredictionResult) ∧
      argument.stepRule? .deriveCommonRemoteReality =
        some ([.conditionalCalculation, .sameRealityTransferPrinciple],
          .commonRealityBridge) := by
  native_decide

theorem late_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveIncompleteness =
        some ([.realityCriterion, .separatedSetup,
          .conditionalCalculation, .concretePairCalculation,
          .predictionPrinciple, .nonDisturbancePrinciple,
          .commonRealityBridge, .obstructionCalculation],
          .incompletenessResult) ∧
      argument.stepRule? .deriveDistantChoiceDependence =
        some ([.sharedPredictionResult, .simultaneousRestriction,
          .dependenceCalculation], .dependenceResult) ∧
      argument.stepRule? .rejectObjection =
        some ([.dependenceResult, .realityIndependence],
          .objectionResult) ∧
      argument.stepRule? .retainNoTheorySupplied =
        some ([.theoryAssessment], .noTheorySupplied) ∧
      argument.stepRule? .retainTheoryExpectation =
        some ([.theoryAssessment], .theoryExpected) := by
  native_decide

theorem result_steps_apply_exact_semantic_inputs :
    (argument.stepRule? .deriveAlternative =
        some ([.singleSystemCalculation,
          .singleSystemObstructionCalculation], .alternativeResult) ∧
      argument.stepRule? .deriveRemoteCorrelations =
        some ([.conditionalCalculation, .concretePairCalculation],
          .remoteCorrelationCalculation) ∧
      argument.stepRule? .realizeSharedPrediction =
        some ([.separatedSetup, .remoteCorrelationCalculation,
          .predictionPrinciple, .nonDisturbancePrinciple],
          .sharedPredictionResult) ∧
      argument.stepRule? .deriveCommonRemoteReality =
        some ([.conditionalCalculation, .sameRealityTransferPrinciple],
          .commonRealityBridge)) ∧
      (argument.stepRule? .deriveIncompleteness =
          some ([.realityCriterion, .separatedSetup,
            .conditionalCalculation, .concretePairCalculation,
            .predictionPrinciple, .nonDisturbancePrinciple,
            .commonRealityBridge, .obstructionCalculation],
            .incompletenessResult) ∧
        argument.stepRule? .deriveDistantChoiceDependence =
          some ([.sharedPredictionResult, .simultaneousRestriction,
            .dependenceCalculation], .dependenceResult) ∧
        argument.stepRule? .rejectObjection =
          some ([.dependenceResult, .realityIndependence],
            .objectionResult) ∧
        argument.stepRule? .retainNoTheorySupplied =
          some ([.theoryAssessment], .noTheorySupplied) ∧
        argument.stepRule? .retainTheoryExpectation =
          some ([.theoryAssessment], .theoryExpected)) :=
  ⟨early_result_steps_apply_selected_inputs_and_contracts,
    late_result_steps_apply_selected_inputs_and_contracts⟩

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.stepRule? .deriveRemoteCorrelations =
        some ([.conditionalCalculation, .concretePairCalculation],
          .remoteCorrelationCalculation) ∧
      argument.stepRule? .realizeSharedPrediction =
        some ([.separatedSetup, .remoteCorrelationCalculation,
          .predictionPrinciple, .nonDisturbancePrinciple],
          .sharedPredictionResult) ∧
      argument.stepRule? .deriveCommonRemoteReality =
        some ([.conditionalCalculation, .sameRealityTransferPrinciple],
          .commonRealityBridge) ∧
      argument.stepRule? .deriveIncompleteness =
        some ([.realityCriterion, .separatedSetup,
          .conditionalCalculation, .concretePairCalculation,
          .predictionPrinciple, .nonDisturbancePrinciple,
          .commonRealityBridge, .obstructionCalculation],
          .incompletenessResult) ∧
      argument.stepRule? .deriveDistantChoiceDependence =
        some ([.sharedPredictionResult, .simultaneousRestriction,
          .dependenceCalculation], .dependenceResult) := by
  native_decide

theorem incompleteness_route_uses_explicit_obstruction_step :
    argument.ClaimReliesOnStep
      .incompletenessResult .deriveIncompleteness := by
  decide

theorem single_system_alternative_requires_representation_obstruction :
    argument.stepRule? .deriveAlternative =
      some
        ([.singleSystemCalculation, .singleSystemObstructionCalculation],
          .alternativeResult) := by
  rfl

theorem incompleteness_step_requires_common_remote_reality_bridge :
    argument.stepRule? .deriveIncompleteness =
      some
        ([.realityCriterion, .separatedSetup,
          .conditionalCalculation, .concretePairCalculation,
          .predictionPrinciple, .nonDisturbancePrinciple,
          .commonRealityBridge, .obstructionCalculation],
          .incompletenessResult) := by
  rfl

theorem simultaneous_objection_reductio_is_route_local :
    routedArgument.reductioScopesAreRouteLocal = true := by
  native_decide

theorem simultaneous_objection_is_discharged_from_route_output :
    argument.ClaimIndependentOfJustification
      .objectionResult .reductioHypothesis := by
  native_decide

theorem alternative_theory_construction_retains_open_status :
    argument.ClaimReliesOnJustification
      .noTheorySupplied .openObligation := by
  decide

theorem alternative_theory_belief_retains_expectation_status :
    argument.ClaimReliesOnJustification
      .theoryExpected .authorExpectation := by
  decide

end PhysicsLogic.Papers.EPR1935
