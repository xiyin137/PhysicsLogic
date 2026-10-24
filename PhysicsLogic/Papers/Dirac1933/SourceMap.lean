import PhysicsLogic.Logic.Route

/-!
# Source Map for Dirac 1933

This auxiliary graph records the order, provenance, and epistemic status of
Dirac's original argument. The semantic propositions and proofs live in
`Dirac1933.lean` and `Coverage.lean`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Dirac1933

open PhysicsLogic.Logic

inductive Atom where
  | contactSetup
  | contactCalculation
  | contactAnalogyBridge
  | contactAnalogy
  | actionPhaseSetup
  | actionPhaseCalculation
  | actionPhaseCorrespondence
  | compositionSetup
  | compositionCalculation
  | transformationComposition
  | finiteSmallClassicalSetup
  | finiteSmallStationaryCalculation
  | finiteSmallApproximationBridge
  | finiteSmallClassicalApproximation
  | classicalLimitSetup
  | stationaryPhaseCalculation
  | stationaryActionBridge
  | classicalActionLimit
  | fieldSetup
  | fieldCalculation
  | fieldGeneralization
  | probabilitySetup
  | probabilityCalculation
  | probabilityBridge
  | probabilityInterpretations
  | completeResult
deriving DecidableEq, Repr

inductive ClaimId where
  | contactSetup
  | contactCalculation
  | contactBridge
  | contactResult
  | actionSetup
  | actionCalculation
  | actionResult
  | compositionSetup
  | compositionCalculation
  | compositionResult
  | finiteSmallClassicalSetup
  | finiteSmallClassicalCalculation
  | finiteSmallClassicalBridge
  | finiteSmallClassicalResult
  | classicalSetup
  | stationaryCalculation
  | stationaryBridge
  | classicalResult
  | fieldSetup
  | fieldCalculation
  | fieldResult
  | probabilitySetup
  | probabilityCalculation
  | probabilityBridge
  | probabilityResult
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateContactSetup
  | supplyContactCalculation
  | supplyContactBridge
  | deriveContactAnalogy
  | stateActionSetup
  | supplyActionCalculation
  | deriveActionPhase
  | stateCompositionSetup
  | supplyCompositionCalculation
  | deriveComposition
  | stateFiniteSmallClassicalSetup
  | supplyFiniteSmallClassicalCalculation
  | supplyFiniteSmallClassicalBridge
  | deriveFiniteSmallClassicalResult
  | stateClassicalSetup
  | supplyStationaryCalculation
  | supplyStationaryBridge
  | deriveClassicalLimit
  | stateFieldSetup
  | supplyFieldCalculation
  | deriveFieldGeneralization
  | stateProbabilitySetup
  | supplyProbabilityCalculation
  | supplyProbabilityBridge
  | deriveProbabilityInterpretations
  | combineCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | contactTransformation
  | actionPhase
  | transformationComposition
  | finiteSmallClassicalApproximation
  | classicalLimit
  | fieldGeneralization
  | probabilityInterpretation
  | completeAssessment
deriving DecidableEq, Repr

inductive RouteKind where
  | orderedTransformationFunctionAnalogy
  | finiteAndInfinitesimalActionPhase
  | intermediateConfigurationComposition
  | finiteSmallStationaryPhaseApproximation
  | stationaryPhaseClassicalLimit
  | boundaryFunctionalFieldExtension
  | conditionalAndRelativeProbabilityReading
  | scopedSynthesis
deriving DecidableEq, Repr

def originalPaper
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "P. A. M. Dirac, The Lagrangian in Quantum Mechanics, Physikalische Zeitschrift der Sowjetunion 3 (1933) 64-72"
    locator := "journal p. " ++ toString page ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .contactSetup .contactSetup .setupPremise
      [originalPaper 65
        "choose two diagonal coordinate representations connected by a transformation function"
        .normalizedStatement],
    paperClaim .contactCalculation .contactCalculation .intermediate
      [originalPaper 66
        "derive mixed representatives, impose well ordering, and retain equation (7) as the exact exponential phase of the contact generator"
        .reconstructedStep],
    paperClaim .contactBridge .contactAnalogyBridge .intermediate
      [originalPaper 67
        "use the phase and ordered momentum-derivative relations to identify U as the analogue of S"
        .normalizedStatement],
    paperClaim .contactResult .contactAnalogy .mainConclusion
      [originalPaper 67
        "identify the phase generator U as the quantum analogue of the classical contact function S"],

    paperClaim .actionSetup .actionPhaseSetup .setupPremise
      [originalPaper 67
        "specialize the contact transformation to endpoint dynamical variables and the time integral of the Lagrangian"
        .normalizedStatement],
    paperClaim .actionCalculation .actionPhaseCalculation .intermediate
      [originalPaper 68
        "retain equation (8) as an action interval integral with exponential phase and equation (9) as the infinitesimal endpoint-Lagrangian phase"
        .reconstructedStep],
    paperClaim .actionResult .actionPhaseCorrespondence .mainConclusion
      [originalPaper 68
        "take the transformation function as the quantum analogue of the action phase, with the infinitesimal Lagrangian form"],

    paperClaim .compositionSetup .compositionSetup .setupPremise
      [originalPaper 68
        "divide the finite interval into small sections and introduce intermediate configuration values"
        .normalizedStatement],
    paperClaim .compositionCalculation .compositionCalculation .intermediate
      [originalPaper 68
        "retain the selected binary instance of equation (11) as an integral over an intermediate coordinate"
        .reconstructedStep],
    paperClaim .compositionResult .transformationComposition .mainConclusion
      [originalPaper 70
        "interpret substitution of classical stationary intermediate values as the analogue of quantum integration over all intermediate values"],

    paperClaim .finiteSmallClassicalSetup .finiteSmallClassicalSetup
      .setupPremise
      [originalPaper 69
        "take Planck's constant extremely small while retaining the composed transformation-function integral"
        .normalizedStatement],
    paperClaim .finiteSmallClassicalCalculation
      .finiteSmallStationaryCalculation .intermediate
      [originalPaper 69
        "rapidly varying nonstationary phases are practically zero and stationary neighborhoods dominate"
        .reconstructedStep],
    paperClaim .finiteSmallClassicalBridge
      .finiteSmallApproximationBridge .intermediate
      [originalPaper 69
        "only the stationary neighborhood is important for extremely small h"
        .normalizedStatement],
    paperClaim .finiteSmallClassicalResult
      .finiteSmallClassicalApproximation .mainConclusion
      [originalPaper 69
        "finite-small-h stationary phase approximately selects stationary configurations"
        .normalizedStatement],
    paperClaim .classicalSetup .classicalLimitSetup .setupPremise
      [originalPaper 70
        "make h tend to zero before passing to the classical importance statement"
        .normalizedStatement],
    paperClaim .stationaryCalculation .stationaryPhaseCalculation .intermediate
      [originalPaper 70
        "in the zero limit, nonstationary configurations have zero importance and the selected composed action has zero intermediate derivative"
        .reconstructedStep],
    paperClaim .stationaryBridge .stationaryActionBridge .intermediate
      [originalPaper 69
        "identify the summed small-section phase with the classical action and its stationary intermediate values"
        .normalizedStatement],
    paperClaim .classicalResult .classicalActionLimit .mainConclusion
      [originalPaper 70
        "recover the classical action principle after making h tend to zero"],

    paperClaim .fieldSetup .fieldSetup .setupPremise
      [originalPaper 70
        "replace particle coordinates by fields and integrate a Lagrangian density over a four-dimensional region"
        .normalizedStatement],
    paperClaim .fieldCalculation .fieldCalculation .intermediate
      [originalPaper 71
        "construct the expected boundary functional, retain that it is not generally a transformation function, and compose two regions through integration over common-boundary data"
        .reconstructedStep],
    paperClaim .fieldResult .fieldGeneralization .mainConclusion
      [originalPaper 72
        "obtain an expected field-region quantum analogue of the action principle by repeated boundary composition"
        .normalizedStatement],

    paperClaim .probabilitySetup .probabilitySetup .setupPremise
      [originalPaper 72
        "select initial and later coordinate observations together with the generalized boundary functional"
        .normalizedStatement],
    paperClaim .probabilityCalculation .probabilityCalculation .intermediate
      [originalPaper 72
        "take squared moduli of the transformation function and generalized transformation function"],
    paperClaim .probabilityBridge .probabilityBridge .intermediate
      [originalPaper 72
        "guard the generalized conditional reading by separated spacelike boundary surfaces while keeping the relative-a-priori reading general"
        .normalizedStatement],
    paperClaim .probabilityResult .probabilityInterpretations .mainConclusion
      [originalPaper 72
        "state ordinary and generalized probability interpretations while retaining boundary scope and the earlier-observation disturbance qualification"],

    paperClaim .completeResult .completeResult .mainConclusion
      [originalPaper 65 "contact-transformation analogy",
       originalPaper 68 "action-phase correspondence and composition",
       originalPaper 69 "stationary-phase classical limit",
       originalPaper 71 "field-region extension" .normalizedStatement,
       originalPaper 72 "probability interpretations"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateContactSetup, premises := [], conclusion := .contactSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyContactCalculation, premises := [],
      conclusion := .contactCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyContactBridge, premises := [],
      conclusion := .contactBridge, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveContactAnalogy,
      premises := [.contactSetup, .contactCalculation, .contactBridge],
      conclusion := .contactResult, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateActionSetup, premises := [],
      conclusion := .actionSetup, inference := .transport,
      justification := .physicalPrinciple },
    { id := .supplyActionCalculation,
      premises := [],
      conclusion := .actionCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveActionPhase,
      premises := [.contactResult, .actionSetup, .actionCalculation],
      conclusion := .actionResult, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateCompositionSetup, premises := [],
      conclusion := .compositionSetup, inference := .reduction,
      justification := .definition },
    { id := .supplyCompositionCalculation,
      premises := [],
      conclusion := .compositionCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveComposition,
      premises := [.actionResult, .compositionSetup, .compositionCalculation],
      conclusion := .compositionResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateFiniteSmallClassicalSetup, premises := [],
      conclusion := .finiteSmallClassicalSetup, inference := .approximation,
      justification := .controlledApproximation },
    { id := .supplyFiniteSmallClassicalCalculation,
      premises := [],
      conclusion := .finiteSmallClassicalCalculation,
      inference := .approximation,
      justification := .controlledApproximation },
    { id := .supplyFiniteSmallClassicalBridge,
      premises := [],
      conclusion := .finiteSmallClassicalBridge,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveFiniteSmallClassicalResult,
      premises := [.compositionResult, .finiteSmallClassicalSetup,
        .finiteSmallClassicalCalculation, .finiteSmallClassicalBridge],
      conclusion := .finiteSmallClassicalResult,
      inference := .logicalComposition,
      justification := .controlledApproximation },

    { id := .stateClassicalSetup, premises := [],
      conclusion := .classicalSetup, inference := .approximation,
      justification := .controlledApproximation },
    { id := .supplyStationaryCalculation,
      premises := [],
      conclusion := .stationaryCalculation, inference := .approximation,
      justification := .controlledApproximation },
    { id := .supplyStationaryBridge,
      premises := [],
      conclusion := .stationaryBridge, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveClassicalLimit,
      premises := [.compositionResult, .classicalSetup, .stationaryCalculation,
        .stationaryBridge], conclusion := .classicalResult,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateFieldSetup, premises := [], conclusion := .fieldSetup,
      inference := .transport, justification := .physicalPrinciple },
    { id := .supplyFieldCalculation, premises := [],
      conclusion := .fieldCalculation, inference := .logicalComposition,
      justification := .authorExpectation },
    { id := .deriveFieldGeneralization,
      premises := [.fieldSetup, .fieldCalculation],
      conclusion := .fieldResult, inference := .logicalComposition,
      justification := .authorExpectation },

    { id := .stateProbabilitySetup, premises := [],
      conclusion := .probabilitySetup, inference := .transport,
      justification := .physicalPrinciple },
    { id := .supplyProbabilityCalculation,
      premises := [],
      conclusion := .probabilityCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .supplyProbabilityBridge,
      premises := [],
      conclusion := .probabilityBridge, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveProbabilityInterpretations,
      premises := [.contactResult, .fieldResult, .probabilitySetup,
        .probabilityCalculation,
        .probabilityBridge], conclusion := .probabilityResult,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .combineCompleteResult,
      premises := [.contactResult, .actionResult, .compositionResult,
        .finiteSmallClassicalResult, .classicalResult, .fieldResult,
        .probabilityResult],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .paperDerivation }
  ]

def stepSources : StepId -> List SourceRef
  | .stateContactSetup => [originalPaper 65 "two coordinate representations"]
  | .supplyContactCalculation => [originalPaper 66 "equations (2)-(7)"]
  | .supplyContactBridge =>
      [originalPaper 67 "phase and momentum derivatives identify U with S"]
  | .deriveContactAnalogy => [originalPaper 67 "U as analogue of S"]
  | .stateActionSetup => [originalPaper 67 "endpoint contact transformation"]
  | .supplyActionCalculation => [originalPaper 68 "equations (8)-(9)"]
  | .deriveActionPhase => [originalPaper 68 "natural action-phase extension"]
  | .stateCompositionSetup => [originalPaper 68 "subdivision into time sections"]
  | .supplyCompositionCalculation => [originalPaper 68 "equation (11)"]
  | .deriveComposition => [originalPaper 70 "integration and stationary substitution comparison"]
  | .stateFiniteSmallClassicalSetup =>
      [originalPaper 69 "extremely small h regime"]
  | .supplyFiniteSmallClassicalCalculation =>
      [originalPaper 69 "rapid phase near-cancellation"]
  | .supplyFiniteSmallClassicalBridge =>
      [originalPaper 69 "stationary neighborhoods dominate"]
  | .deriveFiniteSmallClassicalResult =>
      [originalPaper 69 "finite-small-h stationary approximation"]
  | .stateClassicalSetup => [originalPaper 70 "make h tend to zero"]
  | .supplyStationaryCalculation =>
      [originalPaper 70 "zero-limit stationary selection"]
  | .supplyStationaryBridge =>
      [originalPaper 69 "summed action is stationary"]
  | .deriveClassicalLimit => [originalPaper 70 "classical action principle"]
  | .stateFieldSetup => [originalPaper 70 "field coordinates and Lagrangian density"]
  | .supplyFieldCalculation => [originalPaper 71 "generalized transformation function composition"]
  | .deriveFieldGeneralization => [originalPaper 72 "field action-principle analogue"]
  | .stateProbabilitySetup => [originalPaper 72 "coordinate observations"]
  | .supplyProbabilityCalculation => [originalPaper 72 "squared modulus"]
  | .supplyProbabilityBridge => [originalPaper 72 "two probability readings"]
  | .deriveProbabilityInterpretations => [originalPaper 72 "qualified probability conclusions"]
  | .combineCompleteResult => [originalPaper 64 "paper program", originalPaper 72 "closing interpretations"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "The Lagrangian in Quantum Mechanics (1933)"
    sources := [originalPaper 64 "complete original paper, pp. 64-72"]
    claims := claims
    steps := steps
    mainConclusion := .completeResult }

def contactRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .contactTransformation,
    kind := .orderedTransformationFunctionAnalogy,
    dependsOn := [],
    steps := [.stateContactSetup, .supplyContactCalculation,
      .supplyContactBridge,
      .deriveContactAnalogy], outputs := [.contactResult] }

def actionRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .actionPhase, kind := .finiteAndInfinitesimalActionPhase,
    dependsOn := [.contactTransformation],
    steps := [.stateActionSetup, .supplyActionCalculation,
      .deriveActionPhase], outputs := [.actionResult] }

def compositionRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .transformationComposition,
    kind := .intermediateConfigurationComposition,
    dependsOn := [.actionPhase],
    steps := [.stateCompositionSetup, .supplyCompositionCalculation,
      .deriveComposition], outputs := [.compositionResult] }

def finiteSmallClassicalRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .finiteSmallClassicalApproximation,
    kind := .finiteSmallStationaryPhaseApproximation,
    dependsOn := [.transformationComposition],
    steps := [.stateFiniteSmallClassicalSetup,
      .supplyFiniteSmallClassicalCalculation,
      .supplyFiniteSmallClassicalBridge,
      .deriveFiniteSmallClassicalResult],
    outputs := [.finiteSmallClassicalResult] }

def classicalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .classicalLimit, kind := .stationaryPhaseClassicalLimit,
    dependsOn := [.transformationComposition],
    steps := [.stateClassicalSetup, .supplyStationaryCalculation,
      .supplyStationaryBridge, .deriveClassicalLimit],
    outputs := [.classicalResult] }

def fieldRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .fieldGeneralization, kind := .boundaryFunctionalFieldExtension,
    dependsOn := [],
    steps := [.stateFieldSetup, .supplyFieldCalculation,
      .deriveFieldGeneralization], outputs := [.fieldResult] }

def probabilityRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .probabilityInterpretation,
    kind := .conditionalAndRelativeProbabilityReading,
    dependsOn := [.contactTransformation, .fieldGeneralization],
    steps := [.stateProbabilitySetup, .supplyProbabilityCalculation,
      .supplyProbabilityBridge, .deriveProbabilityInterpretations],
    outputs := [.probabilityResult] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeAssessment, kind := .scopedSynthesis,
    dependsOn := [.contactTransformation, .actionPhase,
      .transformationComposition, .finiteSmallClassicalApproximation,
      .classicalLimit, .fieldGeneralization, .probabilityInterpretation],
    steps := [.combineCompleteResult], outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [contactRoute, actionRoute, compositionRoute, finiteSmallClassicalRoute,
    classicalRoute, fieldRoute, probabilityRoute, completeRoute]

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
    contactRoute.dependsOn = [] ∧
      actionRoute.dependsOn = [.contactTransformation] ∧
      compositionRoute.dependsOn = [.actionPhase] ∧
      finiteSmallClassicalRoute.dependsOn =
        [.transformationComposition] ∧
      classicalRoute.dependsOn = [.transformationComposition] ∧
      fieldRoute.dependsOn = [] ∧
      probabilityRoute.dependsOn =
        [.contactTransformation, .fieldGeneralization] ∧
      completeRoute.dependsOn =
        [.contactTransformation, .actionPhase, .transformationComposition,
          .finiteSmallClassicalApproximation, .classicalLimit,
          .fieldGeneralization, .probabilityInterpretation] := by
  native_decide

theorem downstream_setups_are_local_to_their_routes :
    argument.stepRule? .stateActionSetup =
        some ([], .actionSetup) ∧
      argument.stepRule? .stateCompositionSetup =
        some ([], .compositionSetup) ∧
      argument.stepRule? .stateFiniteSmallClassicalSetup =
        some ([], .finiteSmallClassicalSetup) ∧
      argument.stepRule? .stateClassicalSetup =
        some ([], .classicalSetup) ∧
      argument.stepRule? .stateProbabilitySetup =
        some ([], .probabilitySetup) := by
  native_decide

theorem contact_action_composition_and_finite_small_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyContactCalculation =
        some ([], .contactCalculation) ∧
      argument.stepRule? .supplyContactBridge =
        some ([], .contactBridge) ∧
      argument.stepRule? .supplyActionCalculation =
        some ([], .actionCalculation) ∧
      argument.stepRule? .supplyCompositionCalculation =
        some ([], .compositionCalculation) ∧
      argument.stepRule? .supplyFiniteSmallClassicalCalculation =
        some ([], .finiteSmallClassicalCalculation) ∧
      argument.stepRule? .supplyFiniteSmallClassicalBridge =
        some ([], .finiteSmallClassicalBridge) := by
  native_decide

theorem classical_field_and_probability_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyStationaryCalculation =
        some ([], .stationaryCalculation) ∧
      argument.stepRule? .supplyStationaryBridge =
        some ([], .stationaryBridge) ∧
      argument.stepRule? .supplyFieldCalculation =
        some ([], .fieldCalculation) ∧
      argument.stepRule? .supplyProbabilityCalculation =
        some ([], .probabilityCalculation) ∧
      argument.stepRule? .supplyProbabilityBridge =
        some ([], .probabilityBridge) := by
  native_decide

theorem early_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveContactAnalogy =
        some
          ([.contactSetup, .contactCalculation, .contactBridge],
            .contactResult) ∧
      argument.stepRule? .deriveActionPhase =
        some
          ([.contactResult, .actionSetup, .actionCalculation],
            .actionResult) ∧
      argument.stepRule? .deriveComposition =
        some
          ([.actionResult, .compositionSetup, .compositionCalculation],
            .compositionResult) ∧
      argument.stepRule? .deriveFiniteSmallClassicalResult =
        some
          ([.compositionResult, .finiteSmallClassicalSetup,
            .finiteSmallClassicalCalculation, .finiteSmallClassicalBridge],
            .finiteSmallClassicalResult) := by
  native_decide

theorem late_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveClassicalLimit =
        some
          ([.compositionResult, .classicalSetup, .stationaryCalculation,
            .stationaryBridge],
            .classicalResult) ∧
      argument.stepRule? .deriveFieldGeneralization =
        some ([.fieldSetup, .fieldCalculation], .fieldResult) ∧
      argument.stepRule? .deriveProbabilityInterpretations =
        some
          ([.contactResult, .fieldResult, .probabilitySetup,
            .probabilityCalculation, .probabilityBridge],
            .probabilityResult) ∧
      argument.stepRule? .combineCompleteResult =
        some
          ([.contactResult, .actionResult, .compositionResult,
            .finiteSmallClassicalResult, .classicalResult, .fieldResult,
            .probabilityResult],
            .completeResult) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .actionResult .deriveContactAnalogy ∧
      argument.ClaimReliesOnStep
        .compositionResult .deriveActionPhase ∧
      argument.ClaimReliesOnStep
        .finiteSmallClassicalResult .deriveComposition ∧
      argument.ClaimReliesOnStep
        .classicalResult .deriveComposition ∧
      argument.ClaimReliesOnStep
        .probabilityResult .deriveContactAnalogy ∧
      argument.ClaimReliesOnStep
        .probabilityResult .deriveFieldGeneralization ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveContactAnalogy ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveActionPhase ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveComposition ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveFiniteSmallClassicalResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveClassicalLimit ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveFieldGeneralization ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveProbabilityInterpretations := by
  native_decide

theorem finite_small_approximation_and_zero_limit_remain_distinct :
    argument.stepRule? .deriveFiniteSmallClassicalResult =
        some ([.compositionResult, .finiteSmallClassicalSetup,
          .finiteSmallClassicalCalculation, .finiteSmallClassicalBridge],
          .finiteSmallClassicalResult) ∧
      argument.stepRule? .deriveClassicalLimit =
        some ([.compositionResult, .classicalSetup,
          .stationaryCalculation, .stationaryBridge], .classicalResult) ∧
      argument.ClaimIndependentOfStep
        .finiteSmallClassicalResult .stateClassicalSetup ∧
      argument.ClaimIndependentOfStep
        .classicalResult .deriveFiniteSmallClassicalResult := by
  native_decide

theorem finite_small_result_retains_controlled_and_interpretive_inputs :
    argument.ClaimReliesOnJustification
        .finiteSmallClassicalResult .controlledApproximation ∧
      argument.ClaimReliesOnJustification
        .finiteSmallClassicalResult .interpretiveInference := by
  decide

theorem classical_limit_retains_controlled_and_interpretive_inputs :
    argument.ClaimReliesOnJustification
        .classicalResult .controlledApproximation ∧
      argument.ClaimReliesOnJustification
        .classicalResult .interpretiveInference := by
  decide

theorem field_generalization_retains_author_expectation :
    argument.ClaimReliesOnJustification
      .fieldResult .authorExpectation := by
  decide

theorem probability_result_retains_interpretive_bridge :
    argument.ClaimReliesOnJustification
      .probabilityResult .interpretiveInference := by
  decide

theorem complete_result_retains_approximate_expected_and_interpretive_status :
    argument.ClaimReliesOnJustification
        .completeResult .controlledApproximation ∧
      argument.ClaimReliesOnJustification
          .completeResult .authorExpectation ∧
        argument.ClaimReliesOnJustification
          .completeResult .interpretiveInference := by
  decide

end PhysicsLogic.Papers.Dirac1933
