import PhysicsLogic.Logic.Route

/-!
# Rocek-Verlinde 1991 Source Map

Auxiliary provenance and route order for *Duality, Quotients, and Currents*.
The physical semantics live in `PhysicsLogic.Papers.RocekVerlinde1991`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.RocekVerlinde1991

open PhysicsLogic.Logic

inductive Atom where
  | bosonicSetup
  | bosonicCalculation
  | parentConstruction
  | originalReduction
  | dualReduction
  | bosonicResult
  | oneLoopLocalSetup
  | oneLoopSetup
  | jacobianCalculation
  | oneLoopResult
  | globalLocalSetup
  | globalSetup
  | holonomyCalculation
  | globalEquivalence
  | globalResult
  | quotientLocalSetup
  | quotientSetup
  | quotientCalculation
  | quotientExplanationMechanism
  | quotientResult
  | quotientExplanationTransfer
  | modeLocalSetup
  | modeSetup
  | modeCalculation
  | modeResult
  | n2Setup
  | n2Calculation
  | n2Result
  | completePaperResult
deriving DecidableEq, Repr

inductive ClaimId where
  | bosonicSetup
  | bosonicCalculation
  | parentConstruction
  | originalReduction
  | dualReduction
  | bosonicResult
  | oneLoopLocalSetup
  | oneLoopSetup
  | jacobianCalculation
  | oneLoopResult
  | globalLocalSetup
  | globalSetup
  | holonomyCalculation
  | globalEquivalence
  | globalResult
  | quotientLocalSetup
  | quotientSetup
  | quotientCalculation
  | quotientExplanationMechanism
  | quotientResult
  | quotientExplanationTransfer
  | modeLocalSetup
  | modeSetup
  | modeCalculation
  | modeResult
  | n2Setup
  | n2Calculation
  | n2Result
  | completePaperResult
deriving DecidableEq, Repr

inductive StepId where
  | stateBosonicSetup
  | supplyBosonicCalculation
  | buildParentAction
  | recoverOriginal
  | produceDual
  | deriveBosonicResult
  | stateOneLoopLocalSetup
  | deriveOneLoopSetup
  | calculateJacobian
  | deriveOneLoopResult
  | stateGlobalLocalSetup
  | deriveGlobalSetup
  | calculateHolonomyRemoval
  | establishGlobalEquivalence
  | deriveGlobalResult
  | stateQuotientLocalSetup
  | deriveQuotientSetup
  | calculateQuotients
  | deriveQuotientExplanationMechanism
  | deriveQuotientResult
  | deriveQuotientExplanationTransfer
  | stateModeLocalSetup
  | deriveModeSetup
  | calculateModeMap
  | deriveModeResult
  | stateN2Setup
  | calculateN2Dual
  | deriveN2Result
  | assembleCompletePaper
deriving DecidableEq, Repr

inductive RouteId where
  | bosonicDualReduction
  | oneLoopCorrection
  | compactGlobalEquivalence
  | quotientConstruction
  | modeAndSingularity
  | n2Duality
  | completePaper
deriving DecidableEq, Repr

inductive RouteKind where
  | firstOrderParentReduction
  | oneLoopDilatonCorrection
  | compactHolonomyCompletion
  | chiralCurrentQuotients
  | modeAndSingularityInterpretation
  | supersymmetricLegendreDuality
  | completeAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "M. Rocek and E. Verlinde, Duality, Quotients, and Currents, hep-th/9110053v1 (1991)"
    locator := locator, relation := relation }

def paperPages
    (pages description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper ("v1 PDF pp. " ++ pages ++ ": " ++ description) relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (source : SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := [source] }

def paperStep
    (id : StepId) (premises : List ClaimId) (conclusion : ClaimId)
    (inference : InferenceKind) (justification : JustificationStatus)
    (source : SourceRef) : ArgumentStep StepId ClaimId :=
  { id := id, premises := premises, conclusion := conclusion,
    inference := inference, justification := justification,
    sources := [source] }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .bosonicSetup .bosonicSetup .setupPremise
      (paperPages "2-3, sections 1-2"
        "sigma model, invariant isometry, and adapted coordinates"),
    paperClaim .bosonicCalculation .bosonicCalculation .setupPremise
      (paperPages "3-4, equations (2.5)-(2.8)"
        "multiplier and gauge-field elimination calculation, including equation (2.7)'s five metric and torsion-potential component families"
        .reconstructedStep),
    paperClaim .parentConstruction .parentConstruction .intermediate
      (paperPages "3, equation (2.5)"
        "gauged first-order action with flatness multiplier"),
    paperClaim .originalReduction .originalReduction .intermediate
      (paperPages "3, below equation (2.5)"
        "multiplier elimination recovers the original model"),
    paperClaim .dualReduction .dualReduction .intermediate
      (paperPages "3-4, equations (2.6)-(2.8)"
        "gauge-field elimination produces the inverse 00 metric rule and the four spectator-indexed metric and torsion-potential rules"
        .reconstructedStep),
    paperClaim .bosonicResult .bosonicResult .mainConclusion
      (paperPages "3-4, section 2"
        "one parent action has original and dual reductions"),
    paperClaim .oneLoopLocalSetup .oneLoopLocalSetup .setupPremise
      (paperPages "4, section 2" "quantum gauge-field integration"),
    paperClaim .oneLoopSetup .oneLoopSetup .intermediate
      (paperPages "4, section 2"
        "combine the checked bosonic reduction with one-loop validity"
        .reconstructedStep),
    paperClaim .jacobianCalculation .jacobianCalculation .intermediate
      (paperPages "4, equation (2.8)"
        "Jacobian induces the one-loop shift Phi dual equals Phi original plus ln g00"
        .reconstructedStep),
    paperClaim .oneLoopResult .oneLoopResult .mainConclusion
      (paperPages "4, section 2"
        "shifted dual preserves conformal invariance to one loop"),
    paperClaim .globalLocalSetup .globalLocalSetup .setupPremise
      (paperPages "4-5, section 2"
        "compact U(1), periodic coordinate, and noncontractible cycles"),
    paperClaim .globalSetup .globalSetup .intermediate
      (paperPages "4-5, section 2"
        "combine the checked bosonic reduction with compact global data"
        .reconstructedStep),
    paperClaim .holonomyCalculation .holonomyCalculation .intermediate
      (paperPages "4-5, equations (2.9)-(2.10)"
        "multiplier winding sum removes holonomy and quantized curvature"
        .reconstructedStep),
    paperClaim .globalEquivalence .globalEquivalence .intermediate
      (paperPages "5, section 2"
        "periodic multiplier closes global parent/original equivalence"),
    paperClaim .globalResult .globalResult .mainConclusion
      (paperPages "5, section 2"
        "periodic multiplier makes the parent action globally equivalent to the original compact model"),
    paperClaim .quotientLocalSetup .quotientLocalSetup .setupPremise
      (paperPages "6-7, section 3.2"
        "self-dual higher-dimensional model with chiral currents"),
    paperClaim .quotientSetup .quotientSetup .intermediate
      (paperPages "6-7, section 3.2"
        "combine checked compact completion with chiral-current data"
        .reconstructedStep),
    paperClaim .quotientCalculation .quotientCalculation .intermediate
      (paperPages "7-9, equations (3.10)-(3.18)"
        "vector and axial gauge-field elimination yields two quotients"
        .reconstructedStep),
    paperClaim .quotientExplanationMechanism
      .quotientExplanationMechanism .intermediate
      (paperPages "9, section 3.2"
        "left-coordinate sign reversal interchanges vector and axial gaugings, reverses left primary-field charges, and preserves correlation data"),
    paperClaim .quotientResult .quotientResult .mainConclusion
      (paperPages "9, section 3.2"
        "quotients realize dual CFTs with mapped primary fields"),
    paperClaim .quotientExplanationTransfer
      .quotientExplanationTransfer .mainConclusion
      (paperPages "9, section 3.2"
        "common quotient mechanism transfers the selected explanation across the dual descriptions"
        .reconstructedStep),
    paperClaim .modeLocalSetup .modeLocalSetup .setupPremise
      (paperPages "10, section 3.3"
        "fixed isometry point and momentum sector"),
    paperClaim .modeSetup .modeSetup .intermediate
      (paperPages "10, section 3.3"
        "combine checked quotient construction with fixed-point mode data"
        .reconstructedStep),
    paperClaim .modeCalculation .modeCalculation .intermediate
      (paperPages "10-11, section 3.3"
        "dual singularity and momentum-winding map" .reconstructedStep),
    paperClaim .modeResult .modeResult .mainConclusion
      (paperPages "10-11, section 3.3"
        "mapped momentum and winding correlations agree"),
    paperClaim .n2Setup .n2Setup .setupPremise
      (paperPages "12-15, sections 4.1-4.3"
        "N=2 chiral fields, gauge multiplet, and multiplier"),
    paperClaim .n2Calculation .n2Calculation .intermediate
      (paperPages "15, equations (4.15)-(4.17)"
        "opposite eliminations and Legendre transform" .reconstructedStep),
    paperClaim .n2Result .n2Result .mainConclusion
      (paperPages "15-17, sections 4.3-4.4"
        "N=2 original and dual models are Legendre-related"),
    paperClaim .completePaperResult .completePaperResult .mainConclusion
      (paperPages "1-19" "complete ordered paper result" .reconstructedStep)
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    paperStep .stateBosonicSetup [] .bosonicSetup .introduce .definition
      (paperPages "2-3" "state invariant sigma-model setup"),
    paperStep .supplyBosonicCalculation [] .bosonicCalculation
      .computation .deferredCalculation
      (paperPages "3-4"
        "supply multiplier and gauge elimination contract with equation (2.7)'s five component families"
        .reconstructedStep),
    paperStep .buildParentAction [.bosonicSetup] .parentConstruction
      .computation .deferredCalculation
      (paperPages "3, equation (2.5)" "construct first-order action"),
    paperStep .recoverOriginal [.bosonicSetup, .bosonicCalculation]
      .originalReduction .reduction .deferredCalculation
      (paperPages "3" "integrate out multiplier"),
    paperStep .produceDual [.bosonicSetup, .bosonicCalculation]
      .dualReduction .reduction .deferredCalculation
      (paperPages "3-4"
        "integrate out gauge fields and retain the displayed dual metric and torsion-potential component rules"),
    paperStep .deriveBosonicResult
      [.bosonicSetup, .originalReduction, .dualReduction]
      .bosonicResult .logicalComposition .paperDerivation
      (paperPages "3-4" "derive common-parent dual reduction"),
    paperStep .stateOneLoopLocalSetup [] .oneLoopLocalSetup
      .introduce .controlledApproximation
      (paperPages "4" "select one-loop quantum regime"),
    paperStep .deriveOneLoopSetup
      [.bosonicResult, .oneLoopLocalSetup] .oneLoopSetup
      .logicalComposition .controlledApproximation
      (paperPages "4" "combine bosonic result with one-loop regime"
        .reconstructedStep),
    paperStep .calculateJacobian [] .jacobianCalculation
      .computation .deferredCalculation
      (paperPages "4"
        "calculate Jacobian and retain Phi dual equals Phi original plus ln g00"),
    paperStep .deriveOneLoopResult [.oneLoopSetup, .jacobianCalculation]
      .oneLoopResult .logicalComposition .paperDerivation
      (paperPages "4" "transfer one-loop conformal invariance"),
    paperStep .stateGlobalLocalSetup [] .globalLocalSetup
      .introduce .physicalPrinciple
      (paperPages "4-5" "state compact global data"),
    paperStep .deriveGlobalSetup
      [.bosonicResult, .globalLocalSetup] .globalSetup
      .logicalComposition .physicalPrinciple
      (paperPages "4-5" "combine bosonic result with compact data"
        .reconstructedStep),
    paperStep .calculateHolonomyRemoval [] .holonomyCalculation
      .computation .deferredCalculation
      (paperPages "4-5" "sum multiplier windings"),
    paperStep .establishGlobalEquivalence
      [.globalSetup, .holonomyCalculation] .globalEquivalence
      .logicalComposition .paperDerivation
      (paperPages "5" "remove global gauge sectors"),
    paperStep .deriveGlobalResult
      [.globalSetup, .holonomyCalculation, .globalEquivalence]
      .globalResult .logicalComposition .paperDerivation
      (paperPages "5" "complete global parent/original equivalence"),
    paperStep .stateQuotientLocalSetup [] .quotientLocalSetup
      .introduce .definition
      (paperPages "6-7" "state self-dual current setup"),
    paperStep .deriveQuotientSetup
      [.globalResult, .quotientLocalSetup] .quotientSetup
      .logicalComposition .definition
      (paperPages "6-7" "combine global result with quotient data"
        .reconstructedStep),
    paperStep .calculateQuotients [] .quotientCalculation
      .computation .deferredCalculation
      (paperPages "7-9" "calculate axial and vector quotients"),
    paperStep .deriveQuotientResult [.quotientSetup, .quotientCalculation]
      .quotientResult .logicalComposition .paperDerivation
      (paperPages "9" "derive quotient realization of dual pair"),
    paperStep .deriveQuotientExplanationMechanism
      [.quotientResult]
      .quotientExplanationMechanism .logicalComposition .paperDerivation
      (paperPages "9"
        "identify sign reversal, gauging interchange, charge map, and correlation invariance"),
    paperStep .deriveQuotientExplanationTransfer
      [.quotientExplanationMechanism, .quotientResult]
      .quotientExplanationTransfer .logicalComposition .paperDerivation
      (paperPages "9"
        "transfer the selected explanation through the common quotient mechanism"
        .reconstructedStep),
    paperStep .stateModeLocalSetup [] .modeLocalSetup
      .introduce .physicalPrinciple
      (paperPages "10" "select fixed point and momentum mode"),
    paperStep .deriveModeSetup
      [.quotientResult, .modeLocalSetup] .modeSetup
      .logicalComposition .physicalPrinciple
      (paperPages "10" "combine quotient result with local mode data"
        .reconstructedStep),
    paperStep .calculateModeMap [] .modeCalculation
      .computation .deferredCalculation
      (paperPages "10-11" "map singularity and winding mode"),
    paperStep .deriveModeResult [.modeSetup, .modeCalculation]
      .modeResult .logicalComposition .interpretiveInference
      (paperPages "10-11" "interpret mapped correlations"),
    paperStep .stateN2Setup [] .n2Setup .introduce .definition
      (paperPages "12-15" "state N=2 superspace setup"),
    paperStep .calculateN2Dual [] .n2Calculation
      .computation .deferredCalculation
      (paperPages "15" "perform multiplier and gauge eliminations"),
    paperStep .deriveN2Result [.n2Setup, .n2Calculation]
      .n2Result .logicalComposition .paperDerivation
      (paperPages "15-17" "derive Legendre-dual N=2 model"),
    paperStep .assembleCompletePaper
      [.bosonicResult, .oneLoopResult, .globalResult, .quotientResult,
        .quotientExplanationTransfer, .modeResult, .n2Result]
      .completePaperResult .logicalComposition .logicalRule
      (paperPages "1-19" "assemble distinct routes" .reconstructedStep)
  ]

def bosonicRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .bosonicDualReduction, kind := .firstOrderParentReduction,
    dependsOn := [],
    steps := [.stateBosonicSetup, .supplyBosonicCalculation,
      .buildParentAction, .recoverOriginal, .produceDual,
      .deriveBosonicResult],
    outputs := [.bosonicResult] }

def oneLoopRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .oneLoopCorrection, kind := .oneLoopDilatonCorrection,
    dependsOn := [.bosonicDualReduction],
    steps := [.stateOneLoopLocalSetup, .deriveOneLoopSetup,
      .calculateJacobian, .deriveOneLoopResult],
    outputs := [.oneLoopResult] }

def globalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .compactGlobalEquivalence, kind := .compactHolonomyCompletion,
    dependsOn := [.bosonicDualReduction],
    steps := [.stateGlobalLocalSetup, .deriveGlobalSetup,
      .calculateHolonomyRemoval, .establishGlobalEquivalence,
      .deriveGlobalResult],
    outputs := [.globalResult] }

def quotientRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .quotientConstruction, kind := .chiralCurrentQuotients,
    dependsOn := [.compactGlobalEquivalence],
    steps := [.stateQuotientLocalSetup, .deriveQuotientSetup,
      .calculateQuotients, .deriveQuotientResult,
      .deriveQuotientExplanationMechanism,
      .deriveQuotientExplanationTransfer],
    outputs := [.quotientResult, .quotientExplanationTransfer] }

def modeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .modeAndSingularity, kind := .modeAndSingularityInterpretation,
    dependsOn := [.quotientConstruction],
    steps := [.stateModeLocalSetup, .deriveModeSetup,
      .calculateModeMap, .deriveModeResult],
    outputs := [.modeResult] }

def n2Route : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .n2Duality, kind := .supersymmetricLegendreDuality,
    dependsOn := [],
    steps := [.stateN2Setup, .calculateN2Dual, .deriveN2Result],
    outputs := [.n2Result] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completePaper, kind := .completeAssessment,
    dependsOn := [.bosonicDualReduction, .oneLoopCorrection,
      .compactGlobalEquivalence, .quotientConstruction,
      .modeAndSingularity, .n2Duality],
    steps := [.assembleCompletePaper], outputs := [.completePaperResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [bosonicRoute, oneLoopRoute, globalRoute, quotientRoute, modeRoute,
    n2Route, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Rocek-Verlinde 1991: Duality, Quotients, and Currents",
    sources := [paperPages "1-19" "original author v1"],
    claims := claims, steps := rawSteps,
    mainConclusion := .completePaperResult }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by decide

theorem argument_auditable : argument.auditable = true := by decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by decide

theorem routes_have_exact_predecessor_graph :
    bosonicRoute.dependsOn = [] ∧
      oneLoopRoute.dependsOn = [.bosonicDualReduction] ∧
      globalRoute.dependsOn = [.bosonicDualReduction] ∧
      quotientRoute.dependsOn = [.compactGlobalEquivalence] ∧
      modeRoute.dependsOn = [.quotientConstruction] ∧
      n2Route.dependsOn = [] ∧
      completeRoute.dependsOn =
        [.bosonicDualReduction, .oneLoopCorrection,
          .compactGlobalEquivalence, .quotientConstruction,
          .modeAndSingularity, .n2Duality] := by
  native_decide

theorem root_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateBosonicSetup =
        some ([], .bosonicSetup) ∧
      argument.stepRule? .supplyBosonicCalculation =
        some ([], .bosonicCalculation) ∧
      argument.stepRule? .stateN2Setup =
        some ([], .n2Setup) ∧
      argument.stepRule? .calculateN2Dual =
        some ([], .n2Calculation) := by
  native_decide

theorem downstream_local_setups_and_calculations_are_independent_hypotheses :
    argument.stepRule? .stateOneLoopLocalSetup =
        some ([], .oneLoopLocalSetup) ∧
      argument.stepRule? .calculateJacobian =
        some ([], .jacobianCalculation) ∧
      argument.stepRule? .stateGlobalLocalSetup =
        some ([], .globalLocalSetup) ∧
      argument.stepRule? .calculateHolonomyRemoval =
        some ([], .holonomyCalculation) ∧
      argument.stepRule? .stateQuotientLocalSetup =
        some ([], .quotientLocalSetup) ∧
      argument.stepRule? .calculateQuotients =
        some ([], .quotientCalculation) ∧
      argument.stepRule? .stateModeLocalSetup =
        some ([], .modeLocalSetup) ∧
      argument.stepRule? .calculateModeMap =
        some ([], .modeCalculation) := by
  native_decide

theorem early_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .buildParentAction =
        some ([.bosonicSetup], .parentConstruction) ∧
      argument.stepRule? .recoverOriginal =
        some ([.bosonicSetup, .bosonicCalculation], .originalReduction) ∧
      argument.stepRule? .produceDual =
        some ([.bosonicSetup, .bosonicCalculation], .dualReduction) ∧
      argument.stepRule? .deriveBosonicResult =
        some ([.bosonicSetup, .originalReduction, .dualReduction],
          .bosonicResult) ∧
      argument.stepRule? .deriveOneLoopSetup =
        some ([.bosonicResult, .oneLoopLocalSetup], .oneLoopSetup) ∧
      argument.stepRule? .deriveOneLoopResult =
        some ([.oneLoopSetup, .jacobianCalculation], .oneLoopResult) ∧
      argument.stepRule? .deriveGlobalSetup =
        some ([.bosonicResult, .globalLocalSetup], .globalSetup) ∧
      argument.stepRule? .establishGlobalEquivalence =
        some ([.globalSetup, .holonomyCalculation], .globalEquivalence) ∧
      argument.stepRule? .deriveGlobalResult =
        some ([.globalSetup, .holonomyCalculation, .globalEquivalence],
          .globalResult) := by
  native_decide

theorem late_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveQuotientSetup =
        some ([.globalResult, .quotientLocalSetup], .quotientSetup) ∧
      argument.stepRule? .deriveQuotientResult =
        some ([.quotientSetup, .quotientCalculation], .quotientResult) ∧
      argument.stepRule? .deriveQuotientExplanationMechanism =
        some ([.quotientResult], .quotientExplanationMechanism) ∧
      argument.stepRule? .deriveQuotientExplanationTransfer =
        some ([.quotientExplanationMechanism, .quotientResult],
          .quotientExplanationTransfer) ∧
      argument.stepRule? .deriveModeSetup =
        some ([.quotientResult, .modeLocalSetup], .modeSetup) ∧
      argument.stepRule? .deriveModeResult =
        some ([.modeSetup, .modeCalculation], .modeResult) ∧
      argument.stepRule? .deriveN2Result =
        some ([.n2Setup, .n2Calculation], .n2Result) ∧
      argument.stepRule? .assembleCompletePaper =
        some ([.bosonicResult, .oneLoopResult, .globalResult,
          .quotientResult, .quotientExplanationTransfer, .modeResult,
          .n2Result], .completePaperResult) := by
  native_decide

theorem one_loop_result_retains_controlled_approximation :
    argument.ClaimReliesOnJustification
      .oneLoopResult .controlledApproximation := by
  decide

theorem mode_result_retains_interpretive_status :
    argument.ClaimReliesOnJustification
      .modeResult .interpretiveInference := by
  decide

end PhysicsLogic.Papers.RocekVerlinde1991
