import PhysicsLogic.Logic.Route

/-!
# Source Map for Regge and Wheeler 1957

This auxiliary graph records paper order, provenance, dependencies, and
epistemic status. The semantic propositions and deductions live in the paper
root and coverage module.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.ReggeWheeler1957

open PhysicsLogic.Logic

inductive Atom where
  | linearSetup
  | linearCalculation
  | establishedLinearProblem
  | paritySetup
  | parityCalculation
  | establishedParityDecomposition
  | oddMasterSetup
  | oddMasterCalculation
  | printedOddMasterEquationsTwentyThreeThroughTwentySixB
  | establishedOddMaster
  | oddStabilitySetup
  | oddStabilityCalculation
  | establishedOddStability
  | evenStabilitySetup
  | evenStabilityCalculation
  | establishedEvenStability
  | staticSetup
  | staticCalculation
  | establishedStaticInterpretation
  | scopeSetup
  | scopeCalculation
  | establishedScope
  | completeResult
deriving DecidableEq, Repr

inductive ClaimId where
  | linearSetup
  | linearCalculation
  | linearResult
  | paritySetup
  | parityCalculation
  | parityResult
  | oddMasterSetup
  | oddMasterCalculation
  | oddMasterFormula
  | oddMasterResult
  | oddStabilitySetup
  | oddStabilityCalculation
  | oddStabilityResult
  | evenStabilitySetup
  | evenStabilityCalculation
  | evenStabilityResult
  | staticSetup
  | staticCalculation
  | staticResult
  | scopeSetup
  | scopeCalculation
  | scopeResult
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateLinearSetup
  | deriveLinearProblem
  | establishLinearProblem
  | stateParitySetup
  | calculateParityDecomposition
  | establishParityDecomposition
  | stateOddMasterSetup
  | calculateOddMasterEquation
  | retainPrintedOddMasterEquations
  | establishOddMasterReduction
  | stateOddStabilitySetup
  | calculateOddBoundaryExclusion
  | establishOddStability
  | stateEvenStabilitySetup
  | calculateEvenBoundaryExclusion
  | establishEvenStability
  | stateStaticSetup
  | interpretStaticSector
  | establishStaticInterpretation
  | stateScopeSetup
  | assessFirstOrderScope
  | establishScope
  | combineCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | linearProblem
  | parityDecomposition
  | oddMasterReduction
  | oddModeStability
  | evenModeStability
  | staticInterpretation
  | scopedConclusion
  | completeAssessment
deriving DecidableEq, Repr

inductive RouteKind where
  | firstOrderVacuumProblem
  | tensorHarmonicGaugeReduction
  | oddEffectivePotentialReduction
  | wormholeBoundaryExclusion
  | constrainedEvenBoundaryExtension
  | externalSourceInterpretation
  | qualifiedLinearStability
  | scopedSynthesis
deriving DecidableEq, Repr

def originalPaper
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "T. Regge and J. A. Wheeler, Stability of a Schwarzschild Singularity, Physical Review 108 (1957) 1063-1069"
    locator := "journal p. " ++ toString page ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .linearSetup .linearSetup .setupPremise
      [originalPaper 1063
        "select the Schwarzschild vacuum metric and a small nonspherical perturbation"],
    paperClaim .linearCalculation .linearCalculation .intermediate
      [originalPaper 1064
        "retain first-order terms, impose the linearized empty-space Einstein equations, and separate frequency modes"],
    paperClaim .linearResult .establishedLinearProblem .mainConclusion
      [originalPaper 1064 "formulate the first-order normal-mode stability problem"],

    paperClaim .paritySetup .paritySetup .setupPremise
      [originalPaper 1064 "decompose the perturbing tensor in spherical harmonics"],
    paperClaim .parityCalculation .parityCalculation .intermediate
      [originalPaper 1065
        "separate odd and even parity classes and use coordinate gauge freedom to obtain canonical forms"],
    paperClaim .parityResult .establishedParityDecomposition .mainConclusion
      [originalPaper 1066 "retain the two parity sectors in canonical gauge"],

    paperClaim .oddMasterSetup .oddMasterSetup .setupPremise
      [originalPaper 1066 "substitute the canonical odd wave into the first-order field equations"],
    paperClaim .oddMasterCalculation .oddMasterCalculation .intermediate
      [originalPaper 1066
        "define Q and the tortoise coordinate and derive equations (24)-(25)"
        .reconstructedStep],
    paperClaim .oddMasterFormula
      .printedOddMasterEquationsTwentyThreeThroughTwentySixB .intermediate
      [originalPaper 1066
        "equations (23)-(25) and (26b) retain Q = (1 - 2m*/r)h_1/r, dr*/dr = (1 - 2m*/r)^(-1), V = (1 - 2m*/r)[l(l+1)/r^2 - 6m*/r^3], and k_eff^2 = omega^2 - V"],
    paperClaim .oddMasterResult .establishedOddMaster .mainConclusion
      [originalPaper 1068
        "interpret the odd radial equation through a barrier-like effective potential"],

    paperClaim .oddStabilitySetup .oddStabilitySetup .setupPremise
      [originalPaper 1068
        "require regular initial behavior at the Schwarzschild radius and infinity"],
    paperClaim .oddStabilityCalculation .oddStabilityCalculation .intermediate
      [originalPaper 1069
        "the negative-frequency-squared mode decays both at infinity and at the Schwarzschild radius but cannot be smoothly joined through the second wormhole region; ingoing and outgoing wave amplitudes need not agree"
        .reconstructedStep],
    paperClaim .oddStabilityResult .establishedOddStability .mainConclusion
      [originalPaper 1069 "exclude unstable odd waves and retain real oscillatory modes"],

    paperClaim .evenStabilitySetup .evenStabilitySetup .setupPremise
      [originalPaper 1066
        "derive the coupled canonical even equations and their algebraic first integral"],
    paperClaim .evenStabilityCalculation .evenStabilityCalculation .intermediate
      [originalPaper 1069
        "the three first-order even equations require the independent algebraic constraint (28); equation (29), dF/dr + [m*/r^2](1 - 2m*/r)^(-1) F = 0, transports but does not impose F = 0; no later Zerilli potential is constructed"],
    paperClaim .evenStabilityResult .establishedEvenStability .mainConclusion
      [originalPaper 1069 "conclude stability for the even sector despite lacking a convenient potential picture"],

    paperClaim .staticSetup .staticSetup .setupPremise
      [originalPaper 1067 "separate the zero-frequency sector"],
    paperClaim .staticCalculation .staticCalculation .intermediate
      [originalPaper 1068
        "treat k = 0 independently and interpret both odd and even static solutions as remote sources in either asymptotic wormhole region"],
    paperClaim .staticResult .establishedStaticInterpretation .mainConclusion
      [originalPaper 1068 "separate static external deformations from dynamical stability"],

    paperClaim .scopeSetup .scopeSetup .setupPremise
      [originalPaper 1063 "restrict the investigation to first-order departures from sphericity"],
    paperClaim .scopeCalculation .scopeCalculation .intermediate
      [originalPaper 1064
        "avoid exact radial solutions by a JWKB analysis and assert a complete mode expansion"],
    paperClaim .scopeResult .establishedScope .mainConclusion
      [originalPaper 1069 "conclude stability only within the paper's linear mode analysis"],

    paperClaim .completeResult .completeResult .mainConclusion
      [originalPaper 1063 "stability program",
       originalPaper 1069 "odd and even first-order conclusion"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateLinearSetup, premises := [], conclusion := .linearSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .deriveLinearProblem, premises := [],
      conclusion := .linearCalculation, inference := .reduction,
      justification := .controlledApproximation },
    { id := .establishLinearProblem,
      premises := [.linearSetup, .linearCalculation],
      conclusion := .linearResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateParitySetup, premises := [],
      conclusion := .paritySetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .calculateParityDecomposition,
      premises := [],
      conclusion := .parityCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .establishParityDecomposition,
      premises := [.linearResult, .paritySetup, .parityCalculation],
      conclusion := .parityResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateOddMasterSetup, premises := [],
      conclusion := .oddMasterSetup, inference := .introduce,
      justification := .logicalRule },
    { id := .calculateOddMasterEquation,
      premises := [],
      conclusion := .oddMasterCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainPrintedOddMasterEquations,
      premises := [.parityResult, .oddMasterSetup, .oddMasterCalculation],
      conclusion := .oddMasterFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .establishOddMasterReduction,
      premises := [.parityResult, .oddMasterSetup, .oddMasterCalculation,
        .oddMasterFormula],
      conclusion := .oddMasterResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateOddStabilitySetup, premises := [],
      conclusion := .oddStabilitySetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .calculateOddBoundaryExclusion,
      premises := [],
      conclusion := .oddStabilityCalculation, inference := .approximation,
      justification := .controlledApproximation },
    { id := .establishOddStability,
      premises := [.oddMasterResult, .oddStabilitySetup,
        .oddStabilityCalculation],
      conclusion := .oddStabilityResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateEvenStabilitySetup, premises := [],
      conclusion := .evenStabilitySetup, inference := .introduce,
      justification := .logicalRule },
    { id := .calculateEvenBoundaryExclusion,
      premises := [],
      conclusion := .evenStabilityCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .establishEvenStability,
      premises := [.parityResult, .oddStabilityResult, .evenStabilitySetup,
        .evenStabilityCalculation],
      conclusion := .evenStabilityResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateStaticSetup, premises := [],
      conclusion := .staticSetup, inference := .introduce,
      justification := .logicalRule },
    { id := .interpretStaticSector,
      premises := [],
      conclusion := .staticCalculation, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .establishStaticInterpretation,
      premises := [.parityResult, .staticSetup, .staticCalculation],
      conclusion := .staticResult, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateScopeSetup, premises := [],
      conclusion := .scopeSetup, inference := .introduce,
      justification := .logicalRule },
    { id := .assessFirstOrderScope,
      premises := [],
      conclusion := .scopeCalculation, inference := .approximation,
      justification := .controlledApproximation },
    { id := .establishScope,
      premises := [.oddStabilityResult, .evenStabilityResult, .staticResult,
        .scopeSetup, .scopeCalculation],
      conclusion := .scopeResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .combineCompleteResult,
      premises := [.linearResult, .parityResult, .oddMasterResult,
        .oddStabilityResult, .evenStabilityResult, .staticResult,
        .scopeResult],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .logicalRule }
  ]

def stepSources : StepId -> List SourceRef
  | .stateLinearSetup => [originalPaper 1063 "small departures from Schwarzschild"]
  | .deriveLinearProblem => [originalPaper 1064 "linearized empty-space equations"]
  | .establishLinearProblem => [originalPaper 1064 "normal-mode problem"]
  | .stateParitySetup => [originalPaper 1064 "tensor harmonics"]
  | .calculateParityDecomposition => [originalPaper 1065 "odd/even classes and gauge"]
  | .establishParityDecomposition => [originalPaper 1066 "canonical perturbations"]
  | .stateOddMasterSetup => [originalPaper 1066 "odd field equations"]
  | .calculateOddMasterEquation => [originalPaper 1066 "equations (23)-(25)"]
  | .retainPrintedOddMasterEquations =>
      [originalPaper 1066 "equations (23)-(25) and (26b)"]
  | .establishOddMasterReduction => [originalPaper 1068 "effective potential"]
  | .stateOddStabilitySetup => [originalPaper 1068 "regularity conditions"]
  | .calculateOddBoundaryExclusion => [originalPaper 1069 "imaginary-frequency behavior"]
  | .establishOddStability => [originalPaper 1069 "no unstable odd solutions"]
  | .stateEvenStabilitySetup => [originalPaper 1066 "even equations and first integral"]
  | .calculateEvenBoundaryExclusion => [originalPaper 1069 "even boundary behavior"]
  | .establishEvenStability => [originalPaper 1069 "even stability conclusion"]
  | .stateStaticSetup => [originalPaper 1067 "static case"]
  | .interpretStaticSector => [originalPaper 1068 "remote-mass interpretation"]
  | .establishStaticInterpretation => [originalPaper 1068 "not dynamical stability"]
  | .stateScopeSetup => [originalPaper 1063 "first-order scope"]
  | .assessFirstOrderScope => [originalPaper 1064 "JWKB and mode superposition"]
  | .establishScope => [originalPaper 1069 "linear stability conclusion"]
  | .combineCompleteResult =>
      [originalPaper 1063 "paper program", originalPaper 1069 "conclusion"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Stability of a Schwarzschild Singularity (1957)"
    sources := [originalPaper 1063 "complete original paper, pp. 1063-1069"]
    claims := claims
    steps := steps
    mainConclusion := .completeResult }

def linearRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .linearProblem, kind := .firstOrderVacuumProblem,
    dependsOn := [],
    steps := [.stateLinearSetup, .deriveLinearProblem,
      .establishLinearProblem], outputs := [.linearResult] }

def parityRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .parityDecomposition, kind := .tensorHarmonicGaugeReduction,
    dependsOn := [.linearProblem],
    steps := [.stateParitySetup, .calculateParityDecomposition,
      .establishParityDecomposition], outputs := [.parityResult] }

def oddMasterRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .oddMasterReduction, kind := .oddEffectivePotentialReduction,
    dependsOn := [.parityDecomposition],
    steps := [.stateOddMasterSetup, .calculateOddMasterEquation,
      .retainPrintedOddMasterEquations, .establishOddMasterReduction],
    outputs := [.oddMasterResult] }

def oddStabilityRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .oddModeStability, kind := .wormholeBoundaryExclusion,
    dependsOn := [.oddMasterReduction],
    steps := [.stateOddStabilitySetup, .calculateOddBoundaryExclusion,
      .establishOddStability], outputs := [.oddStabilityResult] }

def evenStabilityRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .evenModeStability, kind := .constrainedEvenBoundaryExtension,
    dependsOn := [.parityDecomposition, .oddModeStability],
    steps := [.stateEvenStabilitySetup, .calculateEvenBoundaryExclusion,
      .establishEvenStability], outputs := [.evenStabilityResult] }

def staticRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .staticInterpretation, kind := .externalSourceInterpretation,
    dependsOn := [.parityDecomposition],
    steps := [.stateStaticSetup, .interpretStaticSector,
      .establishStaticInterpretation], outputs := [.staticResult] }

def scopeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scopedConclusion, kind := .qualifiedLinearStability,
    dependsOn := [.oddModeStability, .evenModeStability,
      .staticInterpretation],
    steps := [.stateScopeSetup, .assessFirstOrderScope, .establishScope],
    outputs := [.scopeResult] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeAssessment, kind := .scopedSynthesis,
    dependsOn := [.linearProblem, .parityDecomposition,
      .oddMasterReduction, .oddModeStability, .evenModeStability,
      .staticInterpretation, .scopedConclusion],
    steps := [.combineCompleteResult], outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [linearRoute, parityRoute, oddMasterRoute, oddStabilityRoute,
    evenStabilityRoute, staticRoute, scopeRoute, completeRoute]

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
    linearRoute.dependsOn = [] ∧
      parityRoute.dependsOn = [.linearProblem] ∧
      oddMasterRoute.dependsOn = [.parityDecomposition] ∧
      oddStabilityRoute.dependsOn = [.oddMasterReduction] ∧
      evenStabilityRoute.dependsOn =
        [.parityDecomposition, .oddModeStability] ∧
      staticRoute.dependsOn = [.parityDecomposition] ∧
      scopeRoute.dependsOn =
        [.oddModeStability, .evenModeStability,
          .staticInterpretation] ∧
      completeRoute.dependsOn =
        [.linearProblem, .parityDecomposition,
          .oddMasterReduction, .oddModeStability, .evenModeStability,
          .staticInterpretation, .scopedConclusion] := by
  native_decide

-- Every calculation is implication-valued in the paper-local semantics. The
-- source graph keeps those contracts premise-free and applies them only in
-- the result steps that name their selected antecedents.
theorem setup_contracts_are_premise_free :
    argument.stepRule? .stateLinearSetup = some ([], .linearSetup) ∧
      argument.stepRule? .stateParitySetup = some ([], .paritySetup) ∧
      argument.stepRule? .stateOddMasterSetup =
        some ([], .oddMasterSetup) ∧
      argument.stepRule? .stateOddStabilitySetup =
        some ([], .oddStabilitySetup) ∧
      argument.stepRule? .stateEvenStabilitySetup =
        some ([], .evenStabilitySetup) ∧
      argument.stepRule? .stateStaticSetup = some ([], .staticSetup) ∧
      argument.stepRule? .stateScopeSetup = some ([], .scopeSetup) := by
  native_decide

theorem calculation_contracts_are_premise_free :
    argument.stepRule? .deriveLinearProblem =
        some ([], .linearCalculation) ∧
      argument.stepRule? .calculateParityDecomposition =
        some ([], .parityCalculation) ∧
      argument.stepRule? .calculateOddMasterEquation =
        some ([], .oddMasterCalculation) ∧
      argument.stepRule? .calculateOddBoundaryExclusion =
        some ([], .oddStabilityCalculation) ∧
      argument.stepRule? .calculateEvenBoundaryExclusion =
        some ([], .evenStabilityCalculation) ∧
      argument.stepRule? .interpretStaticSector =
        some ([], .staticCalculation) ∧
      argument.stepRule? .assessFirstOrderScope =
        some ([], .scopeCalculation) := by
  native_decide

theorem result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .establishLinearProblem =
        some ([.linearSetup, .linearCalculation], .linearResult) ∧
      argument.stepRule? .establishParityDecomposition =
        some ([.linearResult, .paritySetup, .parityCalculation],
          .parityResult) ∧
      argument.stepRule? .establishOddMasterReduction =
        some ([.parityResult, .oddMasterSetup, .oddMasterCalculation,
          .oddMasterFormula], .oddMasterResult) ∧
      argument.stepRule? .establishOddStability =
        some ([.oddMasterResult, .oddStabilitySetup,
          .oddStabilityCalculation], .oddStabilityResult) ∧
      argument.stepRule? .establishEvenStability =
        some ([.parityResult, .oddStabilityResult,
          .evenStabilitySetup, .evenStabilityCalculation],
          .evenStabilityResult) ∧
      argument.stepRule? .establishStaticInterpretation =
        some ([.parityResult, .staticSetup, .staticCalculation],
          .staticResult) ∧
      argument.stepRule? .establishScope =
        some ([.oddStabilityResult, .evenStabilityResult, .staticResult,
          .scopeSetup, .scopeCalculation], .scopeResult) ∧
      argument.stepRule? .combineCompleteResult =
        some ([.linearResult, .parityResult, .oddMasterResult,
          .oddStabilityResult, .evenStabilityResult, .staticResult,
          .scopeResult], .completeResult) := by
  native_decide

theorem printed_odd_master_equations_are_retained_from_exact_calculation_inputs :
    argument.stepRule? .retainPrintedOddMasterEquations =
      some ([.parityResult, .oddMasterSetup, .oddMasterCalculation],
        .oddMasterFormula) := by
  native_decide

theorem downstream_setups_are_local_to_their_routes :
    argument.stepRule? .stateParitySetup =
        some ([], .paritySetup) ∧
      argument.stepRule? .stateOddMasterSetup =
        some ([], .oddMasterSetup) ∧
      argument.stepRule? .stateOddStabilitySetup =
        some ([], .oddStabilitySetup) ∧
      argument.stepRule? .stateEvenStabilitySetup =
        some ([], .evenStabilitySetup) ∧
      argument.stepRule? .stateStaticSetup =
        some ([], .staticSetup) ∧
      argument.stepRule? .stateScopeSetup =
        some ([], .scopeSetup) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .parityResult .establishLinearProblem ∧
      argument.ClaimReliesOnStep
        .oddMasterResult .establishParityDecomposition ∧
      argument.ClaimReliesOnStep
        .oddMasterResult .retainPrintedOddMasterEquations ∧
      argument.ClaimReliesOnStep
        .oddStabilityResult .establishOddMasterReduction ∧
      argument.ClaimReliesOnStep
        .evenStabilityResult .establishParityDecomposition ∧
      argument.ClaimReliesOnStep
        .evenStabilityResult .establishOddStability ∧
      argument.ClaimReliesOnStep
        .staticResult .establishParityDecomposition ∧
      argument.ClaimReliesOnStep
        .scopeResult .establishOddStability ∧
      argument.ClaimReliesOnStep
        .scopeResult .establishEvenStability ∧
      argument.ClaimReliesOnStep
        .scopeResult .establishStaticInterpretation ∧
      argument.ClaimReliesOnStep
        .completeResult .establishLinearProblem ∧
      argument.ClaimReliesOnStep
        .completeResult .establishParityDecomposition ∧
      argument.ClaimReliesOnStep
        .completeResult .establishOddMasterReduction ∧
      argument.ClaimReliesOnStep
        .completeResult .establishOddStability ∧
      argument.ClaimReliesOnStep
        .completeResult .establishEvenStability ∧
      argument.ClaimReliesOnStep
        .completeResult .establishStaticInterpretation ∧
      argument.ClaimReliesOnStep
        .completeResult .establishScope := by
  native_decide

theorem odd_stability_retains_controlled_approximation :
    argument.ClaimReliesOnJustification
      .oddStabilityResult .controlledApproximation := by
  decide

theorem static_result_retains_interpretive_status :
    argument.ClaimReliesOnJustification
      .staticResult .interpretiveInference := by
  decide

theorem complete_result_retains_approximate_and_interpretive_inputs :
    argument.ClaimReliesOnJustification
        .completeResult .controlledApproximation ∧
      argument.ClaimReliesOnJustification
        .completeResult .interpretiveInference := by
  decide

end PhysicsLogic.Papers.ReggeWheeler1957
