import PhysicsLogic.Logic.Route

/-!
# Wegner-Houghton 1973 Source Map

Auxiliary provenance, paper order, and epistemic classification for the
proposition-valued formalization in
`PhysicsLogic.Papers.WegnerHoughton1973`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.WegnerHoughton1973

open PhysicsLogic.Logic

inductive Atom where
  | infinitesimalRenormalizationSetup
  | infinitesimalShellCalculation
  | exactGeneratorFormula
  | exactRenormalizationGenerator
  | fixedPointSetup
  | magneticScalingCalculation
  | fixedPointAndAnomalousExponent
  | nVectorProjectionSetup
  | nVectorProjectionCalculation
  | exactNVectorProjection
  | epsilonExpansionSetup
  | epsilonExpansionCalculation
  | epsilonExpansionResults
  | epsilonCoefficientFormulaPackage
  | largeNSetup
  | largeNFixedPointCalculation
  | largeNResults
  | finiteIntegrationExpectation
  | finiteRecursionNotDerived
  | finiteStepScope
  | completeScopedResult
deriving DecidableEq, Repr

inductive ClaimId where
  | exactSetup
  | exactCalculation
  | exactFormula
  | exactGenerator
  | fixedSetup
  | fixedCalculation
  | fixedResult
  | projectionSetup
  | projectionCalculation
  | projectionResult
  | epsilonSetup
  | epsilonCalculation
  | epsilonResult
  | epsilonFormula
  | largeNSetup
  | largeNCalculation
  | largeNResult
  | finiteExpectation
  | finiteOpen
  | finiteResult
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateExactSetup
  | supplyExactCalculation
  | retainEquationTwentyFormula
  | deriveExactGenerator
  | stateFixedSetup
  | supplyFixedCalculation
  | deriveFixedResult
  | stateProjectionSetup
  | supplyProjectionCalculation
  | deriveProjectionResult
  | stateEpsilonSetup
  | supplyEpsilonCalculation
  | deriveEpsilonResult
  | retainEpsilonCoefficientFormulaPackage
  | stateLargeNSetup
  | supplyLargeNCalculation
  | deriveLargeNResult
  | retainFiniteExpectation
  | retainFiniteOpenScope
  | deriveFiniteScope
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | exactGenerator
  | fixedPointInterpretation
  | exactNVectorProjection
  | epsilonExpansion
  | largeNLimit
  | finiteStepScope
  | completeScopedResult
deriving DecidableEq, Repr

inductive RouteKind where
  | infinitesimalShellDerivation
  | fixedPointScalingInterpretation
  | exactInvariantReduction
  | perturbativeCriticalExpansion
  | exactLargeComponentLimit
  | qualifiedFiniteIntegration
  | completePaperAssessment
deriving DecidableEq, Repr

def originalPaper
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "F. J. Wegner and A. Houghton, Renormalization Group Equation for Critical Phenomena, Physical Review A 8 (1973) 401-412"
    locator := "journal p. " ++ toString page ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .exactSetup .infinitesimalRenormalizationSetup .setupPremise
      [originalPaper 402
        "define shell elimination, momentum relabeling, volume extension, and field rescaling"],
    paperClaim .exactCalculation .infinitesimalShellCalculation .intermediate
      [originalPaper 402
        "evaluate the infinitesimal shell cumulants and retain the two surviving derivative structures"
        .reconstructedStep,
       originalPaper 410
        "Appendix A justifies the infinitesimal cumulant reduction"
        .reconstructedStep],
    paperClaim .exactFormula .exactGeneratorFormula .intermediate
      [originalPaper 403
        "retain equation (2.20) as the literal shell, momentum, volume, field, and trace contribution formula"
        .directStatement],
    paperClaim .exactGenerator .exactRenormalizationGenerator .mainConclusion
      [originalPaper 403
        "combine shell elimination and scale transformations into the basic exact renormalization-group equation"],

    paperClaim .fixedSetup .fixedPointSetup .setupPremise
      [originalPaper 403
        "identify a fixed point with a Hamiltonian stationary under the basic flow"],
    paperClaim .fixedCalculation .magneticScalingCalculation .intermediate
      [originalPaper 403
        "add a magnetic field and calculate its scaling under the flow"
        .reconstructedStep],
    paperClaim .fixedResult .fixedPointAndAnomalousExponent .mainConclusion
      [originalPaper 403
        "obtain the nonlinear fixed-point equation and identify the field-rescaling coefficient with eta"],

    paperClaim .projectionSetup .nVectorProjectionSetup .setupPremise
      [originalPaper 404
        "generalize to the n-vector model and restrict to spin-space invariant Hamiltonians"],
    paperClaim .projectionCalculation .nVectorProjectionCalculation
      .intermediate
      [originalPaper 404
        "calculate the closed invariant functional equation and vertex hierarchy"
        .reconstructedStep],
    paperClaim .projectionResult .exactNVectorProjection .mainConclusion
      [originalPaper 404
        "obtain the exact n-vector invariant projected flow equation"],

    paperClaim .epsilonSetup .epsilonExpansionSetup .setupPremise
      [originalPaper 405
        "expand the invariant Hamiltonian in two-, four-, and higher-spin vertices near d=4"],
    paperClaim .epsilonCalculation .epsilonExpansionCalculation .intermediate
      [originalPaper 405
        "solve the vertex equations perturbatively and retain equations (3.20)-(3.21)"
        .reconstructedStep,
       originalPaper 406
        "retain equations (3.30) and (3.32) and linearize about the nontrivial fixed point"
        .reconstructedStep],
    paperClaim .epsilonResult .epsilonExpansionResults .mainConclusion
      [originalPaper 406
        "derive the printed quartic, quadratic, eta, and thermal-eigenvalue truncations, agreeing with Wilson and Fisher"],
    paperClaim .epsilonFormula .epsilonCoefficientFormulaPackage
      .intermediate
      [originalPaper 405
        "retain equations (3.20)-(3.21) as selected truncated quartic and quadratic coefficient formulas",
       originalPaper 406
        "retain equations (3.30) and (3.32) as selected eta and thermal-eigenvalue coefficient formulas"],

    paperClaim .largeNSetup .largeNSetup .setupPremise
      [originalPaper 407
        "take n to infinity, suppress the second functional term, and isolate the diagonal sector"],
    paperClaim .largeNCalculation .largeNFixedPointCalculation .intermediate
      [originalPaper 407
        "solve the closed fixed-point equation, reject cusp solutions, and calculate analytic perturbations"
        .reconstructedStep,
       originalPaper 408
        "equations (4.35)-(4.36) retain y_m=d-2m and nu=1/(d-2) in the exact infinite-component interacting branch",
       originalPaper 409
        "equations (4.37)-(4.39) retain alpha=(d-4)/(d-2), gamma=2/(d-2), and beta=1/2"],
    paperClaim .largeNResult .largeNResults .mainConclusion
      [originalPaper 409
        "recover the spherical-model critical exponents and criticality condition, retaining the printed equations (4.35)-(4.39) on 2<d<4"],

    paperClaim .finiteExpectation .finiteIntegrationExpectation .intermediate
      [originalPaper 401
        "integration of the infinitesimal equation will presumably yield finite recursion formulas"
        .directStatement],
    paperClaim .finiteOpen .finiteRecursionNotDerived .setupPremise
      [originalPaper 401
        "the finite-cutoff recursion integration is not carried out in this paper"
        .reconstructedStep],
    paperClaim .finiteResult .finiteStepScope .mainConclusion
      [originalPaper 401
        "retain finite-step recovery as an expectation rather than a derived result"
        .reconstructedStep],

    paperClaim .completeResult .completeScopedResult .mainConclusion
      [originalPaper 401
        "the paper derives the exact generator and tests it in the epsilon and large-n calculations"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateExactSetup, premises := [], conclusion := .exactSetup,
      inference := .introduce, justification := .paperDerivation },
    { id := .supplyExactCalculation, premises := [],
      conclusion := .exactCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainEquationTwentyFormula,
      premises := [.exactSetup, .exactCalculation],
      conclusion := .exactFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveExactGenerator,
      premises := [.exactSetup, .exactCalculation],
      conclusion := .exactGenerator, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateFixedSetup, premises := [],
      conclusion := .fixedSetup, inference := .introduce,
      justification := .paperDerivation },
    { id := .supplyFixedCalculation, premises := [],
      conclusion := .fixedCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveFixedResult,
      premises := [.exactGenerator, .fixedSetup, .fixedCalculation],
      conclusion := .fixedResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateProjectionSetup, premises := [],
      conclusion := .projectionSetup, inference := .introduce,
      justification := .paperDerivation },
    { id := .supplyProjectionCalculation,
      premises := [], conclusion := .projectionCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveProjectionResult,
      premises := [.exactGenerator, .projectionSetup, .projectionCalculation],
      conclusion := .projectionResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateEpsilonSetup, premises := [],
      conclusion := .epsilonSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .supplyEpsilonCalculation, premises := [],
      conclusion := .epsilonCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveEpsilonResult,
      premises := [.projectionResult, .epsilonSetup, .epsilonCalculation],
      conclusion := .epsilonResult, inference := .logicalComposition,
      justification := .controlledApproximation },
    { id := .retainEpsilonCoefficientFormulaPackage,
      premises := [.epsilonResult],
      conclusion := .epsilonFormula, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateLargeNSetup, premises := [],
      conclusion := .largeNSetup, inference := .introduce,
      justification := .paperDerivation },
    { id := .supplyLargeNCalculation, premises := [],
      conclusion := .largeNCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveLargeNResult,
      premises := [.exactGenerator, .largeNSetup, .largeNCalculation],
      conclusion := .largeNResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .retainFiniteExpectation, premises := [],
      conclusion := .finiteExpectation, inference := .introduce,
      justification := .authorExpectation },
    { id := .retainFiniteOpenScope, premises := [],
      conclusion := .finiteOpen, inference := .introduce,
      justification := .openObligation },
    { id := .deriveFiniteScope,
      premises := [.finiteExpectation, .finiteOpen],
      conclusion := .finiteResult, inference := .logicalComposition,
      justification := .authorExpectation },

    { id := .assembleCompleteResult,
      premises := [.exactGenerator, .fixedResult, .projectionResult,
        .epsilonResult, .largeNResult, .finiteResult],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .paperDerivation }
  ]

def stepSources : StepId → List SourceRef
  | .stateExactSetup =>
      [originalPaper 402 "state the infinitesimal RG transformation"]
  | .supplyExactCalculation =>
      [originalPaper 402 "calculate shell integration and surviving cumulants"
        .reconstructedStep,
       originalPaper 410 "supply the cumulant-order argument"
        .reconstructedStep]
  | .retainEquationTwentyFormula =>
      [originalPaper 403
        "retain the printed five-contribution equation (2.20)"
        .directStatement]
  | .deriveExactGenerator =>
      [originalPaper 403 "combine equations (2.14)-(2.18) into (2.20)"
        .reconstructedStep]
  | .stateFixedSetup =>
      [originalPaper 403 "set the scale derivative to zero"]
  | .supplyFixedCalculation =>
      [originalPaper 403 "calculate magnetic-field scaling"
        .reconstructedStep]
  | .deriveFixedResult =>
      [originalPaper 403 "identify eta through the susceptibility scaling law"]
  | .stateProjectionSetup =>
      [originalPaper 404 "impose n-vector invariance"]
  | .supplyProjectionCalculation =>
      [originalPaper 404 "derive equations (3.1)-(3.12)"
        .reconstructedStep]
  | .deriveProjectionResult =>
      [originalPaper 404 "retain the exact invariant functional equation"]
  | .stateEpsilonSetup =>
      [originalPaper 405 "select positive epsilon equal to 4-d"]
  | .supplyEpsilonCalculation =>
      [originalPaper 405
        "solve the vertex hierarchy and retain equations (3.20)-(3.21)"
        .reconstructedStep,
       originalPaper 406
        "retain equations (3.30) and (3.32)"
        .reconstructedStep]
  | .deriveEpsilonResult =>
      [originalPaper 406
        "obtain equations (3.30) and (3.32) with the retained coefficient package"]
  | .retainEpsilonCoefficientFormulaPackage =>
      [originalPaper 405
        "retain equations (3.20)-(3.21) from the checked epsilon result"
        .reconstructedStep,
       originalPaper 406
        "retain equations (3.30) and (3.32) from the checked epsilon result"
        .reconstructedStep]
  | .stateLargeNSetup =>
      [originalPaper 407 "take the n-to-infinity limit"]
  | .supplyLargeNCalculation =>
      [originalPaper 407 "solve the reduced nonlinear equation"
        .reconstructedStep]
  | .deriveLargeNResult =>
      [originalPaper 409 "compare with the spherical model"]
  | .retainFiniteExpectation =>
      [originalPaper 401 "retain the word presumably"
        .directStatement]
  | .retainFiniteOpenScope =>
      [originalPaper 401 "mark the finite integration as absent"
        .reconstructedStep]
  | .deriveFiniteScope =>
      [originalPaper 401 "separate the exact generator from finite recursion"]
  | .assembleCompleteResult =>
      [originalPaper 401 "combine the paper's derivation and two tests"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def exactRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .exactGenerator, kind := .infinitesimalShellDerivation,
    dependsOn := [],
    steps := [.stateExactSetup, .supplyExactCalculation,
      .retainEquationTwentyFormula, .deriveExactGenerator],
    outputs := [.exactFormula, .exactGenerator] }

def fixedRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .fixedPointInterpretation,
    kind := .fixedPointScalingInterpretation,
    dependsOn := [.exactGenerator],
    steps := [.stateFixedSetup, .supplyFixedCalculation,
      .deriveFixedResult],
    outputs := [.fixedResult] }

def projectionRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .exactNVectorProjection, kind := .exactInvariantReduction,
    dependsOn := [.exactGenerator],
    steps := [.stateProjectionSetup, .supplyProjectionCalculation,
      .deriveProjectionResult],
    outputs := [.projectionResult] }

def epsilonRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .epsilonExpansion, kind := .perturbativeCriticalExpansion,
    dependsOn := [.exactNVectorProjection],
    steps := [.stateEpsilonSetup, .supplyEpsilonCalculation,
      .deriveEpsilonResult, .retainEpsilonCoefficientFormulaPackage],
    outputs := [.epsilonFormula, .epsilonResult] }

def largeNRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .largeNLimit, kind := .exactLargeComponentLimit,
    dependsOn := [.exactGenerator],
    steps := [.stateLargeNSetup, .supplyLargeNCalculation,
      .deriveLargeNResult],
    outputs := [.largeNResult] }

def finiteRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .finiteStepScope, kind := .qualifiedFiniteIntegration,
    dependsOn := [.exactGenerator],
    steps := [.retainFiniteExpectation, .retainFiniteOpenScope,
      .deriveFiniteScope],
    outputs := [.finiteResult] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeScopedResult, kind := .completePaperAssessment,
    dependsOn :=
      [.fixedPointInterpretation, .exactNVectorProjection,
        .epsilonExpansion, .largeNLimit, .finiteStepScope],
    steps := [.assembleCompleteResult],
    outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [exactRoute, fixedRoute, projectionRoute, epsilonRoute, largeNRoute,
    finiteRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Wegner-Houghton exact renormalization-group equation"
    sources :=
      [originalPaper 401 "complete original article, journal pp. 401-412"]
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

theorem epsilon_route_exposes_printed_coefficient_formula_package :
    epsilonRoute.steps =
        [.stateEpsilonSetup, .supplyEpsilonCalculation,
          .deriveEpsilonResult, .retainEpsilonCoefficientFormulaPackage] ∧
      epsilonRoute.outputs = [.epsilonFormula, .epsilonResult] ∧
      argument.stepRule? .retainEpsilonCoefficientFormulaPackage =
        some ([.epsilonResult], .epsilonFormula) := by
  decide

theorem routes_have_exact_predecessor_graph :
    exactRoute.dependsOn = [] ∧
      fixedRoute.dependsOn = [.exactGenerator] ∧
      projectionRoute.dependsOn = [.exactGenerator] ∧
      epsilonRoute.dependsOn = [.exactNVectorProjection] ∧
      largeNRoute.dependsOn = [.exactGenerator] ∧
      finiteRoute.dependsOn = [.exactGenerator] ∧
      completeRoute.dependsOn =
        [.fixedPointInterpretation, .exactNVectorProjection,
          .epsilonExpansion, .largeNLimit, .finiteStepScope] := by
  native_decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds exactRoute = [] ∧
      routedArgument.routeDependencyIds fixedRoute = [.exactGenerator] ∧
      routedArgument.routeDependencyIds projectionRoute =
        [.exactGenerator] ∧
      routedArgument.routeDependencyIds epsilonRoute =
        [.exactNVectorProjection, .exactGenerator] ∧
      routedArgument.routeDependencyIds largeNRoute = [.exactGenerator] ∧
      routedArgument.routeDependencyIds finiteRoute = [.exactGenerator] ∧
      routedArgument.routeDependencyIds completeRoute =
        [.fixedPointInterpretation, .exactNVectorProjection,
          .epsilonExpansion, .largeNLimit, .finiteStepScope,
          .exactGenerator] := by
  native_decide

theorem routes_expose_only_terminal_outputs :
    exactRoute.outputs = [.exactFormula, .exactGenerator] ∧
      fixedRoute.outputs = [.fixedResult] ∧
      projectionRoute.outputs = [.projectionResult] ∧
      epsilonRoute.outputs = [.epsilonFormula, .epsilonResult] ∧
      largeNRoute.outputs = [.largeNResult] ∧
      finiteRoute.outputs = [.finiteResult] ∧
      completeRoute.outputs = [.completeResult] := by
  native_decide

theorem early_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateExactSetup =
        some ([], .exactSetup) ∧
      argument.stepRule? .supplyExactCalculation =
        some ([], .exactCalculation) ∧
      argument.stepRule? .stateFixedSetup =
        some ([], .fixedSetup) ∧
      argument.stepRule? .supplyFixedCalculation =
        some ([], .fixedCalculation) ∧
      argument.stepRule? .stateProjectionSetup =
        some ([], .projectionSetup) ∧
      argument.stepRule? .supplyProjectionCalculation =
        some ([], .projectionCalculation) ∧
      argument.stepRule? .stateEpsilonSetup =
        some ([], .epsilonSetup) ∧
      argument.stepRule? .supplyEpsilonCalculation =
        some ([], .epsilonCalculation) := by
  native_decide

theorem late_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateLargeNSetup =
        some ([], .largeNSetup) ∧
      argument.stepRule? .supplyLargeNCalculation =
        some ([], .largeNCalculation) ∧
      argument.stepRule? .retainFiniteExpectation =
        some ([], .finiteExpectation) ∧
      argument.stepRule? .retainFiniteOpenScope =
        some ([], .finiteOpen) := by
  native_decide

theorem result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .retainEquationTwentyFormula =
        some ([.exactSetup, .exactCalculation], .exactFormula) ∧
      argument.stepRule? .deriveExactGenerator =
        some ([.exactSetup, .exactCalculation], .exactGenerator) ∧
      argument.stepRule? .deriveFixedResult =
        some ([.exactGenerator, .fixedSetup, .fixedCalculation],
          .fixedResult) ∧
      argument.stepRule? .deriveProjectionResult =
        some ([.exactGenerator, .projectionSetup,
          .projectionCalculation], .projectionResult) ∧
      argument.stepRule? .deriveEpsilonResult =
        some ([.projectionResult, .epsilonSetup, .epsilonCalculation],
          .epsilonResult) ∧
      argument.stepRule? .retainEpsilonCoefficientFormulaPackage =
        some ([.epsilonResult], .epsilonFormula) ∧
      argument.stepRule? .deriveLargeNResult =
        some ([.exactGenerator, .largeNSetup, .largeNCalculation],
          .largeNResult) ∧
      argument.stepRule? .deriveFiniteScope =
        some ([.finiteExpectation, .finiteOpen], .finiteResult) ∧
      argument.stepRule? .assembleCompleteResult =
        some ([.exactGenerator, .fixedResult, .projectionResult,
          .epsilonResult, .largeNResult, .finiteResult],
          .completeResult) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.stepRule? .deriveFixedResult =
        some ([.exactGenerator, .fixedSetup, .fixedCalculation],
          .fixedResult) ∧
      argument.stepRule? .deriveProjectionResult =
        some ([.exactGenerator, .projectionSetup,
          .projectionCalculation], .projectionResult) ∧
      argument.stepRule? .deriveEpsilonResult =
        some ([.projectionResult, .epsilonSetup, .epsilonCalculation],
          .epsilonResult) ∧
      argument.ClaimReliesOnStep
        .epsilonFormula .deriveEpsilonResult ∧
      argument.stepRule? .deriveLargeNResult =
        some ([.exactGenerator, .largeNSetup, .largeNCalculation],
          .largeNResult) ∧
      argument.stepRule? .assembleCompleteResult =
        some ([.exactGenerator, .fixedResult, .projectionResult,
          .epsilonResult, .largeNResult, .finiteResult],
          .completeResult) := by
  native_decide

theorem epsilon_result_retains_controlled_expansion_status :
    argument.ClaimReliesOnJustification
      .epsilonResult .controlledApproximation := by
  native_decide

theorem large_n_result_is_not_classified_as_controlled_approximation :
    ¬argument.ClaimReliesOnJustification
      .largeNResult .controlledApproximation := by
  native_decide

theorem finite_step_result_retains_expectation_and_open_scope :
    argument.ClaimReliesOnJustification
        .finiteResult .authorExpectation ∧
      argument.ClaimReliesOnJustification
        .finiteResult .openObligation := by
  native_decide

end PhysicsLogic.Papers.WegnerHoughton1973
