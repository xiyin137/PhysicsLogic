import PhysicsLogic.Logic.Route

/-!
# Halperin-Nelson 1978 Source Map

This auxiliary module records the provenance, paper order, and epistemic
status of the two-dimensional melting argument. Physical semantics are defined
in `PhysicsLogic.Papers.HalperinNelson1978`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.HalperinNelson1978

open PhysicsLogic.Logic

inductive Atom where
  | smoothSolidSetup
  | smoothSolidCalculation
  | smoothSolidResult
  | dislocationRGCalculation
  | dislocationFormula
  | dislocationUnbindingBridge
  | dislocationUnbindingResult
  | criticalBehaviorCalculation
  | criticalFormula
  | criticalBehaviorResult
  | orientationalCalculation
  | orientationalExpectation
  | orientationalTransitionResult
  | periodicSubstrateSetup
  | periodicSubstrateCalculation
  | periodicSubstrateResult
  | perturbativeScopeSetup
  | scopeAssessment
  | scopedConclusion
deriving DecidableEq, Repr

inductive ClaimId where
  | smoothSetup
  | smoothCalculation
  | smoothResult
  | dislocationCalculation
  | dislocationFormula
  | dislocationBridge
  | dislocationResult
  | criticalCalculation
  | criticalFormula
  | criticalResult
  | orientationalCalculation
  | orientationalExpectation
  | orientationalResult
  | substrateSetup
  | substrateCalculation
  | substrateResult
  | scopeSetup
  | scopeAssessment
  | scopeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateSmoothSetup
  | supplySmoothCalculation
  | deriveSmoothResult
  | supplyDislocationCalculation
  | retainDislocationFormula
  | stateDislocationBridge
  | deriveDislocationResult
  | supplyCriticalCalculation
  | retainCriticalFormula
  | deriveCriticalResult
  | supplyOrientationalCalculation
  | stateOrientationalExpectation
  | deriveOrientationalResult
  | stateSubstrateSetup
  | supplySubstrateCalculation
  | deriveSubstrateResult
  | stateScopeSetup
  | stateScopeAssessment
  | retainScopedConclusion
deriving DecidableEq, Repr

inductive RouteId where
  | smoothSolid
  | dislocationUnbinding
  | criticalBehavior
  | orientationalPhase
  | periodicSubstrate
  | scopeAndAlternatives
deriving DecidableEq, Repr

inductive RouteKind where
  | boundDislocationElasticity
  | dislocationFlowInstability
  | criticalRecursionAnalysis
  | disclinationTransition
  | substrateLockingCompetition
  | perturbativeScopeAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "B. I. Halperin and David R. Nelson, Theory of Two-Dimensional Melting, Physical Review Letters 41, 121-124 (1978)"
    locator := locator
    relation := relation }

def journalPage
    (number : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper
    ("journal p. " ++ toString number ++ ": " ++ description)
    relation

def pageRange
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper
    ("journal " ++ locator ++ ": " ++ description)
    relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .smoothSetup .smoothSolidSetup .setupPremise
      [journalPage 121
        "select a two-dimensional triangular solid on a smooth substrate with nonzero long-wavelength elastic constants"],
    paperClaim .smoothCalculation .smoothSolidCalculation .intermediate
      [pageRange "pp. 121-122, eqs. (1)-(2)"
        "decompose the displacement, separate the elastic Hamiltonian, and impose integer lattice Burgers components with vector neutrality and opposite-pair presence, core energy, logarithmic binding, positional entropy, and pair screening; retain b = m e_1 + n e_2, e_1 dot e_2 = 1/2, sum b = 0, and y = exp[-E_c/(k_B T)]"
        .reconstructedStep],
    paperClaim .smoothResult .smoothSolidResult .mainConclusion
      [pageRange "pp. 121-122"
        "bound dislocation pairs leave power-law translational order and true long-range sixfold orientational order with renormalized elastic constants"],
    paperClaim .dislocationCalculation .dislocationRGCalculation .intermediate
      [journalPage 122
        "derive all three independent Bessel recursion relations through quadratic fugacity order with an inhabited nonzero y = 1/10 witness, distinct positive I_0(2), I_1(2), and I_0(1) factors, and a strictly larger bulk than shear flow; state their low- and high-temperature flows"
        .reconstructedStep],
    paperClaim .dislocationFormula .dislocationFormula .intermediate
      [journalPage 122
        "retain equations (3)-(5) and the following elastic-coupling definition as selected quadratic-fugacity recursion formulas"],
    paperClaim .dislocationBridge .dislocationUnbindingBridge .intermediate
      [pageRange "pp. 121-122"
        "associate large fugacity and vanishing elastic coupling with dislocation-pair unbinding and its phase consequences"],
    paperClaim .dislocationResult .dislocationUnbindingResult .mainConclusion
      [journalPage 121
        "free dislocations produce exponential translational decay, finite Bragg-point structure factor, vanishing long-wavelength Lame coefficients, and a liquid crystal with algebraic sixfold orientational order but no free disclinations"],
    paperClaim .criticalCalculation .criticalBehaviorCalculation .intermediate
      [journalPage 122
        "analyze the recursion relations near the critical coupling and obtain equations (6)-(7)"
        .reconstructedStep],
    paperClaim .criticalFormula .criticalFormula .intermediate
      [journalPage 122
        "retain the exact critical value K_c = 16 pi and the solid-side elastic limit in equation (7), while bounding equation (6)'s exponent near nu = 0.44817 instead of treating its printed ellipsis as exact or replacing it by 1/2"],
    paperClaim .criticalResult .criticalBehaviorResult .mainConclusion
      [journalPage 122
        "state the critical coupling, xi_+(T) = a exp[b/(T/T_m-1)^nu], essential specific-heat behavior, finite elastic limits, and the universal elastic relation at the first transition"],
    paperClaim .orientationalCalculation .orientationalCalculation .intermediate
      [pageRange "pp. 121-123, eqs. (8)-(9)"
        "calculate psi_6 = exp(6 i theta), eta_6(T) = 18 k_B T/(pi K_A), rotational invariance under theta -> theta + pi/3, distinct free dislocations/disclinations, screening, disclination unbinding, and the isotropic phase"
        .reconstructedStep],
    paperClaim .orientationalExpectation .orientationalExpectation
      .intermediate
      [journalPage 121
        "expect the higher transition to share the superfluid universality class and have quarter orientational exponent at that transition"],
    paperClaim .orientationalResult .orientationalTransitionResult
      .mainConclusion
      [pageRange "pp. 121-123"
        "separate the calculated disclination transition from the stated universality expectations"],
    paperClaim .substrateSetup .periodicSubstrateSetup .setupPremise
      [journalPage 123
        "replace the smooth substrate by a weak commensurate periodic potential"],
    paperClaim .substrateCalculation .periodicSubstrateCalculation
      .intermediate
      [journalPage 123
        "analyze the substrate eigenvalue lambda_M = 2 - eta_M/2 and require both lambda_M < 0 and K_R > 16 pi for a stable floating solid, while a short commensurate vector produces relevant pinning"
        .reconstructedStep],
    paperClaim .substrateResult .periodicSubstrateResult .mainConclusion
      [journalPage 123
        "distinguish floating and epitaxial solids, identify direct and dual transitions, and retain the unknown transition away from the dual point"],
    paperClaim .scopeSetup .perturbativeScopeSetup .setupPremise
      [journalPage 124
        "restrict the explored consequences to perturbation theory in dislocation fugacity while calling the theory stable and self-consistent"],
    paperClaim .scopeAssessment .scopeAssessment .intermediate
      [pageRange "pp. 121, 124"
        "defer the detailed derivation and leave alternative, first-order, and premature-disclination mechanisms open"],
    paperClaim .scopeResult .scopedConclusion .mainConclusion
      [journalPage 124
        "retain perturbative validity without promoting the mechanism to an exclusive theory of melting"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateSmoothSetup, premises := [], conclusion := .smoothSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplySmoothCalculation, premises := [],
      conclusion := .smoothCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveSmoothResult,
      premises := [.smoothSetup, .smoothCalculation],
      conclusion := .smoothResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyDislocationCalculation, premises := [],
      conclusion := .dislocationCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .retainDislocationFormula,
      premises := [.smoothResult, .dislocationCalculation],
      conclusion := .dislocationFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateDislocationBridge, premises := [],
      conclusion := .dislocationBridge, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveDislocationResult,
      premises := [.smoothResult, .dislocationCalculation,
        .dislocationBridge],
      conclusion := .dislocationResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyCriticalCalculation,
      premises := [],
      conclusion := .criticalCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .retainCriticalFormula,
      premises := [.smoothResult, .dislocationCalculation,
        .criticalCalculation],
      conclusion := .criticalFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveCriticalResult,
      premises := [.smoothResult, .dislocationCalculation,
        .criticalCalculation],
      conclusion := .criticalResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyOrientationalCalculation,
      premises := [],
      conclusion := .orientationalCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .stateOrientationalExpectation,
      premises := [],
      conclusion := .orientationalExpectation, inference := .introduce,
      justification := .authorExpectation },
    { id := .deriveOrientationalResult,
      premises := [.dislocationResult, .orientationalCalculation,
        .orientationalExpectation],
      conclusion := .orientationalResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateSubstrateSetup, premises := [],
      conclusion := .substrateSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplySubstrateCalculation,
      premises := [],
      conclusion := .substrateCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveSubstrateResult,
      premises := [.substrateSetup, .dislocationResult,
        .substrateCalculation],
      conclusion := .substrateResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateScopeSetup, premises := [], conclusion := .scopeSetup,
      inference := .introduce, justification := .controlledApproximation },
    { id := .stateScopeAssessment,
      premises := [],
      conclusion := .scopeAssessment, inference := .obstruction,
      justification := .openObligation },
    { id := .retainScopedConclusion,
      premises := [.scopeSetup, .scopeAssessment],
      conclusion := .scopeResult, inference := .logicalComposition,
      justification := .paperDerivation }
  ]

def stepSources : StepId -> List SourceRef
  | .stateSmoothSetup =>
      [journalPage 121 "state the smooth triangular-solid scope"]
  | .supplySmoothCalculation =>
      [pageRange "pp. 121-122, eqs. (1)-(2)"
        "supply the continuum elastic and defect decomposition"
        .reconstructedStep]
  | .deriveSmoothResult =>
      [journalPage 122 "infer the bound-pair long-wavelength solid behavior"]
  | .supplyDislocationCalculation =>
      [journalPage 122 "supply recursion relations (3)-(5) to quadratic fugacity order"
        .reconstructedStep]
  | .retainDislocationFormula =>
      [journalPage 122
        "project equations (3)-(5) and the following K inverse relation from the retained recursion calculation"
        .reconstructedStep]
  | .stateDislocationBridge =>
      [journalPage 122 "interpret the unstable flow as pair unbinding"]
  | .deriveDislocationResult =>
      [journalPage 121 "collect the liquid-crystal phase consequences"]
  | .supplyCriticalCalculation =>
      [journalPage 122 "analyze the critical recursion flow"
        .reconstructedStep]
  | .retainCriticalFormula =>
      [journalPage 122
        "project K_c = 16 pi and equation (7) from the retained critical calculation"
        .reconstructedStep]
  | .deriveCriticalResult =>
      [journalPage 122 "collect essential behavior and elastic limits"]
  | .supplyOrientationalCalculation =>
      [pageRange "pp. 121-123, eqs. (8)-(9)"
        "calculate orientational stiffness and disclination consequences"
        .reconstructedStep]
  | .stateOrientationalExpectation =>
      [journalPage 121 "state the superfluid-universality expectation"]
  | .deriveOrientationalResult =>
      [journalPage 121 "combine calculated isotropic behavior with qualified expectations"]
  | .stateSubstrateSetup =>
      [journalPage 123 "introduce the weak commensurate substrate potential"]
  | .supplySubstrateCalculation =>
      [journalPage 123 "calculate substrate relevance and competing stability"
        .reconstructedStep]
  | .deriveSubstrateResult =>
      [journalPage 123 "collect the floating and epitaxial alternatives"]
  | .stateScopeSetup =>
      [journalPage 124 "state perturbative fugacity scope and self-consistency"]
  | .stateScopeAssessment =>
      [pageRange "pp. 121, 124"
        "retain deferred detail and unexcluded melting mechanisms"]
  | .retainScopedConclusion =>
      [journalPage 124 "conclude without claiming exclusivity"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def smoothRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .smoothSolid, kind := .boundDislocationElasticity,
    dependsOn := [],
    steps := [.stateSmoothSetup, .supplySmoothCalculation,
      .deriveSmoothResult],
    outputs := [.smoothSetup, .smoothCalculation, .smoothResult] }

def dislocationRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .dislocationUnbinding, kind := .dislocationFlowInstability,
    dependsOn := [.smoothSolid],
    steps := [.supplyDislocationCalculation, .retainDislocationFormula,
      .stateDislocationBridge, .deriveDislocationResult],
    outputs := [.dislocationCalculation, .dislocationFormula,
      .dislocationBridge, .dislocationResult] }

def criticalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .criticalBehavior, kind := .criticalRecursionAnalysis,
    dependsOn := [.dislocationUnbinding],
    steps := [.supplyCriticalCalculation, .retainCriticalFormula,
      .deriveCriticalResult],
    outputs := [.criticalCalculation, .criticalFormula,
      .criticalResult] }

def orientationalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .orientationalPhase, kind := .disclinationTransition,
    dependsOn := [.dislocationUnbinding],
    steps := [.supplyOrientationalCalculation,
      .stateOrientationalExpectation, .deriveOrientationalResult],
    outputs := [.orientationalCalculation, .orientationalExpectation,
      .orientationalResult] }

def substrateRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .periodicSubstrate, kind := .substrateLockingCompetition,
    dependsOn := [.smoothSolid, .dislocationUnbinding],
    steps := [.stateSubstrateSetup, .supplySubstrateCalculation,
      .deriveSubstrateResult],
    outputs := [.substrateSetup, .substrateCalculation, .substrateResult] }

def scopeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scopeAndAlternatives, kind := .perturbativeScopeAssessment,
    dependsOn := [],
    steps := [.stateScopeSetup, .stateScopeAssessment,
      .retainScopedConclusion],
    outputs := [.scopeSetup, .scopeAssessment, .scopeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [smoothRoute, dislocationRoute, criticalRoute,
    orientationalRoute, substrateRoute, scopeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Halperin-Nelson two-dimensional melting argument (1978)"
    sources :=
      [originalPaper "complete original article, journal pp. 121-124"
        .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .dislocationResult }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by
  decide

theorem argument_auditable : argument.auditable = true := by
  decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  decide

theorem routes_have_exact_predecessor_graph :
    smoothRoute.dependsOn = [] ∧
      dislocationRoute.dependsOn = [.smoothSolid] ∧
      criticalRoute.dependsOn = [.dislocationUnbinding] ∧
      orientationalRoute.dependsOn = [.dislocationUnbinding] ∧
      substrateRoute.dependsOn =
        [.smoothSolid, .dislocationUnbinding] ∧
      scopeRoute.dependsOn = [] := by
  decide

theorem source_contracts_and_expectations_are_premise_free :
    argument.stepRule? .supplySmoothCalculation =
        some ([], .smoothCalculation) /\
      argument.stepRule? .supplyDislocationCalculation =
        some ([], .dislocationCalculation) /\
      argument.stepRule? .stateDislocationBridge =
        some ([], .dislocationBridge) /\
      argument.stepRule? .supplyCriticalCalculation =
        some ([], .criticalCalculation) /\
      argument.stepRule? .supplyOrientationalCalculation =
        some ([], .orientationalCalculation) /\
      argument.stepRule? .stateOrientationalExpectation =
        some ([], .orientationalExpectation) /\
      argument.stepRule? .stateSubstrateSetup =
        some ([], .substrateSetup) /\
      argument.stepRule? .supplySubstrateCalculation =
        some ([], .substrateCalculation) /\
      argument.stepRule? .stateScopeAssessment =
        some ([], .scopeAssessment) := by
  decide

theorem result_steps_apply_exact_physical_predecessors :
    argument.stepRule? .deriveDislocationResult =
        some ([.smoothResult, .dislocationCalculation,
          .dislocationBridge], .dislocationResult) /\
      argument.stepRule? .deriveCriticalResult =
        some ([.smoothResult, .dislocationCalculation,
          .criticalCalculation], .criticalResult) /\
      argument.stepRule? .deriveOrientationalResult =
        some ([.dislocationResult, .orientationalCalculation,
          .orientationalExpectation], .orientationalResult) /\
      argument.stepRule? .deriveSubstrateResult =
        some ([.substrateSetup, .dislocationResult,
          .substrateCalculation], .substrateResult) := by
  decide

theorem formula_routes_expose_equations_three_through_five_and_seven :
    argument.stepRule? .retainDislocationFormula =
        some ([.smoothResult, .dislocationCalculation],
          .dislocationFormula) /\
      argument.stepRule? .retainCriticalFormula =
        some ([.smoothResult, .dislocationCalculation,
          .criticalCalculation], .criticalFormula) /\
      dislocationRoute.outputs =
        [.dislocationCalculation, .dislocationFormula,
          .dislocationBridge, .dislocationResult] /\
      criticalRoute.outputs =
        [.criticalCalculation, .criticalFormula, .criticalResult] := by
  decide

theorem scope_caveats_are_an_independent_route :
    scopeRoute.dependsOn = [] := by
  rfl

theorem dislocation_result_retains_controlled_fugacity_status :
    argument.ClaimReliesOnJustification
      .dislocationResult .controlledApproximation := by
  decide

theorem orientational_result_retains_author_expectation :
    argument.ClaimReliesOnJustification
      .orientationalResult .authorExpectation := by
  decide

theorem substrate_result_retains_controlled_approximation :
    argument.ClaimReliesOnJustification
      .substrateResult .controlledApproximation := by
  decide

theorem scope_result_retains_open_alternative_mechanisms :
    argument.ClaimReliesOnJustification
      .scopeResult .openObligation := by
  decide

end PhysicsLogic.Papers.HalperinNelson1978
