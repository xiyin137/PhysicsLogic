import PhysicsLogic.Logic.Route

/-!
# Young 1979 Source Map

This auxiliary module records provenance, paper order, and epistemic status
for Young's vector-Coulomb-gas melting argument. Physical semantics live in
`PhysicsLogic.Papers.Young1979`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Young1979

open PhysicsLogic.Logic

inductive Atom where
  | solidSetup
  | solidCalculation
  | solidResult
  | recursionLocalSetup
  | recursionSetup
  | recursionCalculation
  | recursionFormula
  | recursionResult
  | periodicSubstrateSetup
  | periodicSubstrateCalculation
  | periodicSubstrateResult
  | periodicSubstrateConsistencyBridge
  | periodicSubstrateConsistencyResult
  | flowCalculation
  | unbindingBridge
  | transitionResult
  | criticalCalculation
  | criticalFormula
  | criticalResult
  | scopeSetup
  | scopeAssessment
  | scopeResult
deriving DecidableEq, Repr

inductive ClaimId where
  | solidSetup
  | solidCalculation
  | solidResult
  | recursionLocalSetup
  | recursionSetup
  | recursionCalculation
  | recursionFormula
  | recursionResult
  | periodicSubstrateSetup
  | periodicSubstrateCalculation
  | periodicSubstrateResult
  | periodicSubstrateConsistencyBridge
  | periodicSubstrateConsistencyResult
  | flowCalculation
  | unbindingBridge
  | transitionResult
  | criticalCalculation
  | criticalFormula
  | criticalResult
  | scopeSetup
  | scopeAssessment
  | scopeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateSolidSetup
  | supplySolidCalculation
  | deriveSolidResult
  | stateRecursionLocalSetup
  | deriveRecursionSetup
  | supplyRecursionCalculation
  | retainRecursionFormula
  | deriveRecursionResult
  | statePeriodicSubstrateSetup
  | supplyPeriodicSubstrateCalculation
  | derivePeriodicSubstrateResult
  | statePeriodicSubstrateConsistencyBridge
  | derivePeriodicSubstrateConsistencyResult
  | supplyFlowCalculation
  | stateUnbindingBridge
  | deriveTransitionResult
  | supplyCriticalCalculation
  | retainCriticalFormula
  | deriveCriticalResult
  | retainScopeSetup
  | stateScopeAssessment
  | deriveScopeResult
deriving DecidableEq, Repr

inductive RouteId where
  | renormalizedSolid
  | selfConsistentRecursions
  | periodicSubstrateDerivation
  | periodicSubstrateConsistencyCheck
  | dislocationTransition
  | criticalBehavior
  | scopeAndCaveats
deriving DecidableEq, Repr

inductive RouteKind where
  | boundPairElasticity
  | vectorGasRenormalization
  | alternateSubstrateElasticity
  | recursionConsistencyCheck
  | defectFlowInterpretation
  | separatrixAndElasticResponse
  | approximationScopeAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "A. P. Young, Melting and the vector Coulomb gas in two dimensions, Physical Review B 19, 1855-1866 (1979)"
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
    paperClaim .solidSetup .solidSetup .setupPremise
      [pageRange "pp. 1855-1857"
        "select the triangular two-dimensional solid, continuum elasticity, vector Coulomb gas, integer unit Burgers components, vector neutrality, opposite-pair presence, core energy, logarithmic binding, positional entropy, pair screening, and bound-pair regime; retain nonnegative dipole-shell density and polarizability, susceptibility, dielectric response, and renormalized binding"],
    paperClaim .solidCalculation .solidCalculation .intermediate
      [pageRange "pp. 1855-1858, eqs. (4)-(19)"
        "calculate screening by bound dislocation pairs and renormalized long-distance elasticity"
        .reconstructedStep],
    paperClaim .solidResult .solidResult .mainConclusion
      [journalPage 1855
        "state power-law positional correlations and exact long-distance harmonic behavior with renormalized elastic constants below the transition"],
    paperClaim .recursionLocalSetup .recursionLocalSetup .setupPremise
      [pageRange "pp. 1857, 1860-1861"
        "retain unit Burgers vectors, assume dilute vector charges, and use the large-distance continuum approximation"],
    paperClaim .recursionSetup .recursionSetup .intermediate
      [pageRange "pp. 1855-1857, 1860-1861"
        "combine the selected triangular vector-gas solid with the dilute unit-charge continuum scope"
        .reconstructedStep],
    paperClaim .recursionCalculation .recursionCalculation .intermediate
      [pageRange "pp. 1858-1863, eqs. (20)-(25), (48)-(76)"
        "make coupling and fugacity screening self-consistent and derive physical and general vector-gas recursions"
        .reconstructedStep],
    paperClaim .recursionFormula .recursionFormula .intermediate
      [journalPage 1859
        "equations (25a)-(25b) retain genuine angular-integral I_0 and I_1, nonzero fugacity y, and the triangular-only quadratic term 2 pi I_0(pi K)y^2"],
    paperClaim .recursionResult .recursionResult .intermediate
      [pageRange "pp. 1859, 1863"
        "unit triangular Burgers vectors (1,0)+(0,-1)=(1,-1) fuse to a third unit vector; square vectors (1,0)+(0,1) have squared length 2 and no quadratic fusion channel"],
    paperClaim .periodicSubstrateSetup .periodicSubstrateSetup .setupPremise
      [pageRange "pp. 1856, 1865"
        "select the orientationally biased but translation-unpinned periodic-substrate model with three elastic constants and unequal radial and angular interactions"],
    paperClaim .periodicSubstrateCalculation
        .periodicSubstrateCalculation .intermediate
      [pageRange "pp. 1865-1866, eqs. (B1)-(B10)"
        "derive recursion equations from the three-elastic-constant substrate elasticity theory"
        .reconstructedStep],
    paperClaim .periodicSubstrateResult .periodicSubstrateResult .intermediate
      [journalPage 1866
        "obtain substrate recursion relations for the elastic constants"],
    paperClaim .periodicSubstrateConsistencyBridge
        .periodicSubstrateConsistencyBridge .intermediate
      [pageRange "pp. 1856, 1863, 1866"
        "compare the alternative substrate derivation with the general vector-gas equations"
        .reconstructedStep],
    paperClaim .periodicSubstrateConsistencyResult
        .periodicSubstrateConsistencyResult .mainConclusion
      [pageRange "pp. 1856, 1866"
        "state that the two derivations give identical recursion results"],
    paperClaim .flowCalculation .flowCalculation .intermediate
      [pageRange "pp. 1859-1860, 1863-1864"
        "analyze stable and unstable recursion trajectories and the vanishing renormalized coupling"
        .reconstructedStep],
    paperClaim .unbindingBridge .unbindingBridge .intermediate
      [pageRange "pp. 1855-1856, 1859"
        "interpret divergent screening and vanishing shear resistance as free-dislocation unbinding"],
    paperClaim .transitionResult .transitionResult .mainConclusion
      [pageRange "pp. 1855, 1859, 1864"
        "obtain the nonrigid phase above the transition with exponential positional and power-law angular correlations"],
    paperClaim .criticalCalculation .criticalCalculation .intermediate
      [pageRange "pp. 1859-1864, eqs. (26)-(47), (77)-(81)"
        "analyze the critical separatrix and elastic-response recursions"
        .reconstructedStep],
    paperClaim .criticalFormula .criticalFormula .intermediate
      [journalPage 1859
        "retain equations (26a)-(29) for reduced variables, coefficient, near-critical flow, and separatrix"],
    paperClaim .criticalResult .criticalResult .mainConclusion
      [pageRange "pp. 1860, 1863-1864"
        "the equal-radial/angular-force physical exponent is nu = 0.3696...; vacancy and interstitial contributions make the true bulk modulus different from the computed dislocation-only B_R without determining the correction sign"],
    paperClaim .scopeSetup .scopeSetup .setupPremise
      [pageRange "pp. 1860-1861"
        "retain the dilute-charge and continuum approximations used by the recursion calculation"],
    paperClaim .scopeAssessment .scopeAssessment .intermediate
      [pageRange "pp. 1855, 1864-1865"
        "record square-lattice incompleteness, density caveat, possible alternate flow, and restricted solid-side scope"],
    paperClaim .scopeResult .scopeResult .mainConclusion
      [pageRange "pp. 1855, 1864"
        "restrict the calculation to T <= T_c, leave the later disclination transition unanalyzed, and do not exclude competing first-order melting"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateSolidSetup, premises := [], conclusion := .solidSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplySolidCalculation, premises := [],
      conclusion := .solidCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveSolidResult,
      premises := [.solidSetup, .solidCalculation],
      conclusion := .solidResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateRecursionLocalSetup, premises := [],
      conclusion := .recursionLocalSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .deriveRecursionSetup,
      premises := [.solidSetup, .recursionLocalSetup],
      conclusion := .recursionSetup, inference := .logicalComposition,
      justification := .controlledApproximation },
    { id := .supplyRecursionCalculation, premises := [],
      conclusion := .recursionCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .retainRecursionFormula,
      premises := [.recursionSetup, .recursionCalculation],
      conclusion := .recursionFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveRecursionResult,
      premises := [.recursionSetup, .recursionCalculation],
      conclusion := .recursionResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .statePeriodicSubstrateSetup, premises := [],
      conclusion := .periodicSubstrateSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyPeriodicSubstrateCalculation,
      premises := [],
      conclusion := .periodicSubstrateCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .derivePeriodicSubstrateResult,
      premises := [.periodicSubstrateSetup, .periodicSubstrateCalculation],
      conclusion := .periodicSubstrateResult,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .statePeriodicSubstrateConsistencyBridge, premises := [],
      conclusion := .periodicSubstrateConsistencyBridge,
      inference := .introduce, justification := .paperDerivation },
    { id := .derivePeriodicSubstrateConsistencyResult,
      premises := [.recursionResult, .periodicSubstrateResult,
        .periodicSubstrateConsistencyBridge],
      conclusion := .periodicSubstrateConsistencyResult,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .supplyFlowCalculation, premises := [],
      conclusion := .flowCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .stateUnbindingBridge, premises := [],
      conclusion := .unbindingBridge, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveTransitionResult,
      premises := [.recursionResult, .flowCalculation, .unbindingBridge],
      conclusion := .transitionResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyCriticalCalculation, premises := [],
      conclusion := .criticalCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .retainCriticalFormula,
      premises := [.recursionResult, .criticalCalculation],
      conclusion := .criticalFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveCriticalResult,
      premises := [.recursionResult, .criticalCalculation],
      conclusion := .criticalResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainScopeSetup, premises := [.recursionSetup],
      conclusion := .scopeSetup, inference := .logicalComposition,
      justification := .controlledApproximation },
    { id := .stateScopeAssessment,
      premises := [],
      conclusion := .scopeAssessment, inference := .obstruction,
      justification := .openObligation },
    { id := .deriveScopeResult,
      premises := [.scopeSetup, .scopeAssessment],
      conclusion := .scopeResult, inference := .logicalComposition,
      justification := .paperDerivation }
  ]

def stepSources : StepId -> List SourceRef
  | .stateSolidSetup =>
      [pageRange "pp. 1855-1857"
        "state the triangular-solid model with integer Burgers components, vector neutrality, and opposite-pair presence, core energy, logarithmic binding, positional entropy, and pair screening"]
  | .supplySolidCalculation =>
      [pageRange "pp. 1855-1858" "supply bound-pair screening"
        .reconstructedStep]
  | .deriveSolidResult =>
      [journalPage 1855 "infer the renormalized long-distance solid"]
  | .stateRecursionLocalSetup =>
      [pageRange "pp. 1857, 1860-1861"
        "state dilute unit-charge continuum scope"]
  | .deriveRecursionSetup =>
      [pageRange "pp. 1855-1857, 1860-1861"
        "combine the selected solid model with the recursion scope"
        .reconstructedStep]
  | .supplyRecursionCalculation =>
      [pageRange "pp. 1858-1863" "derive the recursion systems"
        .reconstructedStep]
  | .retainRecursionFormula =>
      [journalPage 1859
        "project the selected triangular-lattice equations (25a)-(25b) from the retained recursion calculation"
        .reconstructedStep]
  | .deriveRecursionResult =>
      [pageRange "pp. 1859, 1863" "collect physical and general recursions"]
  | .statePeriodicSubstrateSetup =>
      [pageRange "pp. 1856, 1865"
        "state the orientationally biased unpinned three-constant substrate setup"]
  | .supplyPeriodicSubstrateCalculation =>
      [pageRange "pp. 1865-1866"
        "derive substrate recursions from three-constant elasticity"
        .reconstructedStep]
  | .derivePeriodicSubstrateResult =>
      [journalPage 1866 "collect the substrate recursion result"]
  | .statePeriodicSubstrateConsistencyBridge =>
      [pageRange "pp. 1856, 1863, 1866"
        "state the comparison with the vector-gas method"
        .reconstructedStep]
  | .derivePeriodicSubstrateConsistencyResult =>
      [pageRange "pp. 1856, 1866"
        "conclude that the two recursion derivations agree"]
  | .supplyFlowCalculation =>
      [pageRange "pp. 1859-1860, 1863-1864"
        "supply the stable and unstable flow analysis"
        .reconstructedStep]
  | .stateUnbindingBridge =>
      [pageRange "pp. 1855-1856, 1859"
        "identify divergent screening with free dislocations and lost shear"]
  | .deriveTransitionResult =>
      [journalPage 1864 "collect the transition out of the solid"]
  | .supplyCriticalCalculation =>
      [pageRange "pp. 1859-1864" "supply separatrix and elastic calculations"
        .reconstructedStep]
  | .retainCriticalFormula =>
      [journalPage 1859
        "project equations (26a)-(29) from the retained critical calculation"
        .reconstructedStep]
  | .deriveCriticalResult =>
      [pageRange "pp. 1860, 1863-1864"
        "collect critical exponent and elastic conclusions"]
  | .retainScopeSetup =>
      [pageRange "pp. 1860-1861" "retain the recursion approximation scope"]
  | .stateScopeAssessment =>
      [pageRange "pp. 1855, 1864-1865"
        "record caveats and possible alternate behavior"]
  | .deriveScopeResult =>
      [journalPage 1864 "conclude only for the transition out of the solid"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def solidRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .renormalizedSolid, kind := .boundPairElasticity,
    dependsOn := [],
    steps := [.stateSolidSetup, .supplySolidCalculation,
      .deriveSolidResult],
    outputs := [.solidSetup, .solidCalculation, .solidResult] }

def recursionRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .selfConsistentRecursions, kind := .vectorGasRenormalization,
    dependsOn := [.renormalizedSolid],
    steps := [.stateRecursionLocalSetup, .deriveRecursionSetup,
      .supplyRecursionCalculation, .retainRecursionFormula,
      .deriveRecursionResult],
    outputs := [.recursionLocalSetup, .recursionSetup,
      .recursionCalculation, .recursionFormula, .recursionResult] }

def periodicSubstrateDerivationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .periodicSubstrateDerivation,
    kind := .alternateSubstrateElasticity,
    dependsOn := [],
    steps := [.statePeriodicSubstrateSetup,
      .supplyPeriodicSubstrateCalculation,
      .derivePeriodicSubstrateResult],
    outputs := [.periodicSubstrateSetup,
      .periodicSubstrateCalculation, .periodicSubstrateResult] }

def periodicSubstrateConsistencyRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .periodicSubstrateConsistencyCheck,
    kind := .recursionConsistencyCheck,
    dependsOn := [.selfConsistentRecursions,
      .periodicSubstrateDerivation],
    steps := [.statePeriodicSubstrateConsistencyBridge,
      .derivePeriodicSubstrateConsistencyResult],
    outputs := [.periodicSubstrateConsistencyBridge,
      .periodicSubstrateConsistencyResult] }

def transitionRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .dislocationTransition, kind := .defectFlowInterpretation,
    dependsOn := [.selfConsistentRecursions],
    steps := [.supplyFlowCalculation, .stateUnbindingBridge,
      .deriveTransitionResult],
    outputs := [.flowCalculation, .unbindingBridge, .transitionResult] }

def criticalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .criticalBehavior, kind := .separatrixAndElasticResponse,
    dependsOn := [.selfConsistentRecursions],
    steps := [.supplyCriticalCalculation, .retainCriticalFormula,
      .deriveCriticalResult],
    outputs := [.criticalCalculation, .criticalFormula, .criticalResult] }

def scopeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scopeAndCaveats, kind := .approximationScopeAssessment,
    dependsOn := [.selfConsistentRecursions],
    steps := [.retainScopeSetup, .stateScopeAssessment, .deriveScopeResult],
    outputs := [.scopeSetup, .scopeAssessment, .scopeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [solidRoute, recursionRoute, periodicSubstrateDerivationRoute,
    periodicSubstrateConsistencyRoute, transitionRoute, criticalRoute,
    scopeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Young vector-Coulomb-gas melting argument (1979)"
    sources :=
      [originalPaper "complete original article, journal pp. 1855-1866"
        .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .transitionResult }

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
    solidRoute.dependsOn = [] /\
      recursionRoute.dependsOn = [.renormalizedSolid] /\
      periodicSubstrateDerivationRoute.dependsOn = [] /\
      periodicSubstrateConsistencyRoute.dependsOn =
        [.selfConsistentRecursions, .periodicSubstrateDerivation] /\
      transitionRoute.dependsOn = [.selfConsistentRecursions] /\
      criticalRoute.dependsOn = [.selfConsistentRecursions] /\
      scopeRoute.dependsOn = [.selfConsistentRecursions] := by
  native_decide

theorem early_source_contracts_and_local_data_are_independent_hypotheses :
    argument.stepRule? .stateSolidSetup =
        some ([], .solidSetup) /\
      argument.stepRule? .supplySolidCalculation =
        some ([], .solidCalculation) /\
      argument.stepRule? .stateRecursionLocalSetup =
        some ([], .recursionLocalSetup) /\
      argument.stepRule? .supplyRecursionCalculation =
        some ([], .recursionCalculation) /\
      argument.stepRule? .statePeriodicSubstrateSetup =
        some ([], .periodicSubstrateSetup) /\
      argument.stepRule? .supplyPeriodicSubstrateCalculation =
        some ([], .periodicSubstrateCalculation) := by
  native_decide

theorem late_source_contracts_are_independent_hypotheses :
    argument.stepRule? .statePeriodicSubstrateConsistencyBridge =
        some ([], .periodicSubstrateConsistencyBridge) /\
      argument.stepRule? .supplyFlowCalculation =
        some ([], .flowCalculation) /\
      argument.stepRule? .stateUnbindingBridge =
        some ([], .unbindingBridge) /\
      argument.stepRule? .supplyCriticalCalculation =
        some ([], .criticalCalculation) /\
      argument.stepRule? .stateScopeAssessment =
        some ([], .scopeAssessment) := by
  native_decide

theorem early_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveSolidResult =
        some ([.solidSetup, .solidCalculation], .solidResult) /\
      argument.stepRule? .deriveRecursionSetup =
        some ([.solidSetup, .recursionLocalSetup], .recursionSetup) /\
      argument.stepRule? .deriveRecursionResult =
        some ([.recursionSetup, .recursionCalculation],
          .recursionResult) /\
      argument.stepRule? .derivePeriodicSubstrateResult =
        some ([.periodicSubstrateSetup, .periodicSubstrateCalculation],
          .periodicSubstrateResult) := by
  native_decide

theorem formula_routes_expose_equations_twenty_five_through_twenty_nine :
    argument.stepRule? .retainRecursionFormula =
        some ([.recursionSetup, .recursionCalculation],
          .recursionFormula) /\
      argument.stepRule? .retainCriticalFormula =
        some ([.recursionResult, .criticalCalculation],
          .criticalFormula) /\
      recursionRoute.outputs =
        [.recursionLocalSetup, .recursionSetup, .recursionCalculation,
          .recursionFormula, .recursionResult] /\
      criticalRoute.outputs =
        [.criticalCalculation, .criticalFormula, .criticalResult] := by
  decide

theorem late_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .derivePeriodicSubstrateConsistencyResult =
        some ([.recursionResult, .periodicSubstrateResult,
          .periodicSubstrateConsistencyBridge],
          .periodicSubstrateConsistencyResult) /\
      argument.stepRule? .deriveTransitionResult =
        some ([.recursionResult, .flowCalculation, .unbindingBridge],
          .transitionResult) /\
      argument.stepRule? .deriveCriticalResult =
        some ([.recursionResult, .criticalCalculation],
          .criticalResult) /\
      argument.stepRule? .retainScopeSetup =
        some ([.recursionSetup], .scopeSetup) /\
      argument.stepRule? .deriveScopeResult =
        some ([.scopeSetup, .scopeAssessment], .scopeResult) := by
  native_decide

theorem recursion_result_retains_controlled_approximation :
    argument.ClaimReliesOnJustification
      .recursionResult .controlledApproximation := by
  decide

theorem transition_result_retains_interpretive_bridge :
    argument.ClaimReliesOnJustification
      .transitionResult .interpretiveInference := by
  decide

theorem critical_result_retains_deferred_calculation :
    argument.ClaimReliesOnJustification
      .criticalResult .deferredCalculation := by
  decide

theorem periodic_substrate_result_retains_controlled_calculation :
    argument.ClaimReliesOnJustification
      .periodicSubstrateResult .controlledApproximation := by
  decide

theorem periodic_substrate_consistency_retains_controlled_calculation :
    argument.ClaimReliesOnJustification
      .periodicSubstrateConsistencyResult .controlledApproximation := by
  decide

theorem scope_result_retains_open_high_density_alternative :
    argument.ClaimReliesOnJustification
      .scopeResult .openObligation := by
  decide

theorem periodic_substrate_derivation_route_is_independent :
    periodicSubstrateDerivationRoute.dependsOn = [] := by
  rfl

theorem periodic_substrate_consistency_compares_independent_routes :
    periodicSubstrateConsistencyRoute.dependsOn =
      [.selfConsistentRecursions, .periodicSubstrateDerivation] := by
  rfl

theorem scope_route_does_not_require_transition_or_critical_results :
    scopeRoute.dependsOn = [.selfConsistentRecursions] := by
  rfl

end PhysicsLogic.Papers.Young1979
