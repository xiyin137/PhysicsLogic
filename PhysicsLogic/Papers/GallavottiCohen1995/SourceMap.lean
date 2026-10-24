import PhysicsLogic.Logic.Route

/-!
# Source Map for Gallavotti and Cohen 1995

This auxiliary graph records the order, provenance, and epistemic status of
the original argument.  It does not replace the proposition-valued paper
semantics or their checked route realizations.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.GallavottiCohen1995

open PhysicsLogic.Logic

inductive Atom where
  | dynamicalSetup
  | meanPositivityStatus
  | attractorCalculation
  | establishedDynamics
  | chaoticSetup
  | chaoticAssessment
  | establishedChaoticHypothesis
  | srbSetup
  | markovCalculation
  | establishedSrbConstruction
  | fluctuationSetup
  | reversalRatioCalculation
  | printedLeadingProbabilityRatioFormula
  | finiteAndLongTimeBridge
  | establishedFluctuationSymmetry
  | comparisonSetup
  | comparisonCalculation
  | establishedNumericalComparison
  | scopeCalculation
  | establishedScopeAssessment
  | completeResult
deriving DecidableEq, Repr

inductive ClaimId where
  | dynamicsSetup
  | meanPositivityStatus
  | attractorCalculation
  | dynamicsResult
  | chaoticSetup
  | chaoticAssessment
  | chaoticResult
  | srbSetup
  | markovCalculation
  | srbResult
  | fluctuationSetup
  | ratioCalculation
  | leadingRatioFormula
  | finiteLongTimeBridge
  | fluctuationResult
  | comparisonSetup
  | comparisonCalculation
  | comparisonResult
  | scopeCalculation
  | scopeResult
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateDynamicsSetup
  | stateMeanPositivityStatus
  | calculateAttractor
  | establishDynamics
  | stateChaoticSetup
  | assessChaoticHypothesis
  | establishChaoticHypothesis
  | stateSrbSetup
  | calculateMarkovEnsemble
  | establishSrbConstruction
  | stateFluctuationSetup
  | calculateReversalRatio
  | retainPrintedLeadingRatioFormula
  | stateFiniteAndLongTimeBridge
  | establishFluctuationSymmetry
  | stateComparisonSetup
  | calculateComparison
  | establishNumericalComparison
  | calculateScope
  | establishScopeAssessment
  | combineCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | dissipativeReversibleDynamics
  | chaoticHypothesis
  | srbConstruction
  | fluctuationSymmetry
  | numericalComparison
  | scopeAssessment
  | completeAssessment
deriving DecidableEq, Repr

inductive RouteKind where
  | thermostattedPhaseContraction
  | unprovedHyperbolicModelingHypothesis
  | importedSrbMarkovConstruction
  | timeReversedLongTimeProbabilityRatio
  | priorSimulationComparison
  | boundedCorrectionAndExtensionScope
  | scopedSynthesis
deriving DecidableEq, Repr

def originalPaper
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "G. Gallavotti and E. G. D. Cohen, Dynamical Ensembles in Nonequilibrium Statistical Mechanics, Physical Review Letters 74 (1995) 2694-2697"
    locator := "journal p. " ++ toString page ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .dynamicsSetup .dynamicalSetup .setupPremise
      [originalPaper 2694
        "select a many-particle thermostatted shearing fluid in a nonequilibrium stationary state"
        .normalizedStatement],
    paperClaim .meanPositivityStatus .meanPositivityStatus .evidence
      [originalPaper 2695
        "state property (A), positive average phase contraction",
       originalPaper 2697
        "footnote [16] says positive invariant mean contraction rests on numerical trajectory evidence rather than a mathematical establishment"],
    paperClaim .attractorCalculation .attractorCalculation .intermediate
      [originalPaper 2695
        "use positive average phase contraction to identify an attracting invariant set carrying asymptotic statistics"
        .reconstructedStep],
    paperClaim .dynamicsResult .establishedDynamics .mainConclusion
      [originalPaper 2695
        "retain dissipation and time-reversal invariance as separate properties (A) and (B)",
       originalPaper 2697
        "retain footnote [16]'s numerical sample and uncertainty without turning finite positive contraction evidence into a proved invariant mean"],

    paperClaim .chaoticSetup .chaoticSetup .setupPremise
      [originalPaper 2695
        "apply Ruelle's principle to the selected many-particle fluid"
        .normalizedStatement],
    paperClaim .chaoticAssessment .chaoticAssessment .intermediate
      [originalPaper 2695
        "assume the attractor behaves as a hyperbolic system with stable and unstable manifolds and negligible large-system corrections"],
    paperClaim .chaoticResult .establishedChaoticHypothesis .mainConclusion
      [originalPaper 2695
        "explicitly identify this assumption, rather than a proof of hyperbolicity, as the interpretation of Ruelle's principle"],

    paperClaim .srbSetup .srbSetup .setupPremise
      [originalPaper 2695
        "invoke the Anosov/Sinai/Ruelle/Bowen results for hyperbolic systems"
        .normalizedStatement],
    paperClaim .markovCalculation .markovCalculation .intermediate
      [originalPaper 2695
        "retain equations (2)-(3) as the finite inverse-unstable-product weight and normalized SRB average while treating the Markov refinement and limiting theorem as imported mathematics"
        .reconstructedStep],
    paperClaim .srbResult .establishedSrbConstruction .mainConclusion
      [originalPaper 2695
        "represent the asymptotic statistics by the SRB-weight limit while retaining the selected finite equations (2)-(3) readout"],

    paperClaim .fluctuationSetup .fluctuationSetup .setupPremise
      [originalPaper 2696
        "select opposite entropy-production fluctuations over a long observation interval and their SRB probabilities"
        .normalizedStatement],
    paperClaim .ratioCalculation .reversalRatioCalculation .intermediate
      [originalPaper 2696
        "pair time-reversed Markov tiles, compare stable and unstable Jacobians, and bound the angular correction"],
    paperClaim .leadingRatioFormula
      .printedLeadingProbabilityRatioFormula .intermediate
      [originalPaper 2696
        "retain the positive-to-negative probability ratio as a bounded factor times exp[p (2N-2) <sigma> tau t0], with the factor bounded by tau- and p-independent positive constants"],
    paperClaim .finiteLongTimeBridge .finiteAndLongTimeBridge .intermediate
      [originalPaper 2696
        "require a dynamically realized negative-production tile with positive actual weight and its long-time suppression separately from the formal bounded leading-order probability ratio"
        .reconstructedStep],
    paperClaim .fluctuationResult .establishedFluctuationSymmetry .mainConclusion
      [originalPaper 2696
        "derive a probability ratio with a linear odd part to leading order at long time"],

    paperClaim .comparisonSetup .comparisonSetup .setupPremise
      [originalPaper 2694
        "take the earlier strongly sheared-fluid computer experiment as the selected test"],
    paperClaim .comparisonCalculation .comparisonCalculation .intermediate
      [originalPaper 2696
        "compare the calculated slope with the observed logarithmic probability ratio"],
    paperClaim .comparisonResult .establishedNumericalComparison .evidence
      [originalPaper 2696
        "report numerical slope agreement without inferring stable, unstable, and transverse hyperbolicity of the selected shearing-fluid dynamics"],

    paperClaim .scopeCalculation .scopeCalculation .intermediate
      [originalPaper 2696
        "retain an observation-time-independent bounded factor and leading-order long-time accuracy"
        .normalizedStatement],
    paperClaim .scopeResult .establishedScopeAssessment .mainConclusion
      [originalPaper 2696
        "propose, rather than establish, an extension to reversible fluid dynamics"],

    paperClaim .completeResult .completeResult .mainConclusion
      [originalPaper 2694 "program and selected shearing-fluid model",
       originalPaper 2695 "chaotic hypothesis and SRB construction",
       originalPaper 2696 "fluctuation prediction, comparison, and scope"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateDynamicsSetup, premises := [],
      conclusion := .dynamicsSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateMeanPositivityStatus, premises := [],
      conclusion := .meanPositivityStatus, inference := .evidentialSupport,
      justification := .deferredCalculation },
    { id := .calculateAttractor, premises := [],
      conclusion := .attractorCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .establishDynamics,
      premises := [.dynamicsSetup, .meanPositivityStatus,
        .attractorCalculation],
      conclusion := .dynamicsResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateChaoticSetup, premises := [],
      conclusion := .chaoticSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .assessChaoticHypothesis, premises := [],
      conclusion := .chaoticAssessment, inference := .approximation,
      justification := .conjecture },
    { id := .establishChaoticHypothesis,
      premises := [.dynamicsResult, .chaoticSetup, .chaoticAssessment],
      conclusion := .chaoticResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .stateSrbSetup, premises := [],
      conclusion := .srbSetup, inference := .introduce,
      justification := .importedResult },
    { id := .calculateMarkovEnsemble, premises := [],
      conclusion := .markovCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .establishSrbConstruction,
      premises := [.chaoticResult, .srbSetup, .markovCalculation],
      conclusion := .srbResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateFluctuationSetup, premises := [],
      conclusion := .fluctuationSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .calculateReversalRatio, premises := [],
      conclusion := .ratioCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainPrintedLeadingRatioFormula,
      premises := [.srbResult, .fluctuationSetup, .ratioCalculation],
      conclusion := .leadingRatioFormula,
      inference := .logicalComposition,
      justification := .controlledApproximation },
    { id := .stateFiniteAndLongTimeBridge, premises := [],
      conclusion := .finiteLongTimeBridge, inference := .approximation,
      justification := .controlledApproximation },
    { id := .establishFluctuationSymmetry,
      premises := [.srbResult, .fluctuationSetup, .ratioCalculation,
        .finiteLongTimeBridge],
      conclusion := .fluctuationResult, inference := .logicalComposition,
      justification := .controlledApproximation },

    { id := .stateComparisonSetup, premises := [],
      conclusion := .comparisonSetup, inference := .introduce,
      justification := .importedResult },
    { id := .calculateComparison, premises := [],
      conclusion := .comparisonCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .establishNumericalComparison,
      premises := [.fluctuationResult, .comparisonSetup,
        .comparisonCalculation],
      conclusion := .comparisonResult, inference := .evidentialSupport,
      justification := .interpretiveInference },

    { id := .calculateScope, premises := [],
      conclusion := .scopeCalculation, inference := .approximation,
      justification := .controlledApproximation },
    { id := .establishScopeAssessment,
      premises := [.chaoticResult, .fluctuationResult, .comparisonResult,
        .scopeCalculation],
      conclusion := .scopeResult, inference := .logicalComposition,
      justification := .authorExpectation },

    { id := .combineCompleteResult,
      premises := [.dynamicsResult, .chaoticResult, .srbResult,
        .fluctuationResult, .comparisonResult, .scopeResult],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .logicalRule }
  ]

def stepSources : StepId -> List SourceRef
  | .stateDynamicsSetup => [originalPaper 2694 "SLLOD shearing-fluid model"]
  | .stateMeanPositivityStatus =>
      [originalPaper 2697 "footnote [16] numerical support for positivity"]
  | .calculateAttractor => [originalPaper 2695 "property (A)"]
  | .establishDynamics => [originalPaper 2695 "properties (A) and (B)"]
  | .stateChaoticSetup => [originalPaper 2695 "Ruelle principle"]
  | .assessChaoticHypothesis => [originalPaper 2695 "assumption (C)"]
  | .establishChaoticHypothesis => [originalPaper 2695 "interpretation of R"]
  | .stateSrbSetup => [originalPaper 2695 "imported hyperbolic-system results"]
  | .calculateMarkovEnsemble => [originalPaper 2695 "equations (2)-(3)"]
  | .establishSrbConstruction => [originalPaper 2695 "SRB limit"]
  | .stateFluctuationSetup => [originalPaper 2696 "opposite fluctuation intervals"]
  | .calculateReversalRatio => [originalPaper 2696 "equations (4)-(5)"]
  | .retainPrintedLeadingRatioFormula =>
      [originalPaper 2696
        "bounded-factor leading probability ratio after equation (5)"]
  | .stateFiniteAndLongTimeBridge =>
      [originalPaper 2696
        "finite negative fluctuations, bounded correction, and long-time suppression"]
  | .establishFluctuationSymmetry => [originalPaper 2696 "leading linear ratio"]
  | .stateComparisonSetup => [originalPaper 2694 "selected prior experiment"]
  | .calculateComparison => [originalPaper 2696 "slope comparison"]
  | .establishNumericalComparison => [originalPaper 2696 "key linearity test"]
  | .calculateScope => [originalPaper 2696 "bounded correction"]
  | .establishScopeAssessment => [originalPaper 2696 "fluid extension proposal"]
  | .combineCompleteResult => [originalPaper 2694 "paper program", originalPaper 2697 "closing qualifications"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Dynamical Ensembles in Nonequilibrium Statistical Mechanics (1995)"
    sources := [originalPaper 2694 "complete original paper, pp. 2694-2697"]
    claims := claims
    steps := steps
    mainConclusion := .completeResult }

def dynamicsRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .dissipativeReversibleDynamics,
    kind := .thermostattedPhaseContraction, dependsOn := [],
    steps := [.stateDynamicsSetup, .stateMeanPositivityStatus,
      .calculateAttractor, .establishDynamics],
    outputs := [.dynamicsResult] }

def chaoticRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .chaoticHypothesis, kind := .unprovedHyperbolicModelingHypothesis,
    dependsOn := [.dissipativeReversibleDynamics],
    steps := [.stateChaoticSetup, .assessChaoticHypothesis,
      .establishChaoticHypothesis], outputs := [.chaoticResult] }

def srbRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .srbConstruction, kind := .importedSrbMarkovConstruction,
    dependsOn := [.chaoticHypothesis],
    steps := [.stateSrbSetup, .calculateMarkovEnsemble,
      .establishSrbConstruction], outputs := [.srbResult] }

def fluctuationRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .fluctuationSymmetry,
    kind := .timeReversedLongTimeProbabilityRatio,
    dependsOn := [.srbConstruction],
    steps := [.stateFluctuationSetup, .calculateReversalRatio,
      .retainPrintedLeadingRatioFormula,
      .stateFiniteAndLongTimeBridge,
      .establishFluctuationSymmetry],
    outputs := [.fluctuationResult, .leadingRatioFormula] }

def comparisonRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .numericalComparison, kind := .priorSimulationComparison,
    dependsOn := [.fluctuationSymmetry],
    steps := [.stateComparisonSetup, .calculateComparison,
      .establishNumericalComparison], outputs := [.comparisonResult] }

def scopeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scopeAssessment, kind := .boundedCorrectionAndExtensionScope,
    dependsOn := [.chaoticHypothesis, .fluctuationSymmetry,
      .numericalComparison],
    steps := [.calculateScope, .establishScopeAssessment],
    outputs := [.scopeResult] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeAssessment, kind := .scopedSynthesis,
    dependsOn := [.dissipativeReversibleDynamics, .chaoticHypothesis,
      .srbConstruction, .fluctuationSymmetry, .numericalComparison,
      .scopeAssessment],
    steps := [.combineCompleteResult], outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [dynamicsRoute, chaoticRoute, srbRoute, fluctuationRoute, comparisonRoute,
    scopeRoute, completeRoute]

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
    dynamicsRoute.dependsOn = [] ∧
      chaoticRoute.dependsOn = [.dissipativeReversibleDynamics] ∧
      srbRoute.dependsOn = [.chaoticHypothesis] ∧
      fluctuationRoute.dependsOn = [.srbConstruction] ∧
      comparisonRoute.dependsOn = [.fluctuationSymmetry] ∧
      scopeRoute.dependsOn =
        [.chaoticHypothesis, .fluctuationSymmetry,
          .numericalComparison] ∧
      completeRoute.dependsOn =
        [.dissipativeReversibleDynamics, .chaoticHypothesis,
          .srbConstruction, .fluctuationSymmetry,
          .numericalComparison, .scopeAssessment] := by
  native_decide

theorem downstream_setups_are_local_to_their_routes :
    argument.stepRule? .stateChaoticSetup =
        some ([], .chaoticSetup) ∧
      argument.stepRule? .stateSrbSetup =
        some ([], .srbSetup) ∧
      argument.stepRule? .stateFluctuationSetup =
        some ([], .fluctuationSetup) ∧
      argument.stepRule? .stateComparisonSetup =
        some ([], .comparisonSetup) := by
  native_decide

theorem early_source_contracts_are_premise_free :
    argument.stepRule? .stateDynamicsSetup =
        some ([], .dynamicsSetup) ∧
      argument.stepRule? .stateMeanPositivityStatus =
        some ([], .meanPositivityStatus) ∧
      argument.stepRule? .calculateAttractor =
        some ([], .attractorCalculation) ∧
      argument.stepRule? .stateChaoticSetup =
        some ([], .chaoticSetup) ∧
      argument.stepRule? .assessChaoticHypothesis =
        some ([], .chaoticAssessment) ∧
      argument.stepRule? .stateSrbSetup =
        some ([], .srbSetup) ∧
      argument.stepRule? .calculateMarkovEnsemble =
        some ([], .markovCalculation) := by
  native_decide

theorem late_source_contracts_are_premise_free :
    argument.stepRule? .stateFluctuationSetup =
        some ([], .fluctuationSetup) ∧
      argument.stepRule? .calculateReversalRatio =
        some ([], .ratioCalculation) ∧
      argument.stepRule? .stateFiniteAndLongTimeBridge =
        some ([], .finiteLongTimeBridge) ∧
      argument.stepRule? .stateComparisonSetup =
        some ([], .comparisonSetup) ∧
      argument.stepRule? .calculateComparison =
        some ([], .comparisonCalculation) ∧
      argument.stepRule? .calculateScope =
        some ([], .scopeCalculation) := by
  native_decide

theorem result_steps_apply_exact_physical_predecessors :
    argument.stepRule? .establishDynamics =
        some ([.dynamicsSetup, .meanPositivityStatus,
          .attractorCalculation], .dynamicsResult) ∧
      argument.stepRule? .establishChaoticHypothesis =
        some ([.dynamicsResult, .chaoticSetup, .chaoticAssessment],
          .chaoticResult) ∧
      argument.stepRule? .establishSrbConstruction =
        some ([.chaoticResult, .srbSetup, .markovCalculation],
          .srbResult) ∧
      argument.stepRule? .retainPrintedLeadingRatioFormula =
        some ([.srbResult, .fluctuationSetup, .ratioCalculation],
          .leadingRatioFormula) ∧
      argument.stepRule? .establishFluctuationSymmetry =
        some ([.srbResult, .fluctuationSetup, .ratioCalculation,
          .finiteLongTimeBridge], .fluctuationResult) ∧
      argument.stepRule? .establishNumericalComparison =
        some ([.fluctuationResult, .comparisonSetup,
          .comparisonCalculation], .comparisonResult) ∧
      argument.stepRule? .establishScopeAssessment =
        some ([.chaoticResult, .fluctuationResult, .comparisonResult,
          .scopeCalculation], .scopeResult) ∧
      argument.stepRule? .combineCompleteResult =
        some ([.dynamicsResult, .chaoticResult, .srbResult,
          .fluctuationResult, .comparisonResult, .scopeResult],
          .completeResult) := by
  native_decide

theorem leading_ratio_formula_is_retained_from_exact_reversal_inputs :
    argument.stepRule? .retainPrintedLeadingRatioFormula =
        some ([.srbResult, .fluctuationSetup, .ratioCalculation],
          .leadingRatioFormula) ∧
      argument.ClaimReliesOnStep
        .leadingRatioFormula .retainPrintedLeadingRatioFormula := by
  decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .dynamicsResult .stateMeanPositivityStatus ∧
      argument.ClaimReliesOnStep
        .chaoticResult .establishDynamics ∧
      argument.ClaimReliesOnStep
        .srbResult .establishChaoticHypothesis ∧
      argument.ClaimReliesOnStep
        .fluctuationResult .establishSrbConstruction ∧
      argument.ClaimReliesOnStep
        .fluctuationResult .stateFiniteAndLongTimeBridge ∧
      argument.ClaimReliesOnStep
        .comparisonResult .establishFluctuationSymmetry ∧
      argument.ClaimReliesOnStep
        .scopeResult .establishChaoticHypothesis ∧
      argument.ClaimReliesOnStep
        .scopeResult .establishFluctuationSymmetry ∧
      argument.ClaimReliesOnStep
        .scopeResult .establishNumericalComparison ∧
      argument.ClaimReliesOnStep
        .completeResult .establishDynamics ∧
      argument.ClaimReliesOnStep
        .completeResult .stateMeanPositivityStatus ∧
      argument.ClaimReliesOnStep
        .completeResult .establishChaoticHypothesis ∧
      argument.ClaimReliesOnStep
        .completeResult .establishSrbConstruction ∧
      argument.ClaimReliesOnStep
        .completeResult .establishFluctuationSymmetry ∧
      argument.ClaimReliesOnStep
        .completeResult .establishNumericalComparison ∧
      argument.ClaimReliesOnStep
        .completeResult .establishScopeAssessment := by
  native_decide

theorem chaotic_result_retains_conjectural_status :
    argument.ClaimReliesOnJustification .chaoticResult .conjecture := by
  decide

theorem dynamics_result_retains_deferred_numerical_positivity_input :
    argument.ClaimReliesOnJustification
      .dynamicsResult .deferredCalculation := by
  decide

theorem srb_result_retains_imported_mathematics :
    argument.ClaimReliesOnJustification .srbResult .importedResult := by
  decide

theorem fluctuation_result_retains_conjectural_imported_and_approximate_inputs :
    argument.ClaimReliesOnJustification .fluctuationResult .conjecture ∧
      argument.ClaimReliesOnJustification
          .fluctuationResult .importedResult ∧
        argument.ClaimReliesOnJustification
          .fluctuationResult .controlledApproximation := by
  decide

theorem
    complete_result_retains_conjectural_imported_deferred_approximate_and_expected_inputs :
    argument.ClaimReliesOnJustification .completeResult .conjecture ∧
      argument.ClaimReliesOnJustification
          .completeResult .importedResult ∧
        argument.ClaimReliesOnJustification
            .completeResult .deferredCalculation ∧
          argument.ClaimReliesOnJustification
              .completeResult .controlledApproximation ∧
            argument.ClaimReliesOnJustification
              .completeResult .authorExpectation := by
  decide

end PhysicsLogic.Papers.GallavottiCohen1995
