import PhysicsLogic.Logic.Route

/-!
# Liu, Sinclair, and Srivastava 2018 Source Map

This auxiliary module records provenance, paper order, and epistemic status.
The proposition-valued physics is in
`PhysicsLogic.Papers.LiuSinclairSrivastava2018`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.LiuSinclairSrivastava2018

open PhysicsLogic.Logic

inductive Atom where
  | finiteIsingModelSetup
  | treeUniquenessInput
  | uniquenessRegimeSelectionCalculation
  | uniquenessRegimeSetup
  | correlationDecayCalculation
  | correlationDecayResult
  | complexContractionExtension
  | invariantDomainConstruction
  | invariantDomainResult
  | sawTreeCalculation
  | sawTreeResult
  | pinnedBaseCalculation
  | recurrenceDomainControl
  | pinnedCancellationCalculation
  | pinnedInductionStep
  | fisherZeroFreeNeighborhood
  | ferromagneticSetup
  | externalAlgorithmicBridge
  | polynomialTimeApproximation
  | scopeAssessment
  | scopeConclusion
deriving DecidableEq, Repr

inductive ClaimId where
  | modelSetup
  | uniquenessInput
  | uniquenessSelection
  | uniquenessSetup
  | decayCalculation
  | decayResult
  | extensionCalculation
  | domainCalculation
  | domainResult
  | sawCalculation
  | sawResult
  | baseCalculation
  | recurrenceControl
  | cancellationCalculation
  | inductionStep
  | zeroFreeResult
  | ferromagneticSetup
  | algorithmBridge
  | algorithmResult
  | scopeAssessment
  | scopeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateModelSetup
  | importTreeUniqueness
  | supplyUniquenessSelection
  | deriveUniquenessSetup
  | supplyDecayCalculation
  | deriveDecayResult
  | supplyComplexExtension
  | supplyDomainConstruction
  | deriveDomainResult
  | importSawCalculation
  | deriveSawResult
  | supplyPinnedBase
  | supplyRecurrenceControl
  | supplyCancellationCalculation
  | supplyInductionStep
  | deriveZeroFreeResult
  | stateFerromagneticSetup
  | importAlgorithmicBridge
  | deriveAlgorithmResult
  | stateScopeAssessment
  | deriveScopeResult
deriving DecidableEq, Repr

inductive RouteId where
  | modelAndUniqueness
  | realCorrelationDecay
  | complexInvariantDomain
  | sawTreeRecurrence
  | pinnedZeroFreeInduction
  | algorithmicConsequence
  | scope
deriving DecidableEq, Repr

inductive RouteKind where
  | boundedDegreeZeroFieldSetup
  | treeUniquenessToRealContraction
  | complexContractionAndInvariantRegion
  | selfAvoidingWalkRatioRepresentation
  | pinnedVertexInduction
  | externalApproximationTechnology
  | distinctionsAndLimitations
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "J. Liu, A. Sinclair, and P. Srivastava, Fisher Zeros and Correlation Decay in the Ising Model, arXiv:1807.06577v1 (2018)"
    locator := locator ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .modelSetup .finiteIsingModelSetup .setupPremise
      [originalPaper "Introduction, equation (1), Theorem 1.2, and proof outline"
        "select actual bounded-degree graph edges, arbitrary prescribed spins, the sum over compatible configurations weighted by beta to the number of disagreeing edges, and the actual number of unpinned vertices"],
    paperClaim .uniquenessInput .treeUniquenessInput .setupPremise
      [originalPaper "Introduction, Theorem 1.1"
        "import uniqueness of the infinite-volume Gibbs measure on the regular tree throughout the interval B"
        .normalizedStatement],
    paperClaim .uniquenessSelection
      .uniquenessRegimeSelectionCalculation .intermediate
      [originalPaper "Introduction, pp. 1-2"
        "combine the imported tree-uniqueness input with the selected real interaction and validity scope to state the correlation-decay regime"
        .reconstructedStep],
    paperClaim .uniquenessSetup .uniquenessRegimeSetup .intermediate
      [originalPaper "Introduction, pp. 1-2"
        "select a real interaction in the tree uniqueness interval and identify it as the correlation-decay regime"],
    paperClaim .decayCalculation .correlationDecayCalculation .intermediate
      [originalPaper "Proposition 3.1"
        "derive a strict derivative bound for the logarithmic likelihood-ratio recurrence"
        .reconstructedStep],
    paperClaim .decayResult .correlationDecayResult .mainConclusion
      [originalPaper "Proposition 3.1"
        "the real recurrence contracts uniformly inside the uniqueness interval"],
    paperClaim .extensionCalculation .complexContractionExtension .intermediate
      [originalPaper "Lemma 3.2"
        "extend strict real contraction to a complex neighborhood using analyticity, compactness, and Lipschitz control"
        .reconstructedStep],
    paperClaim .domainCalculation .invariantDomainConstruction .intermediate
      [originalPaper "Theorem 2.2 and Sections 3-5"
        "combine convex reduction, rectangular contraction, and chained set approximations to construct D"
        .reconstructedStep],
    paperClaim .domainResult .invariantDomainResult .mainConclusion
      [originalPaper "Theorem 2.2"
        "D contains the initial ratio, is invariant for internal recurrences, and excludes -1 after the final recurrence"],
    paperClaim .sawCalculation .sawTreeCalculation .intermediate
      [originalPaper "Lemma 2.1"
        "import the Weitz self-avoiding-walk recurrence and adapt pinned leaves to initial ratio one"
        .normalizedStatement],
    paperClaim .sawResult .sawTreeResult .mainConclusion
      [originalPaper "Lemma 2.1 and proof sketch"
        "every selected pinned ratio is represented by internal degree-d recurrences and at most one final degree-Delta recurrence"],
    paperClaim .baseCalculation .pinnedBaseCalculation .intermediate
      [originalPaper "Outline of proof, p. 4"
        "when no vertex is unpinned the partition function is a nonzero monomial near the selected positive interaction"
        .reconstructedStep],
    paperClaim .recurrenceControl .recurrenceDomainControl .intermediate
      [originalPaper "Outline of proof, pp. 3-4"
        "invariance keeps internal ratio values in D and final exclusion prevents ratio -1"
        .reconstructedStep],
    paperClaim .cancellationCalculation .pinnedCancellationCalculation
      .intermediate
      [originalPaper "Outline of proof, p. 3"
        "nonzero pinned contributions and ratio different from -1 prevent cancellation in their sum"
        .reconstructedStep],
    paperClaim .inductionStep .pinnedInductionStep .intermediate
      [originalPaper "Outline of proof and proof of Theorem 1.2"
        "for a graph with t+1 unpinned vertices, pin one vertex so both child systems have t unpinned vertices and apply the nonvanishing hypothesis"
        .reconstructedStep],
    paperClaim .zeroFreeResult .fisherZeroFreeNeighborhood .mainConclusion
      [originalPaper "Theorem 1.2"
        "for every real beta in B there is a complex neighborhood with nonzero partition function for every bounded-degree graph and arbitrary pinning"],
    paperClaim .ferromagneticSetup .ferromagneticSetup .setupPremise
      [originalPaper "Introduction and Discussion"
        "select the ferromagnetic part of the uniqueness interval"],
    paperClaim .algorithmBridge .externalAlgorithmicBridge .intermediate
      [originalPaper "Discussion, p. 3"
        "combine the zero-free theorem with Barvinok and Patel-Regts approximation technology"
        .normalizedStatement],
    paperClaim .algorithmResult .polynomialTimeApproximation .mainConclusion
      [originalPaper "Discussion, p. 3"
        "obtain a deterministic polynomial-time approximation algorithm for the ferromagnetic zero-field Ising model"],
    paperClaim .scopeAssessment .scopeAssessment .setupPremise
      [originalPaper "Abstract and Discussion, pp. 1-3"
        "the result concerns Fisher interaction zeros and one direction from correlation decay to zero-freeness"],
    paperClaim .scopeResult .scopeConclusion .mainConclusion
      [originalPaper "Discussion, pp. 2-3"
        "do not identify the result with Lee-Yang field zeros, a thermodynamic analyticity theorem, a phase-transition theorem, or the converse implication"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateModelSetup, premises := [], conclusion := .modelSetup,
      inference := .introduce, justification := .definition },
    { id := .importTreeUniqueness, premises := [],
      conclusion := .uniquenessInput, inference := .transport,
      justification := .importedResult },
    { id := .supplyUniquenessSelection, premises := [],
      conclusion := .uniquenessSelection, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveUniquenessSetup,
      premises := [.uniquenessInput, .uniquenessSelection],
      conclusion := .uniquenessSetup, inference := .logicalComposition,
      justification := .physicalPrinciple },
    { id := .supplyDecayCalculation, premises := [],
      conclusion := .decayCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveDecayResult,
      premises := [.uniquenessSetup, .decayCalculation],
      conclusion := .decayResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyComplexExtension, premises := [],
      conclusion := .extensionCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyDomainConstruction, premises := [],
      conclusion := .domainCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveDomainResult,
      premises := [.decayResult, .extensionCalculation, .domainCalculation],
      conclusion := .domainResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .importSawCalculation, premises := [],
      conclusion := .sawCalculation, inference := .transport,
      justification := .importedResult },
    { id := .deriveSawResult, premises := [.sawCalculation],
      conclusion := .sawResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyPinnedBase, premises := [],
      conclusion := .baseCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyRecurrenceControl, premises := [],
      conclusion := .recurrenceControl, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyCancellationCalculation, premises := [],
      conclusion := .cancellationCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyInductionStep, premises := [],
      conclusion := .inductionStep, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveZeroFreeResult,
      premises := [.sawResult, .domainResult, .recurrenceControl,
        .cancellationCalculation, .baseCalculation, .inductionStep],
      conclusion := .zeroFreeResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateFerromagneticSetup, premises := [],
      conclusion := .ferromagneticSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .importAlgorithmicBridge, premises := [],
      conclusion := .algorithmBridge, inference := .transport,
      justification := .importedResult },
    { id := .deriveAlgorithmResult,
      premises := [.zeroFreeResult, .ferromagneticSetup, .algorithmBridge],
      conclusion := .algorithmResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateScopeAssessment, premises := [],
      conclusion := .scopeAssessment, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .deriveScopeResult, premises := [.scopeAssessment],
      conclusion := .scopeResult, inference := .logicalComposition,
      justification := .paperDerivation }
  ]

def stepSources : StepId → List SourceRef
  | .stateModelSetup =>
      [originalPaper "equation (1)"
        "define the pinned zero-field partition sum over compatible spins with interaction exponent equal to the number of disagreeing edges"
        .reconstructedStep]
  | .importTreeUniqueness =>
      [originalPaper "Theorem 1.1" "use the known regular-tree uniqueness interval"
        .reconstructedStep]
  | .supplyUniquenessSelection =>
      [originalPaper "Introduction"
        "combine the imported tree statement with the selected regime data"
        .reconstructedStep]
  | .deriveUniquenessSetup =>
      [originalPaper "Introduction" "select the correlation-decay regime"
        .reconstructedStep]
  | .supplyDecayCalculation =>
      [originalPaper "Proposition 3.1" "calculate the strict derivative bound"
        .reconstructedStep]
  | .deriveDecayResult =>
      [originalPaper "Proposition 3.1" "record real recurrence contraction"
        .reconstructedStep]
  | .supplyComplexExtension =>
      [originalPaper "Lemma 3.2" "extend contraction to nearby complex beta"
        .reconstructedStep]
  | .supplyDomainConstruction =>
      [originalPaper "Sections 3-5" "construct and control the complex domain D"
        .reconstructedStep]
  | .deriveDomainResult =>
      [originalPaper "Theorem 2.2" "collect invariance and final exclusion"
        .reconstructedStep]
  | .importSawCalculation =>
      [originalPaper "Lemma 2.1" "use the Weitz ratio recurrence"
        .reconstructedStep]
  | .deriveSawResult =>
      [originalPaper "Lemma 2.1 proof sketch" "normalize pinned leaves to input one"
        .reconstructedStep]
  | .supplyPinnedBase =>
      [originalPaper "Outline of proof" "establish the zero-unpinned-vertex base"
        .reconstructedStep]
  | .supplyRecurrenceControl =>
      [originalPaper "Outline of proof" "transport domain control to the graph ratio"
        .reconstructedStep]
  | .supplyCancellationCalculation =>
      [originalPaper "Outline of proof" "exclude cancellation of pinned contributions"
        .reconstructedStep]
  | .supplyInductionStep =>
      [originalPaper "proof of Theorem 1.2"
        "advance from at most t to t+1 unpinned vertices by pinning one vertex and excluding cancellation"
        .reconstructedStep]
  | .deriveZeroFreeResult =>
      [originalPaper "Theorem 1.2" "complete induction for every pinned graph"
        .reconstructedStep]
  | .stateFerromagneticSetup =>
      [originalPaper "Discussion" "restrict the algorithmic corollary to ferromagnetic beta"
        .reconstructedStep]
  | .importAlgorithmicBridge =>
      [originalPaper "Discussion" "invoke Barvinok and Patel-Regts techniques"
        .reconstructedStep]
  | .deriveAlgorithmResult =>
      [originalPaper "Discussion" "obtain deterministic polynomial-time approximation"
        .reconstructedStep]
  | .stateScopeAssessment =>
      [originalPaper "Abstract and Discussion" "state the direction and parameter scope"
        .reconstructedStep]
  | .deriveScopeResult =>
      [originalPaper "Discussion" "retain distinctions from phase and converse claims"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def modelAndUniquenessRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .modelAndUniqueness, kind := .boundedDegreeZeroFieldSetup,
    dependsOn := [],
    steps := [.stateModelSetup, .importTreeUniqueness,
      .supplyUniquenessSelection, .deriveUniquenessSetup],
    outputs := [.modelSetup, .uniquenessSetup] }

def realCorrelationDecayRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .realCorrelationDecay, kind := .treeUniquenessToRealContraction,
    dependsOn := [.modelAndUniqueness],
    steps := [.supplyDecayCalculation, .deriveDecayResult],
    outputs := [.decayResult] }

def complexInvariantDomainRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .complexInvariantDomain,
    kind := .complexContractionAndInvariantRegion,
    dependsOn := [.realCorrelationDecay],
    steps := [.supplyComplexExtension, .supplyDomainConstruction,
      .deriveDomainResult],
    outputs := [.domainResult] }

def sawTreeRecurrenceRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .sawTreeRecurrence, kind := .selfAvoidingWalkRatioRepresentation,
    dependsOn := [],
    steps := [.importSawCalculation, .deriveSawResult],
    outputs := [.sawResult] }

def pinnedZeroFreeInductionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .pinnedZeroFreeInduction, kind := .pinnedVertexInduction,
    dependsOn := [.complexInvariantDomain, .sawTreeRecurrence],
    steps := [.supplyPinnedBase, .supplyRecurrenceControl,
      .supplyCancellationCalculation, .supplyInductionStep,
      .deriveZeroFreeResult],
    outputs := [.zeroFreeResult] }

def algorithmicConsequenceRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .algorithmicConsequence, kind := .externalApproximationTechnology,
    dependsOn := [.pinnedZeroFreeInduction],
    steps := [.stateFerromagneticSetup, .importAlgorithmicBridge,
      .deriveAlgorithmResult],
    outputs := [.algorithmResult] }

def scopeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scope, kind := .distinctionsAndLimitations,
    dependsOn := [],
    steps := [.stateScopeAssessment, .deriveScopeResult],
    outputs := [.scopeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [modelAndUniquenessRoute, realCorrelationDecayRoute,
    complexInvariantDomainRoute, sawTreeRecurrenceRoute,
    pinnedZeroFreeInductionRoute, algorithmicConsequenceRoute, scopeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title :=
      "Liu, Sinclair, and Srivastava's correlation-decay route to Fisher zero-freeness"
    sources :=
      [originalPaper "complete original v1 submission"
        "author TeX and stable PDF" .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .zeroFreeResult }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by rfl
theorem argument_auditable : argument.auditable = true := by rfl
theorem routes_wellFormed : routedArgument.wellFormed = true := by rfl

theorem routes_have_exact_predecessor_graph :
    modelAndUniquenessRoute.dependsOn = [] ∧
      realCorrelationDecayRoute.dependsOn = [.modelAndUniqueness] ∧
      complexInvariantDomainRoute.dependsOn = [.realCorrelationDecay] ∧
      sawTreeRecurrenceRoute.dependsOn = [] ∧
      pinnedZeroFreeInductionRoute.dependsOn =
        [.complexInvariantDomain, .sawTreeRecurrence] ∧
      algorithmicConsequenceRoute.dependsOn =
        [.pinnedZeroFreeInduction] ∧
      scopeRoute.dependsOn = [] := by
  native_decide

theorem model_and_uniqueness_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateModelSetup =
        some ([], .modelSetup) ∧
      argument.stepRule? .importTreeUniqueness =
        some ([], .uniquenessInput) ∧
      argument.stepRule? .supplyUniquenessSelection =
        some ([], .uniquenessSelection) := by
  native_decide

theorem contraction_and_domain_source_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyDecayCalculation =
        some ([], .decayCalculation) ∧
      argument.stepRule? .supplyComplexExtension =
        some ([], .extensionCalculation) ∧
      argument.stepRule? .supplyDomainConstruction =
        some ([], .domainCalculation) := by
  native_decide

theorem saw_and_pinned_source_contracts_are_independent_hypotheses :
    argument.stepRule? .importSawCalculation =
        some ([], .sawCalculation) ∧
      argument.stepRule? .supplyPinnedBase =
        some ([], .baseCalculation) ∧
      argument.stepRule? .supplyRecurrenceControl =
        some ([], .recurrenceControl) ∧
      argument.stepRule? .supplyCancellationCalculation =
        some ([], .cancellationCalculation) ∧
      argument.stepRule? .supplyInductionStep =
        some ([], .inductionStep) := by
  native_decide

theorem algorithm_and_scope_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateFerromagneticSetup =
        some ([], .ferromagneticSetup) ∧
      argument.stepRule? .importAlgorithmicBridge =
        some ([], .algorithmBridge) ∧
      argument.stepRule? .stateScopeAssessment =
        some ([], .scopeAssessment) := by
  native_decide

theorem early_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveUniquenessSetup =
        some ([.uniquenessInput, .uniquenessSelection],
          .uniquenessSetup) ∧
      argument.stepRule? .deriveDecayResult =
        some ([.uniquenessSetup, .decayCalculation],
          .decayResult) ∧
      argument.stepRule? .deriveDomainResult =
        some ([.decayResult, .extensionCalculation, .domainCalculation],
          .domainResult) ∧
      argument.stepRule? .deriveSawResult =
        some ([.sawCalculation], .sawResult) := by
  native_decide

theorem late_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveZeroFreeResult =
        some ([.sawResult, .domainResult, .recurrenceControl,
          .cancellationCalculation, .baseCalculation, .inductionStep],
          .zeroFreeResult) ∧
      argument.stepRule? .deriveAlgorithmResult =
        some ([.zeroFreeResult, .ferromagneticSetup, .algorithmBridge],
          .algorithmResult) ∧
      argument.stepRule? .deriveScopeResult =
        some ([.scopeAssessment], .scopeResult) := by
  native_decide

theorem zero_free_result_retains_imported_tree_and_saw_inputs :
    argument.ClaimReliesOnJustification
      .zeroFreeResult .importedResult := by decide

theorem algorithmic_result_retains_external_approximation_technology :
    argument.ClaimReliesOnJustification
      .algorithmResult .importedResult := by decide

end PhysicsLogic.Papers.LiuSinclairSrivastava2018
