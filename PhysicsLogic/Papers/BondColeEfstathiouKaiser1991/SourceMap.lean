import PhysicsLogic.Logic.Route

/-!
# Bond, Cole, Efstathiou, and Kaiser 1991 Source Map

Auxiliary provenance, paper order, and epistemic classification for the
proposition-valued excursion-set formalization. The semantics live in
`PhysicsLogic.Papers.BondColeEfstathiouKaiser1991`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.BondColeEfstathiouKaiser1991

open PhysicsLogic.Logic

inductive Atom where
  | gaussianHierarchySetup
  | thresholdMassInterpretationSetup
  | establishedExcursionSetSetup
  | sharpKFirstCrossingLocalSetup
  | sharpKFirstCrossingSetup
  | sharpKFirstCrossingCalculation
  | sharpKMassSpectrum
  | sharedThresholdedAbundance
  | generalFilterLocalSetup
  | generalFilterSetup
  | generalFilterCalculation
  | generalFilterAssessment
  | nBodyComparisonLocalSetup
  | nBodyComparisonSetup
  | nBodyComparisonCalculation
  | qualifiedNBodyAssessment
  | twoBarrierLocalSetup
  | twoBarrierSetup
  | twoBarrierCalculation
  | mergerAndBiasResult
  | qualifiedScopeLocal
  | qualifiedScope
  | completePaperResult
deriving DecidableEq, Repr

inductive ClaimId where
  | hierarchySetup
  | thresholdMapping
  | excursionSetup
  | sharpLocalSetup
  | sharpSetup
  | sharpCalculation
  | sharpResult
  | sharedAbundance
  | generalLocalSetup
  | generalSetup
  | generalCalculation
  | generalResult
  | simulationLocalSetup
  | simulationSetup
  | simulationCalculation
  | simulationResult
  | mergerLocalSetup
  | mergerSetup
  | mergerCalculation
  | mergerResult
  | scopeLocal
  | scope
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateHierarchySetup
  | stateThresholdMapping
  | deriveExcursionSetup
  | stateSharpLocalSetup
  | assembleSharpSetup
  | supplySharpCalculation
  | deriveSharpResult
  | realizeSharedAbundance
  | stateGeneralLocalSetup
  | assembleGeneralSetup
  | supplyGeneralCalculation
  | deriveGeneralResult
  | stateSimulationLocalSetup
  | assembleSimulationSetup
  | supplySimulationCalculation
  | deriveSimulationResult
  | stateMergerLocalSetup
  | assembleMergerSetup
  | supplyMergerCalculation
  | deriveMergerResult
  | stateQualifiedScopeLocal
  | deriveQualifiedScope
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | excursionSetSetup
  | sharpKFirstCrossing
  | generalFilters
  | nBodyAssessment
  | mergerAndBias
  | qualifiedScope
  | completeResult
deriving DecidableEq, Repr

inductive RouteKind where
  | gaussianThresholdConstruction
  | exactSharpKFirstPassage
  | correlatedFilterNumerics
  | limitedSimulationComparison
  | conditionalTwoBarrierHistory
  | explicitDomainLimitations
  | completeQualifiedAssessment
deriving DecidableEq, Repr

def originalPaper
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "J. R. Bond, S. Cole, G. Efstathiou, and N. Kaiser, Excursion Set Mass Functions for Hierarchical Gaussian Fluctuations, Astrophysical Journal 379 (1991) 440-460"
    locator := "journal p. " ++ toString page ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .hierarchySetup .gaussianHierarchySetup .setupPremise
      [originalPaper 440
        "assume hierarchical gravitational instability from a homogeneous isotropic Gaussian initial density field",
       originalPaper 442
        "construct a continuous filter-resolution history containing the selected scale, use variance as its pseudo-time, and encode linear growth by a moving collapse threshold"],
    paperClaim .thresholdMapping .thresholdMassInterpretationSetup
      .setupPremise
      [originalPaper 443
        "map filter scale to mass and interpret threshold excursions as collapsed virialized objects",
       originalPaper 441
        "identify cloud-in-cloud overlap as the defect of raw one-scale threshold counting"],
    paperClaim .excursionSetup .establishedExcursionSetSetup
      .mainConclusion
      [originalPaper 443
        "combine the Gaussian hierarchy with the threshold-to-mass interpretation"
        .reconstructedStep],

    paperClaim .sharpLocalSetup .sharpKFirstCrossingLocalSetup .setupPremise
      [originalPaper 445
        "for sharp k-space filtering along the same resolution history, successive mode additions have zero mean and covariance, increment variance Delta Lambda, and form a Markov random walk",
       originalPaper 446
        "retain the conditional Gaussian increment formulas (3.3a)-(3.3c) and their sharp-k specialization"],
    paperClaim .sharpSetup .sharpKFirstCrossingSetup .intermediate
      [originalPaper 445
        "combine the established excursion-set history with the local sharp-k Markov choice"
        .reconstructedStep],
    paperClaim .sharpCalculation .sharpKFirstCrossingCalculation
      .intermediate
      [originalPaper 445
        "retain the unrestricted one-point Gaussian and the distinct reflected surviving-path density of equation (3.1)"
        .reconstructedStep,
       originalPaper 446
        "retain absorbing-boundary diffusion (3.5), independent Langevin force and power spectrum (3.6a)-(3.6c), surviving mass (3.7), the reflection-derived Gaussian spectrum, and the separate literal equation-(3.9) printed typography"
        .reconstructedStep],
    paperClaim .sharpResult .sharpKMassSpectrum .mainConclusion
      [originalPaper 446
        "prior crossings map the raw one-point Gaussian tail fraction to the completed collapsed fraction, supply the missing half, and retain the reflection-consistent equation-(3.9) normalized Press-Schechter mass spectrum separately from its literal printed mismatch",
       originalPaper 447
        "identify the second reflected term in equation (3.1), rather than an assumed normalization, as the prior-crossing origin of the factor of two"],
    paperClaim .sharedAbundance .sharedThresholdedAbundance
      .mainConclusion
      [originalPaper 446
        "realize the repeated route from separately licensed raw threshold counting and missing-mass accounting to normalized differential abundance"
        .reconstructedStep],

    paperClaim .generalLocalSetup .generalFilterLocalSetup .setupPremise
      [originalPaper 447
        "Gaussian and real-space top-hat trajectories along the same resolution history produce correlated non-Markov histories without a local survival equation; footnote 5 distinguishes their drift-only unrestricted Gaussian from the absorbing survival distribution"],
    paperClaim .generalSetup .generalFilterSetup .intermediate
      [originalPaper 447
        "combine the established excursion-set history with the local correlated-filter choice"
        .reconstructedStep],
    paperClaim .generalCalculation .generalFilterCalculation .intermediate
      [originalPaper 448
        "generate correlated Langevin trajectories, retain N_up >= N_1up >= N_ud with N_ud in {0,1}, preserve first crossing after downcrossing, bound its rate by the total upcrossing rate, and estimate first-crossing spectra numerically"
        .reconstructedStep],
    paperClaim .generalResult .generalFilterAssessment .mainConclusion
      [originalPaper 449
        "general-filter spectra differ from the sharp-k result, while an exact analytic first-crossing distribution is unavailable"],

    paperClaim .simulationLocalSetup .nBodyComparisonLocalSetup .setupPremise
      [originalPaper 450
        "compare excursion-set assignments with friends-of-friends catalogs in Gaussian power-law N-body simulations"],
    paperClaim .simulationSetup .nBodyComparisonSetup .intermediate
      [originalPaper 450
        "combine the sharp-k and general-filter results with the selected catalog comparison"
        .reconstructedStep],
    paperClaim .simulationCalculation .nBodyComparisonCalculation
      .evidence
      [originalPaper 451
        "measure mean mass functions and particle-by-particle correspondence for the candidate filters"],
    paperClaim .simulationResult .qualifiedNBodyAssessment
      .mainConclusion
      [originalPaper 453
        "retain reasonable mean massive-halo agreement together with poor low-mass identification, limited dynamic range, weak rare-object statistics, and no decisive filter selection",
       originalPaper 454
        "quantify the sharp-k Press-Schechter peak overestimate as at most 20 percent and the Gaussian and top-hat peak underestimates as comparable"],

    paperClaim .mergerLocalSetup .twoBarrierLocalSetup .setupPremise
      [originalPaper 454
        "select two collapse barriers at two epochs on a common excursion-set history"],
    paperClaim .mergerSetup .twoBarrierSetup .intermediate
      [originalPaper 454
        "combine the sharp-k spectrum with the selected two-barrier history"
        .reconstructedStep],
    paperClaim .mergerCalculation .twoBarrierCalculation .intermediate
      [originalPaper 455
        "calculate sharp-k conditional first crossings and numerical general-filter conditional histories"
        .reconstructedStep],
    paperClaim .mergerResult .mergerAndBiasResult .mainConclusion
      [originalPaper 457
        "obtain conditional mass functions, biased cluster progenitors, and the reported simulation comparison"],

    paperClaim .scopeLocal .qualifiedScopeLocal .setupPremise
      [originalPaper 458
        "retain model dependence of the filter-scale-to-halo map, local-filter edge failures, and low-mass breakdown",
       originalPaper 459
        "restrict confidence to statistical high-mass estimates and require additional dissipative physics for galaxy formation"],
    paperClaim .scope .qualifiedScope .intermediate
      [originalPaper 459
        "combine the sharp-k, general-filter, and simulation results with the explicit limitations"
        .reconstructedStep],
    paperClaim .completeResult .completePaperResult .mainConclusion
      [originalPaper 459
        "combine the actual sharp-k reflected-density and first-passage formulas, numerical history-dependent general-filter bounds, qualified simulation evidence, merger histories, and explicit limitations"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateHierarchySetup, premises := [],
      conclusion := .hierarchySetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateThresholdMapping, premises := [],
      conclusion := .thresholdMapping, inference := .introduce,
      justification := .interpretiveInference },
    { id := .deriveExcursionSetup,
      premises := [.hierarchySetup, .thresholdMapping],
      conclusion := .excursionSetup, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateSharpLocalSetup, premises := [],
      conclusion := .sharpLocalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .assembleSharpSetup,
      premises := [.excursionSetup, .sharpLocalSetup],
      conclusion := .sharpSetup, inference := .logicalComposition,
      justification := .logicalRule },
    { id := .supplySharpCalculation, premises := [],
      conclusion := .sharpCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveSharpResult,
      premises := [.sharpSetup, .sharpCalculation],
      conclusion := .sharpResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .realizeSharedAbundance,
      premises := [.sharpResult],
      conclusion := .sharedAbundance, inference := .transport,
      justification := .logicalRule },

    { id := .stateGeneralLocalSetup, premises := [],
      conclusion := .generalLocalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .assembleGeneralSetup,
      premises := [.excursionSetup, .generalLocalSetup],
      conclusion := .generalSetup, inference := .logicalComposition,
      justification := .logicalRule },
    { id := .supplyGeneralCalculation, premises := [],
      conclusion := .generalCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveGeneralResult,
      premises := [.generalSetup, .generalCalculation],
      conclusion := .generalResult, inference := .logicalComposition,
      justification := .controlledApproximation },

    { id := .stateSimulationLocalSetup, premises := [],
      conclusion := .simulationLocalSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .assembleSimulationSetup,
      premises := [.sharpResult, .generalResult, .simulationLocalSetup],
      conclusion := .simulationSetup, inference := .logicalComposition,
      justification := .logicalRule },
    { id := .supplySimulationCalculation,
      premises := [],
      conclusion := .simulationCalculation, inference := .evidentialSupport,
      justification := .controlledApproximation },
    { id := .deriveSimulationResult,
      premises := [.simulationSetup, .simulationCalculation],
      conclusion := .simulationResult, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateMergerLocalSetup, premises := [],
      conclusion := .mergerLocalSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .assembleMergerSetup,
      premises := [.sharpResult, .mergerLocalSetup],
      conclusion := .mergerSetup, inference := .logicalComposition,
      justification := .logicalRule },
    { id := .supplyMergerCalculation, premises := [],
      conclusion := .mergerCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveMergerResult,
      premises := [.mergerSetup, .mergerCalculation],
      conclusion := .mergerResult, inference := .logicalComposition,
      justification := .controlledApproximation },

    { id := .stateQualifiedScopeLocal, premises := [],
      conclusion := .scopeLocal, inference := .introduce,
      justification := .openObligation },
    { id := .deriveQualifiedScope,
      premises := [.sharpResult, .generalResult, .simulationResult,
        .scopeLocal],
      conclusion := .scope, inference := .obstruction,
      justification := .openObligation },
    { id := .assembleCompleteResult,
      premises := [.excursionSetup, .sharpResult, .generalResult,
        .simulationResult, .mergerResult, .scope],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .paperDerivation }
  ]

def stepSources : StepId → List SourceRef
  | .stateHierarchySetup =>
      [originalPaper 440 "state Gaussian hierarchical initial conditions"]
  | .stateThresholdMapping =>
      [originalPaper 443 "interpret filtered threshold crossings as mass"]
  | .deriveExcursionSetup =>
      [originalPaper 443 "combine statistical and physical interpretation"
        .reconstructedStep]
  | .stateSharpLocalSetup =>
      [originalPaper 445 "select sharp k-space zero-mean independent increments with variance Delta Lambda",
       originalPaper 446 "specialize the conditional Gaussian increment equations (3.3a)-(3.3c)"]
  | .assembleSharpSetup =>
      [originalPaper 445 "assemble the sharp-k first-crossing setup"
        .reconstructedStep]
  | .supplySharpCalculation =>
      [originalPaper 445 "retain the unrestricted Gaussian and reflected surviving-path density, equation (3.1)"
        .reconstructedStep,
       originalPaper 446
        "retain absorbing diffusion (3.5), Langevin covariance and power (3.6a)-(3.6c), survival accounting (3.7), the absorbing-barrier derivative jump, the reflection-derived Gaussian Press-Schechter form, and the distinct literal equation (3.9) typography"
        .reconstructedStep]
  | .deriveSharpResult =>
      [originalPaper 446
        "obtain the normalized first-crossing mass function while separately retaining the reflected one-point/survival distinction and the value-level corrected-versus-printed equation (3.9) chain",
       originalPaper 447
        "derive the missing half from previously crossed trajectories represented by the second term of equation (3.1)"]
  | .realizeSharedAbundance =>
      [originalPaper 446 "separate raw tail, prior-crossing accounting, and normalized spectrum"
        .reconstructedStep]
  | .stateGeneralLocalSetup =>
      [originalPaper 447 "identify correlated histories for general filters; footnote 5 separates unrestricted drift-only one-point Gaussian evolution from non-Markov absorbing survival"]
  | .assembleGeneralSetup =>
      [originalPaper 447 "assemble the general-filter setup"
        .reconstructedStep]
  | .supplyGeneralCalculation =>
      [originalPaper 448 "generate history-dependent trajectories and retain N_up >= N_1up >= N_ud, persistence after downcrossing, and the first-crossing rate upper bound"
        .reconstructedStep]
  | .deriveGeneralResult =>
      [originalPaper 449 "compare filter-dependent mass functions"]
  | .stateSimulationLocalSetup =>
      [originalPaper 450 "define the N-body and catalog comparison"]
  | .assembleSimulationSetup =>
      [originalPaper 450 "assemble predictions with the selected catalog"
        .reconstructedStep]
  | .supplySimulationCalculation =>
      [originalPaper 451 "measure mean and particle-level agreement"]
  | .deriveSimulationResult =>
      [originalPaper 453 "state the qualified simulation assessment"]
  | .stateMergerLocalSetup =>
      [originalPaper 454 "select two barriers and epochs"]
  | .assembleMergerSetup =>
      [originalPaper 454 "assemble sharp-k history with two barriers"
        .reconstructedStep]
  | .supplyMergerCalculation =>
      [originalPaper 455 "calculate conditional first crossings"
        .reconstructedStep]
  | .deriveMergerResult =>
      [originalPaper 457 "derive constrained histories and cluster bias"]
  | .stateQualifiedScopeLocal =>
      [originalPaper 458 "retain calibration and low-mass limitations",
       originalPaper 459 "retain galaxy-physics limitation"]
  | .deriveQualifiedScope =>
      [originalPaper 459 "join selected results with explicit limitations"
        .reconstructedStep]
  | .assembleCompleteResult =>
      [originalPaper 459 "assemble the paper's qualified conclusions"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def setupRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .excursionSetSetup, kind := .gaussianThresholdConstruction,
    dependsOn := [],
    steps := [.stateHierarchySetup, .stateThresholdMapping,
      .deriveExcursionSetup],
    outputs := [.excursionSetup] }

def sharpRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .sharpKFirstCrossing, kind := .exactSharpKFirstPassage,
    dependsOn := [.excursionSetSetup],
    steps := [.stateSharpLocalSetup, .assembleSharpSetup,
      .supplySharpCalculation,
      .deriveSharpResult, .realizeSharedAbundance],
    outputs := [.sharpResult, .sharedAbundance] }

def generalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .generalFilters, kind := .correlatedFilterNumerics,
    dependsOn := [.excursionSetSetup],
    steps := [.stateGeneralLocalSetup, .assembleGeneralSetup,
      .supplyGeneralCalculation,
      .deriveGeneralResult],
    outputs := [.generalResult] }

def simulationRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .nBodyAssessment, kind := .limitedSimulationComparison,
    dependsOn := [.sharpKFirstCrossing, .generalFilters],
    steps := [.stateSimulationLocalSetup, .assembleSimulationSetup,
      .supplySimulationCalculation,
      .deriveSimulationResult],
    outputs := [.simulationResult] }

def mergerRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .mergerAndBias, kind := .conditionalTwoBarrierHistory,
    dependsOn := [.sharpKFirstCrossing],
    steps := [.stateMergerLocalSetup, .assembleMergerSetup,
      .supplyMergerCalculation,
      .deriveMergerResult],
    outputs := [.mergerResult] }

def scopeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .qualifiedScope, kind := .explicitDomainLimitations,
    dependsOn := [.sharpKFirstCrossing, .generalFilters, .nBodyAssessment],
    steps := [.stateQualifiedScopeLocal, .deriveQualifiedScope],
    outputs := [.scope] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeResult, kind := .completeQualifiedAssessment,
    dependsOn := [.excursionSetSetup, .sharpKFirstCrossing,
      .generalFilters, .nBodyAssessment, .mergerAndBias, .qualifiedScope],
    steps := [.assembleCompleteResult],
    outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [setupRoute, sharpRoute, generalRoute, simulationRoute, mergerRoute,
    scopeRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Excursion-set mass functions for hierarchical Gaussian fluctuations"
    sources :=
      [originalPaper 440 "complete original article, journal pp. 440-460"]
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
    setupRoute.dependsOn = [] ∧
      sharpRoute.dependsOn = [.excursionSetSetup] ∧
      generalRoute.dependsOn = [.excursionSetSetup] ∧
      simulationRoute.dependsOn =
        [.sharpKFirstCrossing, .generalFilters] ∧
      mergerRoute.dependsOn = [.sharpKFirstCrossing] ∧
      scopeRoute.dependsOn =
        [.sharpKFirstCrossing, .generalFilters, .nBodyAssessment] ∧
      completeRoute.dependsOn =
        [.excursionSetSetup, .sharpKFirstCrossing,
          .generalFilters, .nBodyAssessment, .mergerAndBias,
          .qualifiedScope] := by
  native_decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds setupRoute = [] ∧
      routedArgument.routeDependencyIds sharpRoute =
        [.excursionSetSetup] ∧
      routedArgument.routeDependencyIds generalRoute =
        [.excursionSetSetup] ∧
      routedArgument.routeDependencyIds simulationRoute =
        [.sharpKFirstCrossing, .generalFilters, .excursionSetSetup] ∧
      routedArgument.routeDependencyIds mergerRoute =
        [.sharpKFirstCrossing, .excursionSetSetup] ∧
      routedArgument.routeDependencyIds scopeRoute =
        [.sharpKFirstCrossing, .generalFilters, .nBodyAssessment,
          .excursionSetSetup] ∧
      routedArgument.routeDependencyIds completeRoute =
        [.excursionSetSetup, .sharpKFirstCrossing, .generalFilters,
          .nBodyAssessment, .mergerAndBias, .qualifiedScope] := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .sharpSetup .deriveExcursionSetup ∧
      argument.ClaimReliesOnStep
        .generalSetup .deriveExcursionSetup ∧
      argument.ClaimReliesOnStep
        .simulationSetup .deriveSharpResult ∧
      argument.ClaimReliesOnStep
        .simulationSetup .deriveGeneralResult ∧
      argument.ClaimReliesOnStep
        .mergerSetup .deriveSharpResult ∧
      argument.ClaimReliesOnStep
        .scope .deriveSharpResult ∧
      argument.ClaimReliesOnStep
        .scope .deriveGeneralResult ∧
      argument.ClaimReliesOnStep
        .scope .deriveSimulationResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveExcursionSetup ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveSharpResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveGeneralResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveSimulationResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveMergerResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveQualifiedScope := by
  native_decide

theorem local_inputs_and_calculation_contracts_are_independent_hypotheses :
    argument.stepRule? .stateHierarchySetup =
        some ([], .hierarchySetup) ∧
      argument.stepRule? .stateThresholdMapping =
        some ([], .thresholdMapping) ∧
      argument.stepRule? .stateSharpLocalSetup =
        some ([], .sharpLocalSetup) ∧
      argument.stepRule? .supplySharpCalculation =
        some ([], .sharpCalculation) ∧
      argument.stepRule? .stateGeneralLocalSetup =
        some ([], .generalLocalSetup) ∧
      argument.stepRule? .supplyGeneralCalculation =
        some ([], .generalCalculation) ∧
      argument.stepRule? .stateSimulationLocalSetup =
        some ([], .simulationLocalSetup) ∧
      argument.stepRule? .supplySimulationCalculation =
        some ([], .simulationCalculation) ∧
      argument.stepRule? .stateMergerLocalSetup =
        some ([], .mergerLocalSetup) ∧
      argument.stepRule? .supplyMergerCalculation =
        some ([], .mergerCalculation) ∧
      argument.stepRule? .stateQualifiedScopeLocal =
        some ([], .scopeLocal) := by
  native_decide

theorem setup_and_result_steps_apply_exact_inputs :
    argument.stepRule? .deriveExcursionSetup =
        some ([.hierarchySetup, .thresholdMapping], .excursionSetup) ∧
      argument.stepRule? .assembleSharpSetup =
        some ([.excursionSetup, .sharpLocalSetup], .sharpSetup) ∧
      argument.stepRule? .deriveSharpResult =
        some ([.sharpSetup, .sharpCalculation], .sharpResult) ∧
      argument.stepRule? .realizeSharedAbundance =
        some ([.sharpResult], .sharedAbundance) ∧
      argument.stepRule? .assembleGeneralSetup =
        some ([.excursionSetup, .generalLocalSetup], .generalSetup) ∧
      argument.stepRule? .deriveGeneralResult =
        some ([.generalSetup, .generalCalculation], .generalResult) ∧
      argument.stepRule? .assembleSimulationSetup =
        some ([.sharpResult, .generalResult, .simulationLocalSetup],
          .simulationSetup) ∧
      argument.stepRule? .deriveSimulationResult =
        some ([.simulationSetup, .simulationCalculation],
          .simulationResult) ∧
      argument.stepRule? .assembleMergerSetup =
        some ([.sharpResult, .mergerLocalSetup], .mergerSetup) ∧
      argument.stepRule? .deriveMergerResult =
        some ([.mergerSetup, .mergerCalculation], .mergerResult) ∧
      argument.stepRule? .deriveQualifiedScope =
        some ([.sharpResult, .generalResult, .simulationResult,
          .scopeLocal], .scope) ∧
      argument.stepRule? .assembleCompleteResult =
        some ([.excursionSetup, .sharpResult, .generalResult,
          .simulationResult, .mergerResult, .scope],
          .completeResult) := by
  native_decide

theorem shared_abundance_consumes_terminal_sharp_k_result :
    argument.stepRule? .realizeSharedAbundance =
      some ([.sharpResult], .sharedAbundance) := by
  decide

theorem sharp_k_result_is_not_numerically_justified :
    ¬argument.ClaimReliesOnJustification
      .sharpResult .controlledApproximation := by
  native_decide

theorem general_filter_result_retains_numerical_status :
    argument.ClaimReliesOnJustification
      .generalResult .controlledApproximation := by
  native_decide

theorem simulation_result_retains_interpretive_status :
    argument.ClaimReliesOnJustification
      .simulationResult .interpretiveInference := by
  native_decide

theorem complete_result_retains_open_scope :
    argument.ClaimReliesOnJustification
      .completeResult .openObligation := by
  native_decide

end PhysicsLogic.Papers.BondColeEfstathiouKaiser1991
