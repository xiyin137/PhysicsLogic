import PhysicsLogic.Logic.Route

/-!
# Kibble 1976 Source Map

Auxiliary provenance, epistemic classification, and paper order for the
primary proposition-valued formalization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Kibble1976

open PhysicsLogic.Logic

inductive Atom where
  | symmetryBreakingSetup
  | finiteTemperaturePhaseSourceFormula
  | protodomainFormationCalculation
  | establishedProtodomainFormation
  | wallObstructionSetup
  | wallTopologyCalculation
  | establishedWallFormation
  | stringObstructionSetup
  | stringTopologyCalculation
  | establishedStringFormation
  | monopoleObstructionSetup
  | monopoleTopologyCalculation
  | establishedMonopoleFormation
  | productionEstimateAssumptions
  | productionEstimateCalculation
  | establishedProductionEstimates
  | evolutionAssessmentCalculation
  | establishedEvolutionAssessment
  | scopeAssessmentCalculation
  | establishedScopeAssessment
  | completeScopedResult
deriving DecidableEq, Repr

inductive ClaimId where
  | symmetrySetup
  | thermalPhaseFormula
  | protodomainCalculation
  | protodomainResult
  | wallSetup
  | wallCalculation
  | wallResult
  | stringSetup
  | stringCalculation
  | stringResult
  | monopoleSetup
  | monopoleCalculation
  | monopoleResult
  | productionAssumptions
  | productionCalculation
  | productionResult
  | evolutionCalculation
  | evolutionResult
  | scopeCalculation
  | scopeResult
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateSymmetrySetup
  | retainThermalPhaseFormula
  | calculateProtodomains
  | deriveProtodomains
  | stateWallSetup
  | calculateWallTopology
  | deriveWall
  | stateStringSetup
  | calculateStringTopology
  | deriveString
  | stateMonopoleSetup
  | calculateMonopoleTopology
  | deriveMonopole
  | stateProductionAssumptions
  | calculateProductionEstimates
  | deriveProductionEstimates
  | calculateEvolution
  | deriveEvolution
  | calculateScope
  | deriveScope
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | symmetryBreaking
  | protodomainFormation
  | wallFormation
  | stringFormation
  | monopoleFormation
  | productionEstimates
  | evolutionAssessment
  | scopeAssessment
  | completeScopedResult
deriving DecidableEq, Repr

inductive RouteKind where
  | finiteTemperatureSymmetryBreaking
  | randomProtodomainFormation
  | disconnectedVacuumWallObstruction
  | noncontractibleLoopStringObstruction
  | noncontractibleSurfaceMonopoleObstruction
  | shortestPathInitialProductionEstimate
  | wallAndStringEvolutionAssessment
  | unresolvedDensityAndGlobalTopologyScope
  | completePaperAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "T. W. B. Kibble, Topology of Cosmic Domains and Strings, Journal of Physics A 9 (1976) 1387-1398"
    locator := locator ++ ": " ++ description
    relation := relation }

def journalPage
    (page description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper ("journal p. " ++ page) description relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .symmetrySetup .symmetryBreakingSetup .setupPremise
      [journalPage "1387-1389 and 1397"
        "assume a hot big-bang universe cooling through one critical temperature; restore the symmetry above the transition, break G to H below it, and identify the degenerate vacuum manifold as G/H"],
    paperClaim .thermalPhaseFormula .finiteTemperaturePhaseSourceFormula
      .intermediate
      [journalPage "1389"
        "retain equation (3)'s scalar-plus-gauge thermal effective potential, equation (4)'s gauge-dependent critical temperature, and equation (5)'s nonzero broken-phase order parameter"],

    paperClaim .protodomainCalculation .protodomainFormationCalculation
      .intermediate
      [journalPage "1389-1391"
        "use random fluctuations to select a local domain-to-order-parameter assignment, independent choices in sufficiently separated regions, and retain equation (7), xi inverse equals scalar mass equals coupling times order-parameter magnitude, while obtaining the initial protodomain scale"],
    paperClaim .protodomainResult .establishedProtodomainFormation
      .mainConclusion
      [journalPage "1389-1391"
        "expect a random nonequilibrium domain structure carrying the selected local order-parameter assignment even though the true ground state has a spatially uniform order parameter"],

    paperClaim .wallSetup .wallObstructionSetup .setupPremise
      [journalPage "1391-1392"
        "select two cells meeting on a boundary whose order parameters lie in distinct connected components of a disconnected vacuum manifold"],
    paperClaim .wallCalculation .wallTopologyCalculation .intermediate
      [journalPage "1391-1392"
        "contrast a continuous path, which smooths the boundary, with disconnected components, for which no ordered interpolation is possible"],
    paperClaim .wallResult .establishedWallFormation .mainConclusion
      [journalPage "1391-1392"
        "trap a wall of normal phase when pi-zero is nontrivial"],

    paperClaim .stringSetup .stringObstructionSetup .setupPremise
      [journalPage "1392-1393"
        "select cells meeting along an edge and the closed order-parameter path obtained by interpolating around that edge"],
    paperClaim .stringCalculation .stringTopologyCalculation .intermediate
      [journalPage "1392-1393"
        "extend the ordered phase when the loop is null-homotopic and trap normal phase when the loop is noncontractible"],
    paperClaim .stringResult .establishedStringFormation .mainConclusion
      [journalPage "1392-1393"
        "form a cosmic string when pi-one of the vacuum manifold is nontrivial and the selected edge loop is noncontractible"],

    paperClaim .monopoleSetup .monopoleObstructionSetup .setupPremise
      [journalPage "1393"
        "select four cells meeting at a vertex, retain their four assigned order-parameter values, and form the closed curvilinear tetrahedral surface they trace in the vacuum manifold"],
    paperClaim .monopoleCalculation .monopoleTopologyCalculation
      .intermediate
      [journalPage "1393"
        "test whether the selected local assignment extends through the vertex: extend the ordered phase when its surface contracts and trap a normal region when it does not"],
    paperClaim .monopoleResult .establishedMonopoleFormation
      .mainConclusion
      [journalPage "1393"
        "form a localized monopole when pi-two is nontrivial and the selected surface is noncontractible"],

    paperClaim .productionAssumptions .productionEstimateAssumptions
      .setupPremise
      [journalPage "1392-1393"
        "specialize separately to circular and two-sphere vacuum manifolds, retaining independent unbiased domain choices, shortest-path interpolation, and an explicitly assumed orientation-chamber geometric reduction in each case"],
    paperClaim .productionCalculation .productionEstimateCalculation
      .intermediate
      [journalPage "1392-1393"
        "retain the value-level one-quarter initial-edge string fraction as two favorable orientations among eight three-domain configurations and the one-eighth initial-vertex monopole fraction as two among sixteen four-domain configurations; the original continuum-to-chamber reduction remains separately assumed"],
    paperClaim .productionResult .establishedProductionEstimates .evidence
      [journalPage "1392-1393"
        "retain the qualified initial production estimates while leaving present monopole density to an annihilation study"],

    paperClaim .evolutionCalculation .evolutionAssessmentCalculation
      .intermediate
      [journalPage "1393-1397"
        "combine wall or string tension with matter interaction, damping, scale growth, wall gravity, loop loss, and possible early-universe string effects"],
    paperClaim .evolutionResult .establishedEvolutionAssessment
      .mainConclusion
      [journalPage "1395-1397"
        "disfavor unbiased discrete-symmetry wall models, expect few directly visible strings now, and retain possible important earlier string effects"],

    paperClaim .scopeCalculation .scopeAssessmentCalculation .intermediate
      [journalPage "1393 and 1396-1397"
        "separate the possible global pi-three invariant, present monopole density, and detailed string effectiveness from the established formation routes"],
    paperClaim .scopeResult .establishedScopeAssessment .mainConclusion
      [journalPage "1393 and 1396-1397"
        "leave the physical relevance of pi-three, annihilation-controlled present monopole density, and the effectiveness of string mechanisms unresolved"],

    paperClaim .completeResult .completeScopedResult .mainConclusion
      [originalPaper "complete article"
        "assemble symmetry breaking, protodomain formation, wall, string, and monopole topology, qualified production estimates, evolution, and unresolved scope"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateSymmetrySetup, premises := [],
      conclusion := .symmetrySetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .retainThermalPhaseFormula, premises := [.symmetrySetup],
      conclusion := .thermalPhaseFormula, inference := .computation,
      justification := .paperDerivation },

    { id := .calculateProtodomains, premises := [],
      conclusion := .protodomainCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveProtodomains,
      premises := [.symmetrySetup, .thermalPhaseFormula,
        .protodomainCalculation],
      conclusion := .protodomainResult, inference := .approximation,
      justification := .authorExpectation },

    { id := .stateWallSetup, premises := [],
      conclusion := .wallSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .calculateWallTopology, premises := [],
      conclusion := .wallCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveWall,
      premises := [.protodomainResult, .wallSetup, .wallCalculation],
      conclusion := .wallResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateStringSetup, premises := [],
      conclusion := .stringSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .calculateStringTopology, premises := [],
      conclusion := .stringCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveString,
      premises := [.protodomainResult, .stringSetup, .stringCalculation],
      conclusion := .stringResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateMonopoleSetup, premises := [],
      conclusion := .monopoleSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .calculateMonopoleTopology, premises := [],
      conclusion := .monopoleCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveMonopole,
      premises := [.protodomainResult, .monopoleSetup,
        .monopoleCalculation],
      conclusion := .monopoleResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateProductionAssumptions, premises := [],
      conclusion := .productionAssumptions, inference := .introduce,
      justification := .controlledApproximation },
    { id := .calculateProductionEstimates, premises := [],
      conclusion := .productionCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveProductionEstimates,
      premises := [.stringResult, .monopoleResult, .productionAssumptions,
        .productionCalculation],
      conclusion := .productionResult, inference := .evidentialSupport,
      justification := .controlledApproximation },

    { id := .calculateEvolution, premises := [],
      conclusion := .evolutionCalculation, inference := .computation,
      justification := .importedResult },
    { id := .deriveEvolution,
      premises := [.wallResult, .stringResult, .evolutionCalculation],
      conclusion := .evolutionResult, inference := .approximation,
      justification := .authorExpectation },

    { id := .calculateScope, premises := [],
      conclusion := .scopeCalculation, inference := .introduce,
      justification := .openObligation },
    { id := .deriveScope,
      premises := [.productionResult, .evolutionResult, .scopeCalculation],
      conclusion := .scopeResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .assembleCompleteResult,
      premises := [.symmetrySetup, .protodomainResult, .wallResult,
        .stringResult, .monopoleResult, .productionResult,
        .evolutionResult, .scopeResult],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .logicalRule }
  ]

def stepSources : StepId → List SourceRef
  | .stateSymmetrySetup =>
      [journalPage "1387-1389 and 1397"
        "state the hot-big-bang and finite-temperature symmetry assumptions"]
  | .retainThermalPhaseFormula =>
      [journalPage "1389"
        "extract the one-loop scalar and gauge potential, critical-temperature formula, and nonzero ordered-phase expectation from equations (3)-(5)"]
  | .calculateProtodomains =>
      [journalPage "1389-1391"
        "calculate when the ordered/normal distinction becomes established and identify the correlation scale"]
  | .deriveProtodomains =>
      [journalPage "1389-1391"
        "anticipate independently chosen random local vacua and a nonequilibrium protodomain structure"]
  | .stateWallSetup =>
      [journalPage "1391-1392"
        "select a boundary joining distinct connected components"]
  | .calculateWallTopology =>
      [journalPage "1391-1392"
        "compare smooth path interpolation with disconnected-vacuum obstruction"]
  | .deriveWall =>
      [journalPage "1391-1392"
        "identify trapped normal phase as a domain wall"]
  | .stateStringSetup =>
      [journalPage "1392"
        "construct the closed path around a three-cell edge"]
  | .calculateStringTopology =>
      [journalPage "1392-1393"
        "test whether the edge loop is null-homotopic"]
  | .deriveString =>
      [journalPage "1392-1393"
        "identify the trapped line of normal phase as a string"]
  | .stateMonopoleSetup =>
      [journalPage "1393"
        "construct the closed surface around a four-cell vertex"]
  | .calculateMonopoleTopology =>
      [journalPage "1393"
        "test whether the vertex surface contracts in the vacuum manifold"]
  | .deriveMonopole =>
      [journalPage "1393"
        "identify the trapped localized normal region as a monopole"]
  | .stateProductionAssumptions =>
      [journalPage "1392-1393"
        "assume separate circular and two-sphere examples with uncorrelated cell choices and shortest-path interpolation"]
  | .calculateProductionEstimates =>
      [journalPage "1392-1393"
        "calculate the one-in-four edge and one-in-eight vertex estimates"]
  | .deriveProductionEstimates =>
      [journalPage "1392-1393"
        "retain only initial estimates and defer present monopole density"]
  | .calculateEvolution =>
      [journalPage "1393-1397"
        "analyze tension, damping, scale growth, wall gravity, and string-loop loss"]
  | .deriveEvolution =>
      [journalPage "1395-1397"
        "state the qualified wall exclusion and string expectations"]
  | .calculateScope =>
      [journalPage "1393 and 1396-1397"
        "record unresolved annihilation, string-effectiveness, and pi-three questions"]
  | .deriveScope =>
      [journalPage "1393 and 1396-1397"
        "retain those unresolved obligations in the final assessment"]
  | .assembleCompleteResult =>
      [originalPaper "complete article"
        "assemble all paper routes" .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def symmetryRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .symmetryBreaking, kind := .finiteTemperatureSymmetryBreaking,
    dependsOn := [], steps := [.stateSymmetrySetup, .retainThermalPhaseFormula],
    outputs := [.symmetrySetup, .thermalPhaseFormula] }

def protodomainRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .protodomainFormation, kind := .randomProtodomainFormation,
    dependsOn := [.symmetryBreaking],
    steps := [.calculateProtodomains, .deriveProtodomains],
    outputs := [.protodomainCalculation, .protodomainResult] }

def wallRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .wallFormation, kind := .disconnectedVacuumWallObstruction,
    dependsOn := [.protodomainFormation],
    steps := [.stateWallSetup, .calculateWallTopology, .deriveWall],
    outputs := [.wallSetup, .wallCalculation, .wallResult] }

def stringRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .stringFormation,
    kind := .noncontractibleLoopStringObstruction,
    dependsOn := [.protodomainFormation],
    steps := [.stateStringSetup, .calculateStringTopology, .deriveString],
    outputs := [.stringSetup, .stringCalculation, .stringResult] }

def monopoleRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .monopoleFormation,
    kind := .noncontractibleSurfaceMonopoleObstruction,
    dependsOn := [.protodomainFormation],
    steps := [.stateMonopoleSetup, .calculateMonopoleTopology,
      .deriveMonopole],
    outputs := [.monopoleSetup, .monopoleCalculation, .monopoleResult] }

def productionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .productionEstimates,
    kind := .shortestPathInitialProductionEstimate,
    dependsOn := [.stringFormation, .monopoleFormation],
    steps := [.stateProductionAssumptions, .calculateProductionEstimates,
      .deriveProductionEstimates],
    outputs := [.productionAssumptions, .productionCalculation,
      .productionResult] }

def evolutionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .evolutionAssessment,
    kind := .wallAndStringEvolutionAssessment,
    dependsOn := [.wallFormation, .stringFormation],
    steps := [.calculateEvolution, .deriveEvolution],
    outputs := [.evolutionCalculation, .evolutionResult] }

def scopeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scopeAssessment,
    kind := .unresolvedDensityAndGlobalTopologyScope,
    dependsOn := [.productionEstimates, .evolutionAssessment],
    steps := [.calculateScope, .deriveScope],
    outputs := [.scopeCalculation, .scopeResult] }

def completeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeScopedResult, kind := .completePaperAssessment,
    dependsOn := [.scopeAssessment],
    steps := [.assembleCompleteResult],
    outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [symmetryRoute, protodomainRoute, wallRoute, stringRoute, monopoleRoute,
    productionRoute, evolutionRoute, scopeRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Kibble topology of cosmic domains and strings (1976)"
    sources :=
      [originalPaper "complete original article"
        "original Journal of Physics A article"]
    claims := claims
    steps := steps
    mainConclusion := .completeResult }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by rfl

theorem argument_auditable : argument.auditable = true := by decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by rfl

theorem routes_have_exact_predecessor_graph :
    symmetryRoute.dependsOn = [] ∧
      protodomainRoute.dependsOn = [.symmetryBreaking] ∧
      wallRoute.dependsOn = [.protodomainFormation] ∧
      stringRoute.dependsOn = [.protodomainFormation] ∧
      monopoleRoute.dependsOn = [.protodomainFormation] ∧
      productionRoute.dependsOn =
        [.stringFormation, .monopoleFormation] ∧
      evolutionRoute.dependsOn =
        [.wallFormation, .stringFormation] ∧
      scopeRoute.dependsOn =
        [.productionEstimates, .evolutionAssessment] ∧
      completeRoute.dependsOn = [.scopeAssessment] := by
  native_decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds symmetryRoute = [] ∧
      routedArgument.routeDependencyIds protodomainRoute =
        [.symmetryBreaking] ∧
      routedArgument.routeDependencyIds wallRoute =
        [.protodomainFormation, .symmetryBreaking] ∧
      routedArgument.routeDependencyIds stringRoute =
        [.protodomainFormation, .symmetryBreaking] ∧
      routedArgument.routeDependencyIds monopoleRoute =
        [.protodomainFormation, .symmetryBreaking] ∧
      routedArgument.routeDependencyIds productionRoute =
        [.stringFormation, .monopoleFormation, .protodomainFormation,
          .symmetryBreaking] ∧
      routedArgument.routeDependencyIds evolutionRoute =
        [.wallFormation, .stringFormation, .protodomainFormation,
          .symmetryBreaking] ∧
      routedArgument.routeDependencyIds scopeRoute =
        [.productionEstimates, .evolutionAssessment, .stringFormation,
          .monopoleFormation, .wallFormation, .protodomainFormation,
          .symmetryBreaking] ∧
      routedArgument.routeDependencyIds completeRoute =
        [.scopeAssessment, .productionEstimates, .evolutionAssessment,
          .stringFormation, .monopoleFormation, .wallFormation,
          .protodomainFormation, .symmetryBreaking] := by
  decide

theorem source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateSymmetrySetup =
        some ([], .symmetrySetup) ∧
      argument.stepRule? .calculateProtodomains =
        some ([], .protodomainCalculation) ∧
      argument.stepRule? .stateWallSetup =
        some ([], .wallSetup) ∧
      argument.stepRule? .calculateWallTopology =
        some ([], .wallCalculation) ∧
      argument.stepRule? .stateStringSetup =
        some ([], .stringSetup) ∧
      argument.stepRule? .calculateStringTopology =
        some ([], .stringCalculation) ∧
      argument.stepRule? .stateMonopoleSetup =
        some ([], .monopoleSetup) ∧
      argument.stepRule? .calculateMonopoleTopology =
        some ([], .monopoleCalculation) ∧
      argument.stepRule? .stateProductionAssumptions =
        some ([], .productionAssumptions) ∧
      argument.stepRule? .calculateProductionEstimates =
        some ([], .productionCalculation) ∧
      argument.stepRule? .calculateEvolution =
        some ([], .evolutionCalculation) ∧
      argument.stepRule? .calculateScope =
        some ([], .scopeCalculation) := by
  native_decide

theorem result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .retainThermalPhaseFormula =
        some ([.symmetrySetup], .thermalPhaseFormula) ∧
      argument.stepRule? .deriveProtodomains =
        some ([.symmetrySetup, .thermalPhaseFormula,
          .protodomainCalculation],
          .protodomainResult) ∧
      argument.stepRule? .deriveWall =
        some ([.protodomainResult, .wallSetup, .wallCalculation],
          .wallResult) ∧
      argument.stepRule? .deriveString =
        some ([.protodomainResult, .stringSetup, .stringCalculation],
          .stringResult) ∧
      argument.stepRule? .deriveMonopole =
        some ([.protodomainResult, .monopoleSetup,
          .monopoleCalculation], .monopoleResult) ∧
      argument.stepRule? .deriveProductionEstimates =
        some ([.stringResult, .monopoleResult, .productionAssumptions,
          .productionCalculation], .productionResult) ∧
      argument.stepRule? .deriveEvolution =
        some ([.wallResult, .stringResult, .evolutionCalculation],
          .evolutionResult) ∧
      argument.stepRule? .deriveScope =
        some ([.productionResult, .evolutionResult, .scopeCalculation],
          .scopeResult) ∧
      argument.stepRule? .assembleCompleteResult =
        some ([.symmetrySetup, .protodomainResult, .wallResult,
          .stringResult, .monopoleResult, .productionResult,
          .evolutionResult, .scopeResult], .completeResult) := by
  native_decide

theorem protodomain_result_depends_on_printed_finite_temperature_equations :
    argument.ClaimReliesOnStep
      .protodomainResult .retainThermalPhaseFormula := by
  decide

theorem protodomain_result_retains_author_expectation_status :
    argument.ClaimReliesOnJustification
      .protodomainResult .authorExpectation := by
  decide

theorem production_estimates_retain_controlled_approximation_status :
    argument.ClaimReliesOnJustification
      .productionResult .controlledApproximation := by
  decide

theorem evolution_result_retains_imported_and_expected_status :
    argument.ClaimReliesOnJustification
        .evolutionResult .importedResult ∧
      argument.ClaimReliesOnJustification
        .evolutionResult .authorExpectation := by
  decide

theorem scope_retains_open_annihilation_and_effectiveness_obligations :
    argument.ClaimReliesOnJustification
      .scopeResult .openObligation := by
  decide

theorem complete_result_retains_expectation_approximation_and_open_scope :
    argument.ClaimReliesOnJustification
        .completeResult .authorExpectation ∧
      argument.ClaimReliesOnJustification
          .completeResult .controlledApproximation ∧
        argument.ClaimReliesOnJustification
          .completeResult .openObligation := by
  decide

end PhysicsLogic.Papers.Kibble1976
