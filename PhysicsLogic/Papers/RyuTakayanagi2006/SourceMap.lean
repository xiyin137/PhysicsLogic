import PhysicsLogic.Logic.Route

/-!
# Ryu-Takayanagi 2006 Source Map

This auxiliary module records provenance and paper order in the original
arXiv v1 TeX. Semantic content is defined in the primary paper module.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.RyuTakayanagi2006

open PhysicsLogic.Logic

inductive Atom where
  | ads3VacuumSetup
  | entanglementEntropySetup
  | staticMinimalAreaProposal
  | printedStaticAreaEntropyFormula
  | ads3VacuumCalculation
  | ads3VacuumFormula
  | exactAds3VacuumAgreement
  | thermalAndMassiveSetup
  | thermalAndMassiveCalculation
  | thermalAdS3Formula
  | thermalAndMassiveAgreement
  | higherDimensionalSetup
  | higherDimensionalAreaCalculation
  | higherDimensionalEntropyStructure
  | strongFreeComparisonCalculation
  | qualitativeStrongFreeComparison
  | finiteTemperatureSetup
  | finiteTemperatureHorizonCalculation
  | thermalAndBlackHoleEntropyResult
  | scopeAssessment
  | qualifiedProposalScope
deriving DecidableEq, Repr

inductive ClaimId where
  | vacuumSetup
  | entropySetup
  | areaProposal
  | areaFormula
  | vacuumCalculation
  | vacuumFormula
  | vacuumAgreement
  | thermalMassiveSetup
  | thermalMassiveCalculation
  | thermalFormula
  | thermalMassiveAgreement
  | higherSetup
  | higherCalculation
  | higherResult
  | strongComparisonCalculation
  | strongComparisonResult
  | finiteTemperatureSetup
  | finiteTemperatureCalculation
  | finiteTemperatureResult
  | scopeAssessment
  | scopeConclusion
deriving DecidableEq, Repr

inductive StepId where
  | stateVacuumSetup
  | defineEntanglementEntropy
  | supplyStaticAreaProposal
  | retainPrintedAreaFormula
  | supplyVacuumCalculation
  | retainVacuumFormula
  | deriveVacuumAgreement
  | stateThermalMassiveSetup
  | supplyThermalMassiveCalculation
  | retainThermalFormula
  | deriveThermalMassiveAgreement
  | stateHigherSetup
  | supplyHigherCalculation
  | deriveHigherStructure
  | supplyStrongComparison
  | retainQualitativeComparison
  | stateFiniteTemperatureSetup
  | supplyFiniteTemperatureCalculation
  | deriveThermalHorizonResult
  | stateScopeAssessment
  | retainQualifiedScope
deriving DecidableEq, Repr

inductive RouteId where
  | entanglementSetup
  | areaProposal
  | ads3VacuumCheck
  | thermalAndMassiveChecks
  | higherDimensionalAreas
  | strongCouplingComparison
  | finiteTemperatureHorizon
  | scope
deriving DecidableEq, Repr

inductive RouteKind where
  | reducedDensityMatrixDefinition
  | holographicProposal
  | exactLowDimensionalCheck
  | additionalLowDimensionalChecks
  | higherDimensionalCalculation
  | qualitativeCrossCouplingComparison
  | thermalHorizonInterpretation
  | qualifiedProposalStatus
deriving DecidableEq, Repr

def originalPaper
    (lines description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "S. Ryu and T. Takayanagi, Holographic Derivation of Entanglement Entropy from AdS/CFT (2006)"
    locator :=
      "arXiv:hep-th/0603001v1, author TeX lines " ++ lines ++
        ": " ++ description
    relation := relation }

def atomClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (lines description : String)
    (relation : SourceRelation := .directStatement) :
    Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role,
    sources := [originalPaper lines description relation] }

def claims : List (Claim ClaimId Atom) :=
  [
    atomClaim .vacuumSetup .ads3VacuumSetup .setupPremise
      "300-339"
      "AdS3/CFT2 geometry, interval, radial cutoff, central charge, and anchored geodesic",
    atomClaim .entropySetup .entanglementEntropySetup .termDefinition
      "187-203"
      "reduced density matrix and von Neumann entropy of a subsystem",
    atomClaim .areaProposal .staticMinimalAreaProposal .mainConclusion
      "248-274"
      "static codimension-two minimal surface anchored on the region boundary computes entropy by area over four G"
      .normalizedStatement,
    atomClaim .areaFormula .printedStaticAreaEntropyFormula .intermediate
      "259-265"
      "the selected region entropy equals the selected minimal-surface area divided by four times the bulk Newton constant",
    atomClaim .vacuumCalculation .ads3VacuumCalculation .intermediate
      "303-352"
      "central-charge relation, cutoff map, geodesic length, and large-cutoff entropy calculation",
    atomClaim .vacuumFormula .ads3VacuumFormula .intermediate
      "303-352"
      "Brown-Henneaux relation, large-cutoff control, cutoff map, regulated global-AdS3 geodesic equation, and large-cutoff interval entropy formula",
    atomClaim .vacuumAgreement .exactAds3VacuumAgreement .mainConclusion
      "341-352, 693-704"
      "the AdS3 result exactly reproduces the known two-dimensional CFT entropy",

    atomClaim .thermalMassiveSetup .thermalAndMassiveSetup .setupPremise
      "398-461"
      "BTZ thermal interval and capped infrared geometry for a massive deformation",
    atomClaim .thermalMassiveCalculation .thermalAndMassiveCalculation
      .intermediate "398-461"
      "thermal geodesic and capped-geodesic calculations reproduce the known CFT formulas",
    atomClaim .thermalFormula .thermalAdS3Formula .intermediate
      "398-435"
      "BTZ temperature dictionary, long-system control, cutoff map, regulated thermal geodesic equation, and finite-temperature interval entropy formula",
    atomClaim .thermalMassiveAgreement .thermalAndMassiveAgreement
      .mainConclusion "430-461"
      "the thermal and massive-deformation holographic entropies agree with their boundary results",

    atomClaim .higherSetup .higherDimensionalSetup .setupPremise
      "464-499"
      "belt and disk regions with their static minimal surfaces in higher-dimensional AdS",
    atomClaim .higherCalculation .higherDimensionalAreaCalculation
      .intermediate "478-575"
      "belt and disk area integrals, boundary-area divergence, and universal finite or logarithmic terms",
    atomClaim .higherResult .higherDimensionalEntropyStructure
      .mainConclusion "558-575"
      "the proposed entropy inherits the ultraviolet area divergence and universal contributions",

    atomClaim .strongComparisonCalculation
      .strongFreeComparisonCalculation .intermediate
      "579-608, 706-716"
      "AdS5 strong-coupling result compared with a rough free N=4 multiplet estimate",
    atomClaim .strongComparisonResult .qualitativeStrongFreeComparison
      .evidence "594-608, 706-716"
      "functional dependence agrees while exact strong-coupling coefficients are unavailable",

    atomClaim .finiteTemperatureSetup .finiteTemperatureSetup
      .setupPremise "625-655"
      "finite-temperature N=4 theory, AdS black hole, belt, and horizon-reaching surface",
    atomClaim .finiteTemperatureCalculation
      .finiteTemperatureHorizonCalculation .intermediate
      "648-679"
      "large-region area, horizon wrapping, thermal volume term, and complete-horizon limit",
    atomClaim .finiteTemperatureResult
      .thermalAndBlackHoleEntropyResult .mainConclusion
      "657-679, 718-721"
      "partial horizon wrapping gives thermal entropy and complete wrapping gives black-hole entropy",

    atomClaim .scopeAssessment .scopeAssessment .setupPremise
      "693-721"
      "exact low-dimensional check, qualitative higher-dimensional comparison, and static scope",
    atomClaim .scopeConclusion .qualifiedProposalScope .mainConclusion
      "248-271, 693-721"
      "retain the area rule as a checked proposal rather than a general proof"
      .reconstructedStep
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateVacuumSetup, premises := [], conclusion := .vacuumSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .defineEntanglementEntropy, premises := [],
      conclusion := .entropySetup, inference := .introduce,
      justification := .definition },
    { id := .supplyStaticAreaProposal, premises := [],
      conclusion := .areaProposal, inference := .introduce,
      justification := .conjecture },
    { id := .retainPrintedAreaFormula, premises := [.areaProposal],
      conclusion := .areaFormula, inference := .logicalComposition,
      justification := .conjecture },
    { id := .supplyVacuumCalculation,
      premises := [],
      conclusion := .vacuumCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainVacuumFormula,
      premises := [.vacuumSetup, .vacuumCalculation],
      conclusion := .vacuumFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveVacuumAgreement,
      premises := [.vacuumSetup, .areaProposal, .vacuumCalculation],
      conclusion := .vacuumAgreement, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateThermalMassiveSetup, premises := [],
      conclusion := .thermalMassiveSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .supplyThermalMassiveCalculation,
      premises := [],
      conclusion := .thermalMassiveCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainThermalFormula,
      premises := [.thermalMassiveSetup, .thermalMassiveCalculation],
      conclusion := .thermalFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveThermalMassiveAgreement,
      premises := [.thermalMassiveSetup, .areaProposal,
        .thermalMassiveCalculation],
      conclusion := .thermalMassiveAgreement,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateHigherSetup, premises := [],
      conclusion := .higherSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .supplyHigherCalculation,
      premises := [],
      conclusion := .higherCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveHigherStructure,
      premises := [.higherSetup, .areaProposal, .higherCalculation],
      conclusion := .higherResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyStrongComparison, premises := [],
      conclusion := .strongComparisonCalculation,
      inference := .computation, justification := .controlledApproximation },
    { id := .retainQualitativeComparison,
      premises := [.higherResult, .strongComparisonCalculation],
      conclusion := .strongComparisonResult,
      inference := .evidentialSupport,
      justification := .controlledApproximation },

    { id := .stateFiniteTemperatureSetup, premises := [],
      conclusion := .finiteTemperatureSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .supplyFiniteTemperatureCalculation,
      premises := [],
      conclusion := .finiteTemperatureCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveThermalHorizonResult,
      premises := [.finiteTemperatureSetup, .areaProposal,
        .finiteTemperatureCalculation],
      conclusion := .finiteTemperatureResult,
      inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateScopeAssessment, premises := [],
      conclusion := .scopeAssessment, inference := .introduce,
      justification := .openObligation },
    { id := .retainQualifiedScope,
      premises := [.vacuumAgreement, .strongComparisonResult,
        .scopeAssessment],
      conclusion := .scopeConclusion, inference := .obstruction,
      justification := .openObligation }
  ]

def stepSources : StepId → List SourceRef
  | .stateVacuumSetup =>
      [originalPaper "300-339" "select the regulated AdS3 interval setup"
        .reconstructedStep]
  | .defineEntanglementEntropy =>
      [originalPaper "187-203" "define reduced-state entropy"]
  | .supplyStaticAreaProposal =>
      [originalPaper "248-271" "state the static minimal-area proposal"]
  | .retainPrintedAreaFormula =>
      [originalPaper "259-265"
        "retain the printed area-over-four-Newton-constant formula"]
  | .supplyVacuumCalculation =>
      [originalPaper "303-349" "evaluate the regulated geodesic length"
        .reconstructedStep]
  | .retainVacuumFormula =>
      [originalPaper "303-352"
        "retain the Brown-Henneaux, large-cutoff, cutoff-map, geodesic, and vacuum interval-entropy formulas"
        .reconstructedStep]
  | .deriveVacuumAgreement =>
      [originalPaper "350-352" "identify the result with the CFT formula"]
  | .stateThermalMassiveSetup =>
      [originalPaper "398-456" "select thermal and massive geometries"
        .reconstructedStep]
  | .supplyThermalMassiveCalculation =>
      [originalPaper "426-461" "evaluate both geodesic routes"
        .reconstructedStep]
  | .retainThermalFormula =>
      [originalPaper "398-435"
        "retain the BTZ dictionary, long-system, cutoff-map, geodesic, and thermal interval-entropy formulas"
        .reconstructedStep]
  | .deriveThermalMassiveAgreement =>
      [originalPaper "430-461" "compare with boundary formulas"
        .reconstructedStep]
  | .stateHigherSetup =>
      [originalPaper "464-499" "select belt and disk regions"
        .reconstructedStep]
  | .supplyHigherCalculation =>
      [originalPaper "478-542" "evaluate the higher-dimensional areas"
        .reconstructedStep]
  | .deriveHigherStructure =>
      [originalPaper "558-575" "read off divergence and universal terms"
        .reconstructedStep]
  | .supplyStrongComparison =>
      [originalPaper "579-608" "compare strong and free results"
        .reconstructedStep]
  | .retainQualitativeComparison =>
      [originalPaper "706-716" "retain only qualitative agreement"]
  | .stateFiniteTemperatureSetup =>
      [originalPaper "625-655" "select the black-hole geometry"
        .reconstructedStep]
  | .supplyFiniteTemperatureCalculation =>
      [originalPaper "648-675" "evaluate horizon-wrapping surfaces"
        .reconstructedStep]
  | .deriveThermalHorizonResult =>
      [originalPaper "663-679" "interpret thermal and full-horizon terms"
        .reconstructedStep]
  | .stateScopeAssessment =>
      [originalPaper "693-721" "state exact and qualitative check scope"
        .reconstructedStep]
  | .retainQualifiedScope =>
      [originalPaper "693-721" "preserve proposal status"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def entanglementSetupRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .entanglementSetup, kind := .reducedDensityMatrixDefinition,
    dependsOn := [],
    steps := [.stateVacuumSetup, .defineEntanglementEntropy],
    outputs := [.vacuumSetup, .entropySetup] }

def areaProposalRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .areaProposal, kind := .holographicProposal,
    dependsOn := [],
    steps := [.supplyStaticAreaProposal, .retainPrintedAreaFormula],
    outputs := [.areaProposal, .areaFormula] }

def ads3VacuumRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .ads3VacuumCheck, kind := .exactLowDimensionalCheck,
    dependsOn := [.entanglementSetup, .areaProposal],
    steps := [.supplyVacuumCalculation, .retainVacuumFormula,
      .deriveVacuumAgreement],
    outputs := [.vacuumFormula, .vacuumAgreement] }

def thermalMassiveRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .thermalAndMassiveChecks,
    kind := .additionalLowDimensionalChecks,
    dependsOn := [.areaProposal],
    steps := [.stateThermalMassiveSetup,
      .supplyThermalMassiveCalculation, .retainThermalFormula,
      .deriveThermalMassiveAgreement],
    outputs := [.thermalFormula, .thermalMassiveAgreement] }

def higherDimensionalRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .higherDimensionalAreas,
    kind := .higherDimensionalCalculation,
    dependsOn := [.areaProposal],
    steps := [.stateHigherSetup, .supplyHigherCalculation,
      .deriveHigherStructure],
    outputs := [.higherResult] }

def strongComparisonRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .strongCouplingComparison,
    kind := .qualitativeCrossCouplingComparison,
    dependsOn := [.higherDimensionalAreas],
    steps := [.supplyStrongComparison, .retainQualitativeComparison],
    outputs := [.strongComparisonResult] }

def finiteTemperatureRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .finiteTemperatureHorizon,
    kind := .thermalHorizonInterpretation,
    dependsOn := [.areaProposal],
    steps := [.stateFiniteTemperatureSetup,
      .supplyFiniteTemperatureCalculation, .deriveThermalHorizonResult],
    outputs := [.finiteTemperatureResult] }

def scopeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scope, kind := .qualifiedProposalStatus,
    dependsOn := [.ads3VacuumCheck, .strongCouplingComparison],
    steps := [.stateScopeAssessment, .retainQualifiedScope],
    outputs := [.scopeConclusion] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [entanglementSetupRoute, areaProposalRoute, ads3VacuumRoute,
    thermalMassiveRoute, higherDimensionalRoute, strongComparisonRoute,
    finiteTemperatureRoute, scopeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Ryu-Takayanagi holographic entanglement entropy proposal",
    sources :=
      [originalPaper "150-721"
        "complete original proposal, calculations, comparisons, and scope"],
    claims := claims, steps := steps, mainConclusion := .scopeConclusion }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by rfl
theorem argument_auditable : argument.auditable = true := by native_decide
theorem routes_wellFormed : routedArgument.wellFormed = true := by rfl

theorem routes_have_exact_predecessor_graph :
    entanglementSetupRoute.dependsOn = [] ∧
      areaProposalRoute.dependsOn = [] ∧
      ads3VacuumRoute.dependsOn =
        [.entanglementSetup, .areaProposal] ∧
      thermalMassiveRoute.dependsOn = [.areaProposal] ∧
      higherDimensionalRoute.dependsOn = [.areaProposal] ∧
      strongComparisonRoute.dependsOn = [.higherDimensionalAreas] ∧
      finiteTemperatureRoute.dependsOn = [.areaProposal] ∧
      scopeRoute.dependsOn =
        [.ads3VacuumCheck, .strongCouplingComparison] := by
  native_decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds entanglementSetupRoute = [] ∧
      routedArgument.routeDependencyIds areaProposalRoute = [] ∧
      routedArgument.routeDependencyIds ads3VacuumRoute =
        [.entanglementSetup, .areaProposal] ∧
      routedArgument.routeDependencyIds thermalMassiveRoute =
        [.areaProposal] ∧
      routedArgument.routeDependencyIds higherDimensionalRoute =
        [.areaProposal] ∧
      routedArgument.routeDependencyIds strongComparisonRoute =
        [.higherDimensionalAreas, .areaProposal] ∧
      routedArgument.routeDependencyIds finiteTemperatureRoute =
        [.areaProposal] ∧
      routedArgument.routeDependencyIds scopeRoute =
        [.ads3VacuumCheck, .strongCouplingComparison,
          .entanglementSetup, .areaProposal,
          .higherDimensionalAreas] := by
  native_decide

theorem routes_expose_exact_interfaces :
    entanglementSetupRoute.outputs = [.vacuumSetup, .entropySetup] ∧
      areaProposalRoute.outputs = [.areaProposal, .areaFormula] ∧
      ads3VacuumRoute.outputs = [.vacuumFormula, .vacuumAgreement] ∧
      thermalMassiveRoute.outputs =
        [.thermalFormula, .thermalMassiveAgreement] ∧
      higherDimensionalRoute.outputs = [.higherResult] ∧
      strongComparisonRoute.outputs = [.strongComparisonResult] ∧
      finiteTemperatureRoute.outputs = [.finiteTemperatureResult] ∧
      scopeRoute.outputs = [.scopeConclusion] := by
  native_decide

theorem local_setups_and_proposal_are_independent_hypotheses :
    argument.stepRule? .stateVacuumSetup =
        some ([], .vacuumSetup) ∧
      argument.stepRule? .defineEntanglementEntropy =
        some ([], .entropySetup) ∧
      argument.stepRule? .supplyStaticAreaProposal =
        some ([], .areaProposal) ∧
      argument.stepRule? .stateThermalMassiveSetup =
        some ([], .thermalMassiveSetup) ∧
      argument.stepRule? .stateHigherSetup =
        some ([], .higherSetup) ∧
      argument.stepRule? .stateFiniteTemperatureSetup =
        some ([], .finiteTemperatureSetup) ∧
      argument.stepRule? .stateScopeAssessment =
        some ([], .scopeAssessment) := by
  native_decide

theorem printed_area_formula_is_retained_from_exact_proposal :
    argument.stepRule? .retainPrintedAreaFormula =
        some ([.areaProposal], .areaFormula) ∧
      argument.ClaimReliesOnStep
        .areaFormula .supplyStaticAreaProposal := by
  native_decide

-- The proposal and calculations are source-supplied contracts or direct
-- calculation facts; selected setups enter only when result steps apply them.
theorem calculation_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyVacuumCalculation =
        some ([], .vacuumCalculation) ∧
      argument.stepRule? .supplyThermalMassiveCalculation =
        some ([], .thermalMassiveCalculation) ∧
      argument.stepRule? .supplyHigherCalculation =
        some ([], .higherCalculation) ∧
      argument.stepRule? .supplyStrongComparison =
        some ([], .strongComparisonCalculation) ∧
      argument.stepRule? .supplyFiniteTemperatureCalculation =
        some ([], .finiteTemperatureCalculation) := by
  native_decide

theorem early_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .retainVacuumFormula =
        some ([.vacuumSetup, .vacuumCalculation], .vacuumFormula) ∧
      argument.stepRule? .deriveVacuumAgreement =
        some ([.vacuumSetup, .areaProposal, .vacuumCalculation],
          .vacuumAgreement) ∧
      argument.stepRule? .retainThermalFormula =
        some ([.thermalMassiveSetup, .thermalMassiveCalculation],
          .thermalFormula) ∧
      argument.stepRule? .deriveThermalMassiveAgreement =
        some ([.thermalMassiveSetup, .areaProposal,
          .thermalMassiveCalculation], .thermalMassiveAgreement) ∧
      argument.stepRule? .deriveHigherStructure =
        some ([.higherSetup, .areaProposal, .higherCalculation],
          .higherResult) := by
  native_decide

theorem late_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .retainQualitativeComparison =
        some ([.higherResult, .strongComparisonCalculation],
          .strongComparisonResult) ∧
      argument.stepRule? .deriveThermalHorizonResult =
        some ([.finiteTemperatureSetup, .areaProposal,
          .finiteTemperatureCalculation], .finiteTemperatureResult) ∧
      argument.stepRule? .retainQualifiedScope =
        some ([.vacuumAgreement, .strongComparisonResult,
          .scopeAssessment], .scopeConclusion) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .vacuumFormula .supplyVacuumCalculation ∧
      argument.ClaimReliesOnStep
        .thermalFormula .supplyThermalMassiveCalculation ∧
      argument.ClaimReliesOnStep
        .vacuumAgreement .supplyStaticAreaProposal ∧
      argument.ClaimReliesOnStep
        .thermalMassiveAgreement .supplyStaticAreaProposal ∧
      argument.ClaimReliesOnStep
        .higherResult .supplyStaticAreaProposal ∧
      argument.ClaimReliesOnStep
        .strongComparisonResult .deriveHigherStructure ∧
      argument.ClaimReliesOnStep
        .finiteTemperatureResult .supplyStaticAreaProposal ∧
      argument.ClaimReliesOnStep
        .scopeConclusion .deriveVacuumAgreement ∧
      argument.ClaimReliesOnStep
        .scopeConclusion .retainQualitativeComparison := by
  native_decide

theorem area_rule_retains_conjecture_status :
    argument.ClaimReliesOnJustification .areaProposal .conjecture := by
  decide

theorem printed_area_formula_retains_conjecture_status :
    argument.ClaimReliesOnJustification .areaFormula .conjecture := by
  decide

theorem strong_comparison_retains_controlled_status :
    argument.ClaimReliesOnJustification
      .strongComparisonResult .controlledApproximation := by
  decide

theorem scope_conclusion_retains_open_obligation_status :
    argument.ClaimReliesOnJustification
      .scopeConclusion .openObligation := by
  decide

end PhysicsLogic.Papers.RyuTakayanagi2006
