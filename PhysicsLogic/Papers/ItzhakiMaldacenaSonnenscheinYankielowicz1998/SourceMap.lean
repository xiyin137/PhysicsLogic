import PhysicsLogic.Logic.Route

/-!
# Itzhaki-Maldacena-Sonnenschein-Yankielowicz 1998 Source Map

This auxiliary module records provenance and paper order in the original
arXiv v1 author TeX. Semantic content is defined in the primary paper module.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.ItzhakiMaldacenaSonnenscheinYankielowicz1998

open PhysicsLogic.Logic

inductive Atom where
  | generalDpSetup
  | d2LocalSetup
  | d2Setup
  | d2FieldTheoryLimit
  | d2LimitCalculation
  | sharedD2WorldvolumeDecoupling
  | effectiveCouplingCalculation
  | validityWindowCalculation
  | perturbativeSupergravityNonoverlap
  | d2RegimeCalculation
  | d2DescriptionChart
  | d1RegimeCalculation
  | d1DescriptionChart
  | d0RegimeCalculation
  | d0DescriptionChart
  | d4RegimeCalculation
  | d4DescriptionChart
  | d5RegimeCalculation
  | d5DescriptionChart
  | iiaNS5LowEnergyCalculation
  | iiaNS5LowEnergyChart
  | d6RegimeCalculation
  | d6DescriptionChart
  | d6MassiveEscape
  | d6ThermalRadiationCalculation
  | d6ThermalRadiation
  | asymptoticRadiationObstruction
  | noD6DecoupledLimit
deriving DecidableEq, Repr

inductive ClaimId where
  | setup
  | d2Local
  | d2Setup
  | d2Limit
  | d2DecouplingCalculation
  | d2DecouplingResult
  | effectiveCoupling
  | validityWindow
  | nonoverlap
  | d2Calculation
  | d2Chart
  | d1Calculation
  | d1Chart
  | d0Calculation
  | d0Chart
  | d4Calculation
  | d4Chart
  | d5Calculation
  | d5Chart
  | ns5Calculation
  | ns5Chart
  | d6Calculation
  | d6Chart
  | d6Escape
  | d6RadiationCalculation
  | d6Radiation
  | d6Obstruction
  | d6Nondecoupling
deriving DecidableEq, Repr

inductive StepId where
  | stateSetup
  | supplyD2LocalSetup
  | deriveD2Setup
  | stateD2Limit
  | supplyD2DecouplingCalculation
  | deriveD2Decoupling
  | supplyEffectiveCouplingCalculation
  | supplyValidityWindowCalculation
  | deriveNonoverlap
  | supplyD2RegimeCalculation
  | deriveD2Chart
  | supplyD1RegimeCalculation
  | deriveD1Chart
  | supplyD0RegimeCalculation
  | deriveD0Chart
  | supplyD4RegimeCalculation
  | deriveD4Chart
  | supplyD5RegimeCalculation
  | deriveD5Chart
  | supplyNS5Calculation
  | deriveNS5Chart
  | supplyD6RegimeCalculation
  | deriveD6Chart
  | stateD6Escape
  | supplyD6RadiationCalculation
  | deriveD6Radiation
  | stateD6Obstruction
  | deriveD6Nondecoupling
deriving DecidableEq, Repr

inductive RouteId where
  | d2WorldvolumeDecoupling
  | generalValidity
  | d2Flow
  | d1Flow
  | d0Flow
  | d4Flow
  | fivebraneFlows
  | d6Nondecoupling
deriving DecidableEq, Repr

inductive RouteKind where
  | openStringFieldTheoryLimit
  | effectiveCouplingRegimeAnalysis
  | d2ToM2Flow
  | d1StringInterpolation
  | d0MatrixTheoryFlow
  | d4ToM5Flow
  | d5AndNS5Flow
  | asymptoticBulkObstruction
deriving DecidableEq, Repr

def originalPaper
    (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "N. Itzhaki, J. M. Maldacena, J. Sonnenschein, and S. Yankielowicz, Supergravity and The Large N Limit of Theories With Sixteen Supercharges (1998)"
    locator :=
      "arXiv:hep-th/9802042v1, author TeX " ++ locator
    relation := relation }

def source
    (lines description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper
    ("lines " ++ lines ++ ": " ++ description) relation

def atomClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (lines description : String)
    (relation : SourceRelation := .directStatement) :
    Claim ClaimId Atom :=
  { id := id
    formula := .atom atom
    role := role
    sources := [source lines description relation] }

def claims : List (Claim ClaimId Atom) :=
  [
    atomClaim .setup .generalDpSetup .setupPremise
      "395-407"
      "select N coincident Dp branes, fixed Yang-Mills coupling, fixed energy, and alpha-prime tending to zero",
    atomClaim .d2Local .d2LocalSetup .setupPremise
      "638-649"
      "select the D2 system and its three-dimensional U(N) worldvolume data",
    atomClaim .d2Setup .d2Setup .intermediate
      "395-407, 638-649"
      "join the common Dp setup with the D2-local worldvolume setup"
      .reconstructedStep,
    atomClaim .d2Limit .d2FieldTheoryLimit .setupPremise
      "638-649"
      "the D2 field-theory limit leaves 2+1 dimensional U(N) super-Yang-Mills with sixteen supersymmetries",
    atomClaim .d2DecouplingCalculation .d2LimitCalculation .intermediate
      "638-649"
      "the D2 worldvolume theory decouples from the bulk in the selected limit",
    atomClaim .d2DecouplingResult .sharedD2WorldvolumeDecoupling
      .mainConclusion "638-649"
      "the surviving D2 worldvolume and asymptotic bulk form decoupled low-energy sectors"
      .reconstructedStep,

    atomClaim .effectiveCoupling .effectiveCouplingCalculation .intermediate
      "419-430, 464-476"
      "compute g_eff^2=gYM^2 N U^(p-3), alpha-prime R=1/g_eff, and e^phi~g_eff^((7-p)/2)/N as distinct energy-dependent physical values",
    atomClaim .validityWindow .validityWindowCalculation .setupPremise
      "595-609"
      "perturbative Yang-Mills requires g_eff^2<1, while type-II supergravity requires the exact strict window 1<g_eff^2<N^(4/(7-p)); curvature and local dilaton control are independent requirements",
    atomClaim .nonoverlap .perturbativeSupergravityNonoverlap
      .mainConclusion "595-609"
      "the perturbative Yang-Mills and type-II supergravity descriptions do not overlap",

    atomClaim .d2Calculation .d2RegimeCalculation .intermediate
      "638-764, 1012-1027"
      "calculate the ordered D2 thresholds gYM^2<gYM^2 N^(1/5)<gYM^2 N; the intermediate IIA interval is inhabited only when the large-rank condition N>1 holds",
    atomClaim .d2Chart .d2DescriptionChart .mainConclusion
      "1012-1027"
      "order the D2 descriptions from ultraviolet Yang-Mills through IIA and M-theory to the infrared conformal region",

    atomClaim .d1Calculation .d1RegimeCalculation .intermediate
      "1074-1178"
      "calculate the D-string, fundamental-string, and orbifold validity boundaries",
    atomClaim .d1Chart .d1DescriptionChart .mainConclusion
      "1180-1194"
      "place perturbative Yang-Mills and the free orbifold at the two ends of an intermediate supergravity region",

    atomClaim .d0Calculation .d0RegimeCalculation .intermediate
      "1201-1334"
      "calculate the quantum-mechanics, IIA, eleven-dimensional-wave, and matrix-black-hole regimes",
    atomClaim .d0Chart .d0DescriptionChart .mainConclusion
      "1201-1334"
      "order the D0 descriptions and retain the low-energy localization threshold",

    atomClaim .d4Calculation .d4RegimeCalculation .intermediate
      "1436-1515"
      "calculate the 4+1 Yang-Mills, IIA D4, and eleven-dimensional M5 regions",
    atomClaim .d4Chart .d4DescriptionChart .mainConclusion
      "1523-1531"
      "identify the ultraviolet completion with the compactified six-dimensional (0,2) theory and its AdS7 times S4 description",

    atomClaim .d5Calculation .d5RegimeCalculation .intermediate
      "1553-1613"
      "calculate the Yang-Mills, D5, and S-dual NS5 regions, retaining throat curvature 1/N, an above-threshold massive escape mode, and unbounded proper throat length",
    atomClaim .d5Chart .d5DescriptionChart .mainConclusion
      "1617-1640"
      "order the D5 and NS5 descriptions and retain the infinite throat in the ultraviolet theory",
    atomClaim .ns5Calculation .iiaNS5LowEnergyCalculation .intermediate
      "1660-1709"
      "lift IIA NS5 branes to localized M5 branes at low energy",
    atomClaim .ns5Chart .iiaNS5LowEnergyChart .mainConclusion
      "1660-1709"
      "flow to the six-dimensional (0,2) conformal region described by AdS7 times S4",

    atomClaim .d6Calculation .d6RegimeCalculation .intermediate
      "1729-1836"
      "calculate the infrared Yang-Mills, intermediate IIA, and ultraviolet ALE M-theory regions with y^2=2 N l_p^3 U, orbifold angular period 2pi/N, and zero ALE Riemann curvature",
    atomClaim .d6Chart .d6DescriptionChart .mainConclusion
      "1932-1939"
      "the D6 system flows from ultraviolet M-theory through IIA to infrared Yang-Mills",
    atomClaim .d6Escape .d6MassiveEscape .intermediate
      "1841-1871"
      "a positive-rest-mass geodesic with energy above its rest mass and nonzero escape flux reaches the second eleven-dimensional asymptotic ALE region",
    atomClaim .d6RadiationCalculation .d6ThermalRadiationCalculation
      .intermediate
      "1875-1914"
      "the non-extremal D6 uplift retains y_0^2=2 N l_p^3 U_0 and T_H^2 N l_p^9 epsilon=1 before supplying strictly positive asymptotic Hawking flux",
    atomClaim .d6Radiation .d6ThermalRadiation .intermediate
      "1841-1914"
      "apply the massive-escape result to obtain the actual horizon, Hawking temperature, positive eleven-dimensional bulk flux, and equal worldvolume energy leakage"
      .reconstructedStep,
    atomClaim .d6Obstruction .asymptoticRadiationObstruction .setupPremise
      "1914-1916"
      "radiation into the asymptotic bulk obstructs a closed worldvolume theory"
      .normalizedStatement,
    atomClaim .d6Nondecoupling .noD6DecoupledLimit .mainConclusion
      "1914-1916"
      "there is no decoupled limit for the D6-brane theory"
  ]

def argumentSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateSetup, premises := [], conclusion := .setup,
      inference := .introduce, justification := .physicalPrinciple,
      sources := [source "395-407" "state the common Dp field-theory setup"] },
    { id := .supplyD2LocalSetup, premises := [], conclusion := .d2Local,
      inference := .introduce, justification := .physicalPrinciple,
      sources := [source "638-649" "state the D2-local worldvolume setup"] },
    { id := .deriveD2Setup, premises := [.setup, .d2Local],
      conclusion := .d2Setup, inference := .logicalComposition,
      justification := .logicalRule,
      sources := [source "395-407, 638-649"
        "join common and D2-local setup data" .reconstructedStep] },
    { id := .stateD2Limit, premises := [], conclusion := .d2Limit,
      inference := .introduce, justification := .physicalPrinciple,
      sources := [source "638-649" "state the selected D2 field-theory limit"] },
    { id := .supplyD2DecouplingCalculation,
      premises := [],
      conclusion := .d2DecouplingCalculation,
      inference := .computation, justification := .paperDerivation,
      sources := [source "638-649"
        "supply the implication from D2 setup and limit to worldvolume/bulk separation"] },
    { id := .deriveD2Decoupling,
      premises := [.d2Setup, .d2Limit, .d2DecouplingCalculation],
      conclusion := .d2DecouplingResult,
      inference := .logicalComposition, justification := .logicalRule,
      sources := [source "638-649" "assemble the surviving decoupled worldvolume sector"
        .reconstructedStep] },

    { id := .supplyEffectiveCouplingCalculation, premises := [],
      conclusion := .effectiveCoupling,
      inference := .computation, justification := .paperDerivation,
      sources := [source "419-430, 464-476" "compute the running dimensionless coupling"] },
    { id := .supplyValidityWindowCalculation,
      premises := [], conclusion := .validityWindow,
      inference := .approximation, justification := .controlledApproximation,
      sources := [source "595-609" "impose curvature and dilaton control"] },
    { id := .deriveNonoverlap, premises := [.validityWindow],
      conclusion := .nonoverlap,
      inference := .logicalComposition, justification := .logicalRule,
      sources := [source "595-609" "compare the strict weak- and strong-coupling inequalities"
        .reconstructedStep] },

    { id := .supplyD2RegimeCalculation, premises := [],
      conclusion := .d2Calculation, inference := .computation,
      justification := .paperDerivation,
      sources := [source "638-764, 1012-1027" "calculate the D2 thresholds"] },
    { id := .deriveD2Chart, premises := [.d2Calculation],
      conclusion := .d2Chart, inference := .logicalComposition,
      justification := .logicalRule,
      sources := [source "1012-1027" "assemble the D2 description chart"] },

    { id := .supplyD1RegimeCalculation, premises := [],
      conclusion := .d1Calculation, inference := .computation,
      justification := .paperDerivation,
      sources := [source "1074-1178" "calculate the D1 thresholds"] },
    { id := .deriveD1Chart, premises := [.d1Calculation],
      conclusion := .d1Chart, inference := .logicalComposition,
      justification := .logicalRule,
      sources := [source "1180-1194" "assemble the D1 description chart"] },

    { id := .supplyD0RegimeCalculation, premises := [],
      conclusion := .d0Calculation, inference := .computation,
      justification := .paperDerivation,
      sources := [source "1201-1334" "calculate the D0 and matrix-black-hole thresholds"] },
    { id := .deriveD0Chart, premises := [.d0Calculation],
      conclusion := .d0Chart, inference := .logicalComposition,
      justification := .logicalRule,
      sources := [source "1201-1334" "assemble the D0 description chart"] },

    { id := .supplyD4RegimeCalculation, premises := [],
      conclusion := .d4Calculation, inference := .computation,
      justification := .paperDerivation,
      sources := [source "1436-1515" "calculate the D4 and M5 thresholds"] },
    { id := .deriveD4Chart, premises := [.d4Calculation],
      conclusion := .d4Chart, inference := .logicalComposition,
      justification := .logicalRule,
      sources := [source "1523-1531" "assemble the D4 description chart"] },

    { id := .supplyD5RegimeCalculation, premises := [],
      conclusion := .d5Calculation, inference := .computation,
      justification := .paperDerivation,
      sources := [source "1553-1613" "calculate the D5 and S-dual NS5 thresholds"] },
    { id := .deriveD5Chart, premises := [.d5Calculation],
      conclusion := .d5Chart, inference := .logicalComposition,
      justification := .logicalRule,
      sources := [source "1617-1640" "assemble the D5 description chart"] },
    { id := .supplyNS5Calculation, premises := [],
      conclusion := .ns5Calculation, inference := .computation,
      justification := .paperDerivation,
      sources := [source "1660-1709" "calculate the localized M5 low-energy region"] },
    { id := .deriveNS5Chart, premises := [.ns5Calculation],
      conclusion := .ns5Chart, inference := .logicalComposition,
      justification := .logicalRule,
      sources := [source "1660-1709" "identify the infrared (0,2) conformal region"] },

    { id := .supplyD6RegimeCalculation, premises := [],
      conclusion := .d6Calculation, inference := .computation,
      justification := .paperDerivation,
      sources := [source "1729-1836" "calculate the D6 description thresholds"] },
    { id := .deriveD6Chart, premises := [.d6Calculation],
      conclusion := .d6Chart, inference := .logicalComposition,
      justification := .logicalRule,
      sources := [source "1932-1939" "assemble the D6 description chart"] },
    { id := .stateD6Escape, premises := [],
      conclusion := .d6Escape, inference := .computation,
      justification := .paperDerivation,
      sources := [source "1841-1871" "identify escaping massive geodesics"] },
    { id := .supplyD6RadiationCalculation, premises := [],
      conclusion := .d6RadiationCalculation, inference := .computation,
      justification := .paperDerivation,
      sources := [source "1875-1914"
        "supply the thermal-radiation implication from the non-extremal uplift"] },
    { id := .deriveD6Radiation,
      premises := [.d6Escape, .d6RadiationCalculation],
      conclusion := .d6Radiation, inference := .logicalComposition,
      justification := .logicalRule,
      sources := [source "1841-1914"
        "apply the escape calculation to the thermal-radiation implication"
        .reconstructedStep] },
    { id := .stateD6Obstruction, premises := [],
      conclusion := .d6Obstruction, inference := .introduce,
      justification := .physicalPrinciple,
      sources := [source "1914-1916" "interpret asymptotic radiation as failure of decoupling"] },
    { id := .deriveD6Nondecoupling,
      premises := [.d6Radiation, .d6Obstruction],
      conclusion := .d6Nondecoupling,
      inference := .logicalComposition, justification := .logicalRule,
      sources := [source "1914-1916" "conclude that no decoupled D6 limit exists"] }
  ]

def argument : PaperArgument ClaimId StepId Atom :=
  { title :=
      "Itzhaki-Maldacena-Sonnenschein-Yankielowicz Dp-brane regimes (1998)"
    sources := [source "121-153" "abstract and scope of the original paper"]
    claims := claims
    steps := argumentSteps
    mainConclusion := .d6Nondecoupling }

def d2WorldvolumeDecouplingRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .d2WorldvolumeDecoupling
    kind := .openStringFieldTheoryLimit
    dependsOn := []
    steps := [.stateSetup, .supplyD2LocalSetup, .deriveD2Setup,
      .stateD2Limit,
      .supplyD2DecouplingCalculation, .deriveD2Decoupling]
    outputs := [.d2DecouplingResult] }

def generalValidityRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .generalValidity
    kind := .effectiveCouplingRegimeAnalysis
    dependsOn := []
    steps := [.supplyEffectiveCouplingCalculation,
      .supplyValidityWindowCalculation, .deriveNonoverlap]
    outputs := [.effectiveCoupling, .validityWindow, .nonoverlap] }

def d2FlowRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .d2Flow, kind := .d2ToM2Flow, dependsOn := []
    steps := [.supplyD2RegimeCalculation, .deriveD2Chart]
    outputs := [.d2Chart] }

def d1FlowRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .d1Flow, kind := .d1StringInterpolation, dependsOn := []
    steps := [.supplyD1RegimeCalculation, .deriveD1Chart]
    outputs := [.d1Chart] }

def d0FlowRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .d0Flow, kind := .d0MatrixTheoryFlow, dependsOn := []
    steps := [.supplyD0RegimeCalculation, .deriveD0Chart]
    outputs := [.d0Chart] }

def d4FlowRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .d4Flow, kind := .d4ToM5Flow, dependsOn := []
    steps := [.supplyD4RegimeCalculation, .deriveD4Chart]
    outputs := [.d4Chart] }

def fivebraneFlowsRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .fivebraneFlows, kind := .d5AndNS5Flow, dependsOn := []
    steps := [.supplyD5RegimeCalculation, .deriveD5Chart,
      .supplyNS5Calculation, .deriveNS5Chart]
    outputs := [.d5Chart, .ns5Chart] }

def d6NondecouplingRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .d6Nondecoupling, kind := .asymptoticBulkObstruction,
    dependsOn := []
    steps := [.supplyD6RegimeCalculation, .deriveD6Chart,
      .stateD6Escape, .supplyD6RadiationCalculation,
      .deriveD6Radiation, .stateD6Obstruction,
      .deriveD6Nondecoupling]
    outputs := [.d6Chart, .d6Nondecoupling] }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument
    routes := [d2WorldvolumeDecouplingRoute, generalValidityRoute,
      d2FlowRoute, d1FlowRoute, d0FlowRoute, d4FlowRoute,
      fivebraneFlowsRoute, d6NondecouplingRoute] }

theorem argument_wellFormed : argument.wellFormed = true := by
  native_decide

theorem argument_auditable : argument.auditable = true := by
  native_decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  native_decide

theorem route_order_is_valid :
    routedArgument.routeOrderValid = true := by native_decide

theorem route_outputs_are_produced :
    routedArgument.routeOutputsProduced = true := by native_decide

theorem reductio_scopes_are_route_local :
    routedArgument.reductioScopesAreRouteLocal = true := by native_decide

theorem route_outputs_discharge_temporary_assumptions :
    routedArgument.routeOutputsDischargeTemporaryAssumptions = true := by
  native_decide

theorem routes_have_exact_predecessor_graph :
    d2WorldvolumeDecouplingRoute.dependsOn = [] ∧
      generalValidityRoute.dependsOn = [] ∧
      d2FlowRoute.dependsOn = [] ∧
      d1FlowRoute.dependsOn = [] ∧
      d0FlowRoute.dependsOn = [] ∧
      d4FlowRoute.dependsOn = [] ∧
      fivebraneFlowsRoute.dependsOn = [] ∧
      d6NondecouplingRoute.dependsOn = [] := by
  native_decide

theorem early_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateSetup = some ([], .setup) ∧
      argument.stepRule? .supplyD2LocalSetup = some ([], .d2Local) ∧
      argument.stepRule? .stateD2Limit = some ([], .d2Limit) ∧
      argument.stepRule? .supplyD2DecouplingCalculation =
        some ([], .d2DecouplingCalculation) ∧
      argument.stepRule? .supplyEffectiveCouplingCalculation =
        some ([], .effectiveCoupling) ∧
      argument.stepRule? .supplyValidityWindowCalculation =
        some ([], .validityWindow) ∧
      argument.stepRule? .supplyD2RegimeCalculation =
        some ([], .d2Calculation) ∧
      argument.stepRule? .supplyD1RegimeCalculation =
        some ([], .d1Calculation) := by
  native_decide

theorem late_source_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyD0RegimeCalculation =
        some ([], .d0Calculation) ∧
      argument.stepRule? .supplyD4RegimeCalculation =
        some ([], .d4Calculation) ∧
      argument.stepRule? .supplyD5RegimeCalculation =
        some ([], .d5Calculation) ∧
      argument.stepRule? .supplyNS5Calculation =
        some ([], .ns5Calculation) ∧
      argument.stepRule? .supplyD6RegimeCalculation =
        some ([], .d6Calculation) ∧
      argument.stepRule? .stateD6Escape = some ([], .d6Escape) ∧
      argument.stepRule? .supplyD6RadiationCalculation =
        some ([], .d6RadiationCalculation) ∧
      argument.stepRule? .stateD6Obstruction =
        some ([], .d6Obstruction) := by
  native_decide

theorem early_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveD2Setup =
        some ([.setup, .d2Local], .d2Setup) ∧
      argument.stepRule? .deriveD2Decoupling =
        some ([.d2Setup, .d2Limit, .d2DecouplingCalculation],
          .d2DecouplingResult) ∧
      argument.stepRule? .deriveNonoverlap =
        some ([.validityWindow], .nonoverlap) ∧
      argument.stepRule? .deriveD2Chart =
        some ([.d2Calculation], .d2Chart) ∧
      argument.stepRule? .deriveD1Chart =
        some ([.d1Calculation], .d1Chart) ∧
      argument.stepRule? .deriveD0Chart =
        some ([.d0Calculation], .d0Chart) := by
  native_decide

theorem late_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveD4Chart =
        some ([.d4Calculation], .d4Chart) ∧
      argument.stepRule? .deriveD5Chart =
        some ([.d5Calculation], .d5Chart) ∧
      argument.stepRule? .deriveNS5Chart =
        some ([.ns5Calculation], .ns5Chart) ∧
      argument.stepRule? .deriveD6Chart =
        some ([.d6Calculation], .d6Chart) ∧
      argument.stepRule? .deriveD6Radiation =
        some ([.d6Escape, .d6RadiationCalculation], .d6Radiation) ∧
      argument.stepRule? .deriveD6Nondecoupling =
        some ([.d6Radiation, .d6Obstruction], .d6Nondecoupling) := by
  native_decide

theorem supergravity_window_retains_controlled_approximation_status :
    argument.claimDependsOnJustification
      .validityWindow .controlledApproximation = true := by
  native_decide

theorem d6_nondecoupling_retains_physical_obstruction :
    argument.claimDependsOnJustification
      .d6Nondecoupling .physicalPrinciple = true := by
  native_decide

end PhysicsLogic.Papers.ItzhakiMaldacenaSonnenscheinYankielowicz1998
