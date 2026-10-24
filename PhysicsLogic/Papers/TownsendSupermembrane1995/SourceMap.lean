import PhysicsLogic.Logic.Route

/-!
# Townsend 1995 Source Map

Auxiliary provenance and paper order for the formalization of
*The eleven-dimensional supermembrane revisited*. Semantic content lives in
the paper root and coverage module.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.TownsendSupermembrane1995

open PhysicsLogic.Logic

inductive Atom where
  | lowEnergySetup
  | lowEnergyCalculation
  | lowEnergyResult
  | membraneSetup
  | membraneAssessment
  | discreteSpectrumAssumption
  | membraneResult
  | chargedTowerSetup
  | chargedTowerCalculation
  | chargedTowerResult
  | kaluzaKleinSetup
  | kaluzaKleinCalculation
  | originInterpretation
  | originResult
  | sixbraneSetup
  | sixbraneCalculation
  | sixbraneResult
  | braneOriginSetup
  | braneOriginCalculation
  | braneDemocracyInterpretation
  | braneOriginResult
  | scopeAssessment
  | completeResult
deriving DecidableEq, Repr

inductive ClaimId where
  | lowEnergySetup
  | lowEnergyCalculation
  | lowEnergyResult
  | membraneSetup
  | membraneAssessment
  | discreteSpectrumAssumption
  | membraneResult
  | chargedTowerSetup
  | chargedTowerCalculation
  | chargedTowerResult
  | kaluzaKleinSetup
  | kaluzaKleinCalculation
  | originInterpretation
  | originResult
  | sixbraneSetup
  | sixbraneCalculation
  | sixbraneResult
  | braneOriginSetup
  | braneOriginCalculation
  | braneDemocracyInterpretation
  | braneOriginResult
  | scopeAssessment
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateLowEnergySetup
  | supplyLowEnergyCalculation
  | deriveLowEnergyResult
  | stateMembraneSetup
  | recordMembraneAssessment
  | assumeDiscreteSpectrum
  | deriveMembraneResult
  | stateChargedTowerSetup
  | supplyChargedTowerCalculation
  | deriveChargedTowerResult
  | stateKaluzaKleinSetup
  | supplyKaluzaKleinCalculation
  | interpretCompactifiedOrigin
  | deriveOriginResult
  | stateSixbraneSetup
  | supplySixbraneCalculation
  | deriveSixbraneResult
  | stateBraneOriginSetup
  | supplyBraneOriginCalculation
  | interpretBraneDemocracy
  | deriveBraneOriginResult
  | recordScopeAssessment
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | lowEnergyReduction
  | membraneIdentity
  | chargedBlackHoleTower
  | kaluzaKleinIdentification
  | regularSixbraneLift
  | braneOriginAssessment
  | scope
  | completeAssessment
deriving DecidableEq, Repr

inductive RouteKind where
  | masslessCircleReduction
  | conjecturalFundamentalSolitonIdentity
  | protectedQuantizedBlackHoleTower
  | nonperturbativeKaluzaKleinIdentification
  | regularHigherDimensionalLift
  | extendedObjectOriginSynthesis
  | unresolvedScope
  | completePaperSynthesis
deriving DecidableEq, Repr

def originalPaper
    (lines description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "P. K. Townsend, The eleven-dimensional supermembrane revisited, arXiv:hep-th/9501068v1 (1995)"
    locator := "author TeX lines " ++ lines ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .lowEnergySetup .lowEnergySetup .setupPremise
      [originalPaper "121-130"
        "select Type IIA supergravity and circle-reduced eleven-dimensional supergravity"],
    paperClaim .lowEnergyCalculation .lowEnergyCalculation .intermediate
      [originalPaper "121-130"
        "match massless fields, the KK dilaton, and double-dimensional reduction to the Green-Schwarz string"
        .reconstructedStep],
    paperClaim .lowEnergyResult .lowEnergyResult .mainConclusion
      [originalPaper "121-147"
        "use the massless match as the starting evidence for a compactified eleven-dimensional interpretation"],

    paperClaim .membraneSetup .membraneSetup .setupPremise
      [originalPaper "168-183"
        "combine source-free kappa symmetry, the solitonic membrane, and analytic horizon continuation"],
    paperClaim .membraneAssessment .membraneAssessment .evidence
      [originalPaper "183-198"
        "argue that identifying fundamental and solitonic membranes gives a finite gravitational core and positive spike energy"],
    paperClaim .discreteSpectrumAssumption .discreteSpectrumAssumption
      .setupPremise
      [originalPaper "198-206"
        "explicitly assume a discrete fully nonperturbative supermembrane spectrum"],
    paperClaim .membraneResult .membraneResult .mainConclusion
      [originalPaper "168-206"
        "retain the membrane identity and discrete spectrum as conjectural and assumed inputs"],

    paperClaim .chargedTowerSetup .chargedTowerSetup .setupPremise
      [originalPaper "208-237"
        "select half-supersymmetric charged black holes and their magnetic sixbrane dual"],
    paperClaim .chargedTowerCalculation .chargedTowerCalculation .intermediate
      [originalPaper "220-242"
        "invoke expected exact semiclassical quantization, generalized Dirac quantization, and charge-proportional mass"
        .reconstructedStep],
    paperClaim .chargedTowerResult .chargedTowerResult .mainConclusion
      [originalPaper "228-242"
        "obtain a quantized BPS black-hole charge and mass tower"],

    paperClaim .kaluzaKleinSetup .kaluzaKleinSetup .setupPremise
      [originalPaper "208-225"
        "compare the nonperturbative Type IIA charged tower with circle KK modes"],
    paperClaim .kaluzaKleinCalculation .kaluzaKleinCalculation .intermediate
      [originalPaper "228-250"
        "match the allowed charges, mass units, and remaining quantum numbers"
        .reconstructedStep],
    paperClaim .originInterpretation .originInterpretation .intermediate
      [originalPaper "250-267"
        "conjecture that the black-hole and KK descriptions refer to the same states and interpret that identity as compactified-origin support"],
    paperClaim .originResult .originResult .evidence
      [originalPaper "101-109; 244-267"
        "use the identified tower as evidence for a compactified supermembrane origin"],

    paperClaim .sixbraneSetup .sixbraneSetup .setupPremise
      [originalPaper "274-283" "select the magnetic Type IIA sixbrane and its eleven-dimensional metric"],
    paperClaim .sixbraneCalculation .sixbraneCalculation .intermediate
      [originalPaper "279-330"
        "retain equations (1)-(6), solve the vacuum equations, impose the circle period, and reduce the regular metric to the Type IIA sixbrane"
        .reconstructedStep],
    paperClaim .sixbraneResult .sixbraneResult .mainConclusion
      [originalPaper "302-330"
        "retain the printed metric package and identify the sixbrane as a nonsingular eleven-dimensional KK magnetic object"],

    paperClaim .braneOriginSetup .braneOriginSetup .setupPremise
      [originalPaper "332-347"
        "collect the string, membrane, fourbrane, fivebrane, and sixbrane lifts"],
    paperClaim .braneOriginCalculation .braneOriginCalculation .intermediate
      [originalPaper "332-347"
        "use double-dimensional reductions, periodic arrays, and the regular fivebrane extension"
        .reconstructedStep],
    paperClaim .braneDemocracyInterpretation .braneDemocracyInterpretation
      .intermediate
      [originalPaper "354-364"
        "identify fundamental and solitonic extended objects and interpret the resulting spectrum as p-brane democracy"],
    paperClaim .braneOriginResult .braneOriginResult .mainConclusion
      [originalPaper "332-364"
        "support a common eleven-dimensional origin for the Type IIA extended-object spectrum"],

    paperClaim .scopeAssessment .scopeAssessment .intermediate
      [originalPaper "208-211; 350-378"
        "leave the exact interacting spectrum, a Type IIB analogue, and a dual fivebrane quantum theory unresolved"],
    paperClaim .completeResult .completeResult .mainConclusion
      [originalPaper "101-109; 121-378" "complete qualified paper assessment"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateLowEnergySetup, premises := [], conclusion := .lowEnergySetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyLowEnergyCalculation, premises := [],
      conclusion := .lowEnergyCalculation, inference := .reduction,
      justification := .importedResult },
    { id := .deriveLowEnergyResult,
      premises := [.lowEnergySetup, .lowEnergyCalculation],
      conclusion := .lowEnergyResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateMembraneSetup, premises := [], conclusion := .membraneSetup,
      inference := .introduce, justification := .importedResult },
    { id := .recordMembraneAssessment, premises := [],
      conclusion := .membraneAssessment, inference := .evidentialSupport,
      justification := .conjecture },
    { id := .assumeDiscreteSpectrum, premises := [],
      conclusion := .discreteSpectrumAssumption, inference := .introduce,
      justification := .authorExpectation },
    { id := .deriveMembraneResult,
      premises := [.membraneSetup, .membraneAssessment,
        .discreteSpectrumAssumption],
      conclusion := .membraneResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .stateChargedTowerSetup,
      premises := [.lowEnergyResult, .discreteSpectrumAssumption],
      conclusion := .chargedTowerSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyChargedTowerCalculation,
      premises := [], conclusion := .chargedTowerCalculation,
      inference := .computation, justification := .authorExpectation },
    { id := .deriveChargedTowerResult,
      premises := [.chargedTowerSetup, .chargedTowerCalculation],
      conclusion := .chargedTowerResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateKaluzaKleinSetup,
      premises := [.lowEnergyResult, .chargedTowerResult],
      conclusion := .kaluzaKleinSetup, inference := .introduce,
      justification := .logicalRule },
    { id := .supplyKaluzaKleinCalculation,
      premises := [], conclusion := .kaluzaKleinCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .interpretCompactifiedOrigin,
      premises := [], conclusion := .originInterpretation,
      inference := .logicalComposition, justification := .conjecture },
    { id := .deriveOriginResult,
      premises := [.kaluzaKleinSetup, .kaluzaKleinCalculation,
        .originInterpretation], conclusion := .originResult,
      inference := .evidentialSupport, justification := .interpretiveInference },

    { id := .stateSixbraneSetup, premises := [], conclusion := .sixbraneSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplySixbraneCalculation, premises := [],
      conclusion := .sixbraneCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveSixbraneResult,
      premises := [.sixbraneSetup, .sixbraneCalculation],
      conclusion := .sixbraneResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateBraneOriginSetup,
      premises := [.membraneResult, .sixbraneResult],
      conclusion := .braneOriginSetup, inference := .introduce,
      justification := .logicalRule },
    { id := .supplyBraneOriginCalculation, premises := [],
      conclusion := .braneOriginCalculation, inference := .reduction,
      justification := .importedResult },
    { id := .interpretBraneDemocracy,
      premises := [],
      conclusion := .braneDemocracyInterpretation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveBraneOriginResult,
      premises := [.braneOriginSetup, .braneOriginCalculation,
        .braneDemocracyInterpretation], conclusion := .braneOriginResult,
      inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .recordScopeAssessment,
      premises := [.membraneResult, .sixbraneResult, .braneOriginResult],
      conclusion := .scopeAssessment, inference := .obstruction,
      justification := .openObligation },
    { id := .assembleCompleteResult,
      premises := [.lowEnergyResult, .membraneResult, .chargedTowerResult,
        .originResult, .sixbraneResult, .braneOriginResult, .scopeAssessment],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .logicalRule }
  ]

def stepSources : StepId -> List SourceRef
  | .stateLowEnergySetup => [originalPaper "121-130" "massless reductions"]
  | .supplyLowEnergyCalculation => [originalPaper "121-130" "field and worldvolume reduction"]
  | .deriveLowEnergyResult => [originalPaper "121-147" "eleven-dimensional candidate"]
  | .stateMembraneSetup => [originalPaper "168-183" "source-free solitonic membrane"]
  | .recordMembraneAssessment => [originalPaper "183-198" "finite-core argument"]
  | .assumeDiscreteSpectrum => [originalPaper "198-200" "explicit spectrum assumption"]
  | .deriveMembraneResult => [originalPaper "168-206" "qualified identity"]
  | .stateChargedTowerSetup => [originalPaper "208-237" "charged black holes and dual sixbrane"]
  | .supplyChargedTowerCalculation => [originalPaper "220-242" "BPS and Dirac calculation"]
  | .deriveChargedTowerResult => [originalPaper "228-242" "quantized tower"]
  | .stateKaluzaKleinSetup => [originalPaper "208-225" "KK comparison"]
  | .supplyKaluzaKleinCalculation => [originalPaper "228-250" "charge and mass match"]
  | .interpretCompactifiedOrigin => [originalPaper "250-267" "state identity conjecture"]
  | .deriveOriginResult => [originalPaper "101-109; 244-267" "compactified-origin evidence"]
  | .stateSixbraneSetup => [originalPaper "274-283" "eleven-dimensional metric"]
  | .supplySixbraneCalculation =>
      [originalPaper "279-330" "equations (1)-(6), period, and regular reduction"]
  | .deriveSixbraneResult => [originalPaper "302-330" "regular sixbrane lift"]
  | .stateBraneOriginSetup => [originalPaper "332-347" "remaining p-branes"]
  | .supplyBraneOriginCalculation => [originalPaper "332-347" "reductions and arrays"]
  | .interpretBraneDemocracy => [originalPaper "354-364" "p-brane democracy"]
  | .deriveBraneOriginResult => [originalPaper "332-364" "extended-object synthesis"]
  | .recordScopeAssessment => [originalPaper "208-211; 350-378" "open scope"]
  | .assembleCompleteResult => [originalPaper "101-109; 121-378" "paper synthesis"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "The eleven-dimensional supermembrane revisited (1995)"
    sources := [originalPaper "101-378" "complete original paper"]
    claims := claims
    steps := steps
    mainConclusion := .completeResult }

def lowEnergyRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .lowEnergyReduction, kind := .masslessCircleReduction,
    dependsOn := [],
    steps := [.stateLowEnergySetup, .supplyLowEnergyCalculation,
      .deriveLowEnergyResult], outputs := [.lowEnergyResult] }

def membraneRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .membraneIdentity, kind := .conjecturalFundamentalSolitonIdentity,
    dependsOn := [],
    steps := [.stateMembraneSetup, .recordMembraneAssessment,
      .assumeDiscreteSpectrum, .deriveMembraneResult],
    outputs := [.discreteSpectrumAssumption, .membraneResult] }

def chargedTowerRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .chargedBlackHoleTower, kind := .protectedQuantizedBlackHoleTower,
    dependsOn := [.lowEnergyReduction, .membraneIdentity],
    steps := [.stateChargedTowerSetup, .supplyChargedTowerCalculation,
      .deriveChargedTowerResult], outputs := [.chargedTowerResult] }

def kaluzaKleinRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .kaluzaKleinIdentification,
    kind := .nonperturbativeKaluzaKleinIdentification,
    dependsOn := [.lowEnergyReduction, .chargedBlackHoleTower],
    steps := [.stateKaluzaKleinSetup, .supplyKaluzaKleinCalculation,
      .interpretCompactifiedOrigin, .deriveOriginResult],
    outputs := [.originResult] }

def sixbraneRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .regularSixbraneLift, kind := .regularHigherDimensionalLift,
    dependsOn := [],
    steps := [.stateSixbraneSetup, .supplySixbraneCalculation,
      .deriveSixbraneResult], outputs := [.sixbraneResult] }

def braneOriginRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .braneOriginAssessment, kind := .extendedObjectOriginSynthesis,
    dependsOn := [.membraneIdentity, .regularSixbraneLift],
    steps := [.stateBraneOriginSetup, .supplyBraneOriginCalculation,
      .interpretBraneDemocracy, .deriveBraneOriginResult],
    outputs := [.braneOriginResult] }

def scopeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scope, kind := .unresolvedScope,
    dependsOn := [.membraneIdentity, .regularSixbraneLift,
      .braneOriginAssessment],
    steps := [.recordScopeAssessment], outputs := [.scopeAssessment] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeAssessment, kind := .completePaperSynthesis,
    dependsOn := [.lowEnergyReduction, .membraneIdentity,
      .chargedBlackHoleTower, .kaluzaKleinIdentification,
      .regularSixbraneLift, .braneOriginAssessment, .scope],
    steps := [.assembleCompleteResult], outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [lowEnergyRoute, membraneRoute, chargedTowerRoute, kaluzaKleinRoute,
    sixbraneRoute, braneOriginRoute, scopeRoute, completeRoute]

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
    lowEnergyRoute.dependsOn = [] ∧
      membraneRoute.dependsOn = [] ∧
      chargedTowerRoute.dependsOn =
        [.lowEnergyReduction, .membraneIdentity] ∧
      kaluzaKleinRoute.dependsOn =
        [.lowEnergyReduction, .chargedBlackHoleTower] ∧
      sixbraneRoute.dependsOn = [] ∧
      braneOriginRoute.dependsOn =
        [.membraneIdentity, .regularSixbraneLift] ∧
      scopeRoute.dependsOn =
        [.membraneIdentity, .regularSixbraneLift,
          .braneOriginAssessment] ∧
      completeRoute.dependsOn =
        [.lowEnergyReduction, .membraneIdentity,
          .chargedBlackHoleTower, .kaluzaKleinIdentification,
          .regularSixbraneLift, .braneOriginAssessment, .scope] := by
  native_decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds lowEnergyRoute = [] ∧
      routedArgument.routeDependencyIds membraneRoute = [] ∧
      routedArgument.routeDependencyIds chargedTowerRoute =
        [.lowEnergyReduction, .membraneIdentity] ∧
      routedArgument.routeDependencyIds kaluzaKleinRoute =
        [.lowEnergyReduction, .chargedBlackHoleTower,
          .membraneIdentity] ∧
      routedArgument.routeDependencyIds sixbraneRoute = [] ∧
      routedArgument.routeDependencyIds braneOriginRoute =
        [.membraneIdentity, .regularSixbraneLift] ∧
      routedArgument.routeDependencyIds scopeRoute =
        [.membraneIdentity, .regularSixbraneLift,
          .braneOriginAssessment] ∧
      routedArgument.routeDependencyIds completeRoute =
        [.lowEnergyReduction, .membraneIdentity,
          .chargedBlackHoleTower, .kaluzaKleinIdentification,
          .regularSixbraneLift, .braneOriginAssessment, .scope] := by
  native_decide

-- Calculations and interpretation bridges are implication-valued source
-- contracts. The discrete spectrum is an explicit author assumption.
theorem calculation_interpretation_and_assumption_inputs_are_independent :
    argument.stepRule? .supplyLowEnergyCalculation =
        some ([], .lowEnergyCalculation) ∧
      argument.stepRule? .recordMembraneAssessment =
        some ([], .membraneAssessment) ∧
      argument.stepRule? .assumeDiscreteSpectrum =
        some ([], .discreteSpectrumAssumption) ∧
      argument.stepRule? .supplyChargedTowerCalculation =
        some ([], .chargedTowerCalculation) ∧
      argument.stepRule? .supplyKaluzaKleinCalculation =
        some ([], .kaluzaKleinCalculation) ∧
      argument.stepRule? .interpretCompactifiedOrigin =
        some ([], .originInterpretation) ∧
      argument.stepRule? .supplySixbraneCalculation =
        some ([], .sixbraneCalculation) ∧
      argument.stepRule? .supplyBraneOriginCalculation =
        some ([], .braneOriginCalculation) ∧
      argument.stepRule? .interpretBraneDemocracy =
        some ([], .braneDemocracyInterpretation) := by
  native_decide

theorem dependent_setup_steps_name_certified_outputs :
    argument.stepRule? .stateChargedTowerSetup =
        some ([.lowEnergyResult, .discreteSpectrumAssumption],
          .chargedTowerSetup) ∧
      argument.stepRule? .stateKaluzaKleinSetup =
        some ([.lowEnergyResult, .chargedTowerResult],
          .kaluzaKleinSetup) ∧
      argument.stepRule? .stateBraneOriginSetup =
        some ([.membraneResult, .sixbraneResult],
          .braneOriginSetup) ∧
      argument.stepRule? .recordScopeAssessment =
        some ([.membraneResult, .sixbraneResult, .braneOriginResult],
          .scopeAssessment) := by
  native_decide

theorem result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveLowEnergyResult =
        some ([.lowEnergySetup, .lowEnergyCalculation],
          .lowEnergyResult) ∧
      argument.stepRule? .deriveMembraneResult =
        some ([.membraneSetup, .membraneAssessment,
          .discreteSpectrumAssumption], .membraneResult) ∧
      argument.stepRule? .deriveChargedTowerResult =
        some ([.chargedTowerSetup, .chargedTowerCalculation],
          .chargedTowerResult) ∧
      argument.stepRule? .deriveOriginResult =
        some ([.kaluzaKleinSetup, .kaluzaKleinCalculation,
          .originInterpretation], .originResult) ∧
      argument.stepRule? .deriveSixbraneResult =
        some ([.sixbraneSetup, .sixbraneCalculation],
          .sixbraneResult) ∧
      argument.stepRule? .deriveBraneOriginResult =
        some ([.braneOriginSetup, .braneOriginCalculation,
          .braneDemocracyInterpretation], .braneOriginResult) ∧
      argument.stepRule? .assembleCompleteResult =
        some ([.lowEnergyResult, .membraneResult, .chargedTowerResult,
          .originResult, .sixbraneResult, .braneOriginResult,
          .scopeAssessment], .completeResult) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.stepRule? .stateChargedTowerSetup =
        some ([.lowEnergyResult, .discreteSpectrumAssumption],
          .chargedTowerSetup) ∧
      argument.stepRule? .stateKaluzaKleinSetup =
        some ([.lowEnergyResult, .chargedTowerResult],
          .kaluzaKleinSetup) ∧
      argument.stepRule? .stateBraneOriginSetup =
        some ([.membraneResult, .sixbraneResult],
          .braneOriginSetup) ∧
      argument.stepRule? .recordScopeAssessment =
        some ([.membraneResult, .sixbraneResult, .braneOriginResult],
          .scopeAssessment) ∧
      argument.stepRule? .assembleCompleteResult =
        some ([.lowEnergyResult, .membraneResult, .chargedTowerResult,
          .originResult, .sixbraneResult, .braneOriginResult,
          .scopeAssessment], .completeResult) := by
  native_decide

theorem membrane_result_retains_conjecture_and_expected_spectrum :
    argument.ClaimReliesOnJustification .membraneResult .conjecture ∧
      argument.ClaimReliesOnJustification
        .membraneResult .authorExpectation := by
  decide

theorem origin_result_retains_conjectural_identification :
    argument.ClaimReliesOnJustification .originResult .conjecture := by
  decide

theorem complete_result_retains_open_scope :
    argument.ClaimReliesOnJustification .completeResult .openObligation := by
  decide

end PhysicsLogic.Papers.TownsendSupermembrane1995
