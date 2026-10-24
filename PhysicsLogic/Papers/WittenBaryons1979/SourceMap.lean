import PhysicsLogic.Logic.Route

/-!
# Witten 1979 Source Map

This file records provenance, paper order, and route dependencies for
`PhysicsLogic.Papers.WittenBaryons1979`.  It is auxiliary audit data, not the
physics formalization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.WittenBaryons1979

open PhysicsLogic.Logic

inductive Atom where
  | planarSetup
  | planarSelectionInputs
  | planarCalculation
  | planarResult
  | confinementInput
  | mesonCalculation
  | mesonResult
  | phenomenologyInputs
  | phenomenologyCalculation
  | phenomenologyResult
  | baryonSetup
  | baryonCalculation
  | printedLeadingBaryonMassBalance
  | baryonResult
  | hartreeLocalSetup
  | hartreeCalculation
  | printedStaticHartreeFormula
  | hartreeResult
  | scatteringCalculation
  | scatteringResult
  | excitationCalculation
  | excitationResult
  | productionInputs
  | productionCalculation
  | productionResult
  | lightQuarkSetup
  | stationaryPhaseCalculation
  | relativisticHartreeResult
  | analogyInputs
  | analogyCalculation
  | analogyResult
deriving DecidableEq, Repr

inductive ClaimId where
  | planarSetup
  | planarSelectionInputs
  | planarCalculation
  | planarResult
  | confinementInput
  | mesonCalculation
  | mesonResult
  | phenomenologyInputs
  | phenomenologyCalculation
  | phenomenologyResult
  | baryonSetup
  | baryonCalculation
  | baryonMassFormula
  | baryonResult
  | hartreeLocalSetup
  | hartreeCalculation
  | staticHartreeFormula
  | hartreeResult
  | scatteringCalculation
  | scatteringResult
  | excitationCalculation
  | excitationResult
  | productionInputs
  | productionCalculation
  | productionResult
  | lightQuarkSetup
  | stationaryPhaseCalculation
  | relativisticHartreeResult
  | analogyInputs
  | analogyCalculation
  | analogyResult
deriving DecidableEq, Repr

inductive StepId where
  | statePlanarSetup
  | statePlanarSelectionInputs
  | supplyPlanarCalculation
  | derivePlanarResult
  | stateConfinement
  | supplyMesonCalculation
  | deriveMesonResult
  | statePhenomenologyInputs
  | supplyPhenomenologyCalculation
  | derivePhenomenologyResult
  | stateBaryonSetup
  | supplyBaryonCalculation
  | deriveBaryonResult
  | retainPrintedLeadingBaryonMassBalance
  | stateHartreeSetup
  | supplyHartreeCalculation
  | deriveHartreeResult
  | retainPrintedStaticHartreeFormula
  | supplyScatteringCalculation
  | deriveScatteringResult
  | supplyExcitationCalculation
  | deriveExcitationResult
  | stateProductionInputs
  | supplyProductionCalculation
  | deriveProductionResult
  | stateLightQuarkSetup
  | supplyStationaryPhaseCalculation
  | deriveRelativisticHartreeResult
  | stateAnalogyInputs
  | supplyAnalogyCalculation
  | deriveAnalogyResult
deriving DecidableEq, Repr

inductive RouteId where
  | reviewedPlanarCounting
  | reviewedMesonPicture
  | phenomenologicalAssessment
  | baryonRankCounting
  | heavyQuarkHartree
  | baryonScattering
  | excitedBaryons
  | exponentiallySuppressedProduction
  | lightQuarkStationaryPhase
  | monopoleAnalogy
deriving DecidableEq, Repr

inductive RouteKind where
  | reviewedDiagramSelection
  | confinementAndPlanarity
  | diagnosticEvidence
  | baryonCombinatorics
  | controlledMeanFieldLimit
  | relativeEnergyScaling
  | conditionalCollectiveQuantization
  | nonperturbativeSuppression
  | relativisticSaddlePoint
  | structuralInterpretation
deriving DecidableEq, Repr

def originalPaper
    (locator : String) (relation : SourceRelation) : SourceRef :=
  {
    work :=
      "E. Witten, Baryons in the 1/N Expansion, HUTP-79-A007 (1979), Nucl. Phys. B160, 57-115"
    locator := locator
    relation := relation
  }

def page
    (number : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper
    ("original preprint p. " ++ toString number ++ ": " ++ description)
    relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .planarSetup .planarSetup .setupPremise
      [page 7 "take SU(N) QCD with each vertex coupling scaled as g/sqrt(N)",
       page 8 "represent gluons by double color lines"],
    paperClaim .planarSelectionInputs .planarSelectionInputs .setupPremise
      [page 11
        "select a planar minimum-quark-loop candidate and a nonplanar test diagram",
       page 13
        "select the internal-quark-loop correction shown in figures 16-17"],
    paperClaim .planarCalculation .planarCalculation .intermediate
      [page 10 "closed color loops compensate vertex powers",
       page 11 "derive nonplanar and internal-quark-loop suppression" .reconstructedStep,
       page 13
        "figures 16-17 exhibit the suppressed internal-quark-loop correction"
        .reconstructedStep],
    paperClaim .planarResult .planarResult .mainConclusion
      [page 11 "leading diagrams are planar with the minimum number of quark loops"],
    paperClaim .confinementInput .confinementInput .setupPremise
      [page 15 "assume confinement persists at large N"],
    paperClaim .mesonCalculation .mesonCalculation .intermediate
      [page 16 "cut leading current diagrams and analyze color-singlet intermediate states",
       page 24 "use crossing and unitarity to organize pole terms as hadron tree diagrams" .reconstructedStep],
    paperClaim .mesonResult .mesonResult .mainConclusion
      [page 15 "mesons are free, stable, and noninteracting at N equals infinity",
       page 27 "state meson, glue-state, and mixed-vertex rank scalings"],
    paperClaim .phenomenologyInputs .phenomenologyInputs .evidence
      [page 29 "compare quark-sea suppression, Zweig's rule, resonant decays, and Regge phenomenology",
       page 39 "retain the unknown coefficients and inability to sum planar diagrams"],
    paperClaim .phenomenologyCalculation .phenomenologyCalculation .intermediate
      [page 33 "use qualitative hadron features as diagnostic tests of the approximation" .reconstructedStep],
    paperClaim .phenomenologyResult .phenomenologyResult .mainConclusion
      [page 41 "qualitative success makes the expansion plausible without quantitative control"],
    paperClaim .baryonSetup .baryonSetup .setupPremise
      [page 42 "an SU(N) baryon is a completely antisymmetric color state of N quarks",
       page 45 "one pair force is order 1/N while there are order N squared pairs"],
    paperClaim .baryonCalculation .baryonCalculation .intermediate
      [page 45 "sum one-body and pair contributions and reinterpret perturbative growth" .reconstructedStep],
    paperClaim .baryonMassFormula .printedLeadingBaryonMassBalance .intermediate
      [page 45
        "retain equation (11): N one-body terms plus N squared over two pair terms times V over N"],
    paperClaim .baryonResult .baryonResult .mainConclusion
      [page 45 "baryon mass is order N",
       page 51 "baryon size and shape have smooth order-one limits"],
    paperClaim .hartreeLocalSetup .hartreeLocalSetup .setupPremise
      [page 46 "select the very-heavy-quark nonrelativistic Hamiltonian",
       page 48 "use color antisymmetry to make the remaining wave function symmetric"],
    paperClaim .hartreeCalculation .hartreeCalculation .intermediate
      [page 49 "insert the product ansatz in the variational principle",
       page 55 "treat the difference from the mean Hamiltonian in a systematic 1/N expansion" .reconstructedStep],
    paperClaim .staticHartreeFormula .printedStaticHartreeFormula .intermediate
      [page 49 "retain the N-fold product ansatz in equation (14)",
       page 50 "retain the normalized static Hartree equation (17)"],
    paperClaim .hartreeResult .hartreeResult .mainConclusion
      [page 50 "derive the static Hartree equation",
       page 53 "derive the time-dependent Hartree equation",
       page 55 "Hartree is exact at leading large N"],
    paperClaim .scatteringCalculation .scatteringCalculation .intermediate
      [page 57 "compare order-N interactions with order-N baryon kinetic energy",
       page 64 "derive a linear meson equation in the background baryon field" .reconstructedStep],
    paperClaim .scatteringResult .scatteringResult .mainConclusion
      [page 59 "baryon scattering has a smooth nontrivial large-N limit",
       page 65 "the baryon is unchanged at leading order while the meson scatters"],
    paperClaim .excitationCalculation .excitationCalculation .intermediate
      [page 67 "separate one-body promotions from finite-fraction collective excitations",
       page 70 "quantize periodic Hartree motion by the DHN condition" .reconstructedStep],
    paperClaim .excitationResult .excitationResult .mainConclusion
      [page 73 "collective baryon motions are semiclassical",
       page 75 "nuclear and baryonium levels require bound periodic solutions"],
    paperClaim .productionInputs .productionInputs .setupPremise
      [page 77 "pair production requires creating N quark-antiquark pairs",
       page 79 "distinguish fixed momentum transfer from fixed velocity transfer"],
    paperClaim .productionCalculation .productionCalculation .intermediate
      [page 78 "multiply subunit pair-creation or spectator-overlap factors N times" .reconstructedStep],
    paperClaim .productionResult .productionResult .mainConclusion
      [page 79 "fixed-velocity production and crossed form factors are exponentially suppressed",
       page 81 "annihilation near rest is not forbidden"],
    paperClaim .lightQuarkSetup .lightQuarkSetup .setupPremise
      [page 83 "generalize pair counting to many-body forces",
       page 88 "in two dimensions eliminate the gauge field and introduce a bilocal auxiliary field"],
    paperClaim .stationaryPhaseCalculation .stationaryPhaseCalculation .intermediate
      [page 92 "integrate out N quark fields",
       page 94 "rescale the auxiliary field so N multiplies the full effective action" .reconstructedStep],
    paperClaim .relativisticHartreeResult .relativisticHartreeResult .mainConclusion
      [page 95 "stationary phase is exact at N equals infinity with a systematic inverse-square-root-N expansion",
       page 96 "recover nonrelativistic Hartree and the meson equation around the baryon saddle"],
    paperClaim .analogyInputs .analogyInputs .setupPremise
      [page 99 "compare inverse meson coupling, order-N baryon mass, and coupling-independent saddle equations"],
    paperClaim .analogyCalculation .analogyCalculation .intermediate
      [page 100 "match these scaling roles with weak-coupling solitons and magnetic monopoles" .reconstructedStep],
    paperClaim .analogyResult .analogyResult .interpretation
      [page 101 "baryons are the QCD analogues of solitons or monopoles, not literal monopoles"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .statePlanarSetup, premises := [], conclusion := .planarSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .statePlanarSelectionInputs, premises := [],
      conclusion := .planarSelectionInputs, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyPlanarCalculation, premises := [],
      conclusion := .planarCalculation, inference := .computation,
      justification := .importedResult },
    { id := .derivePlanarResult,
      premises := [.planarSetup, .planarSelectionInputs,
        .planarCalculation],
      conclusion := .planarResult, inference := .logicalComposition,
      justification := .importedResult },
    { id := .stateConfinement, premises := [],
      conclusion := .confinementInput, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyMesonCalculation,
      premises := [],
      conclusion := .mesonCalculation, inference := .computation,
      justification := .importedResult },
    { id := .deriveMesonResult,
      premises := [.planarResult, .confinementInput, .mesonCalculation],
      conclusion := .mesonResult, inference := .logicalComposition,
      justification := .importedResult },
    { id := .statePhenomenologyInputs, premises := [],
      conclusion := .phenomenologyInputs, inference := .evidentialSupport,
      justification := .interpretiveInference },
    { id := .supplyPhenomenologyCalculation,
      premises := [],
      conclusion := .phenomenologyCalculation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .derivePhenomenologyResult,
      premises := [.mesonResult, .phenomenologyInputs,
        .phenomenologyCalculation],
      conclusion := .phenomenologyResult,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .stateBaryonSetup, premises := [], conclusion := .baryonSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyBaryonCalculation, premises := [],
      conclusion := .baryonCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveBaryonResult,
      premises := [.baryonSetup, .baryonCalculation],
      conclusion := .baryonResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainPrintedLeadingBaryonMassBalance,
      premises := [.baryonSetup, .baryonCalculation],
      conclusion := .baryonMassFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateHartreeSetup, premises := [],
      conclusion := .hartreeLocalSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .supplyHartreeCalculation,
      premises := [],
      conclusion := .hartreeCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveHartreeResult,
      premises := [.baryonResult, .hartreeLocalSetup, .hartreeCalculation],
      conclusion := .hartreeResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainPrintedStaticHartreeFormula,
      premises := [.baryonResult, .hartreeLocalSetup, .hartreeCalculation],
      conclusion := .staticHartreeFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyScatteringCalculation, premises := [],
      conclusion := .scatteringCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveScatteringResult,
      premises := [.hartreeResult, .scatteringCalculation],
      conclusion := .scatteringResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyExcitationCalculation, premises := [],
      conclusion := .excitationCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveExcitationResult,
      premises := [.hartreeResult, .excitationCalculation],
      conclusion := .excitationResult, inference := .logicalComposition,
      justification := .controlledApproximation },
    { id := .stateProductionInputs, premises := [],
      conclusion := .productionInputs, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyProductionCalculation,
      premises := [],
      conclusion := .productionCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveProductionResult,
      premises := [.productionInputs, .productionCalculation],
      conclusion := .productionResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateLightQuarkSetup, premises := [],
      conclusion := .lightQuarkSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .supplyStationaryPhaseCalculation,
      premises := [],
      conclusion := .stationaryPhaseCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveRelativisticHartreeResult,
      premises := [.lightQuarkSetup, .stationaryPhaseCalculation],
      conclusion := .relativisticHartreeResult,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .stateAnalogyInputs,
      premises := [],
      conclusion := .analogyInputs, inference := .introduce,
      justification := .interpretiveInference },
    { id := .supplyAnalogyCalculation,
      premises := [],
      conclusion := .analogyCalculation, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveAnalogyResult,
      premises := [.mesonResult, .baryonResult,
        .relativisticHartreeResult, .analogyInputs, .analogyCalculation],
      conclusion := .analogyResult, inference := .interpretation,
      justification := .interpretiveInference }
  ]

def stepSources : StepId → List SourceRef
  | .statePlanarSetup => [page 7 "set the large-N normalization"]
  | .statePlanarSelectionInputs =>
      [page 11 "select the planar and nonplanar diagram premises",
       page 13 "select the internal-quark-loop premise"]
  | .supplyPlanarCalculation =>
      [page 10 "perform color-loop counting" .reconstructedStep,
       page 13
        "compare the explicit internal-quark-loop correction"
        .reconstructedStep]
  | .derivePlanarResult =>
      [page 11 "state the two selection rules",
       page 13 "state the minimum-quark-loop leading sector"]
  | .stateConfinement => [page 15 "assume large-N confinement"]
  | .supplyMesonCalculation => [page 16 "cut planar current diagrams" .reconstructedStep]
  | .deriveMesonResult => [page 27 "collect meson and glue-state consequences"]
  | .statePhenomenologyInputs => [page 29 "list diagnostic hadron features"]
  | .supplyPhenomenologyCalculation => [page 33 "compare the features with large-N predictions" .reconstructedStep]
  | .derivePhenomenologyResult => [page 41 "retain qualitative plausibility only"]
  | .stateBaryonSetup => [page 42 "define the N-quark color-singlet baryon"]
  | .supplyBaryonCalculation => [page 45 "combine pair strength and pair multiplicity" .reconstructedStep]
  | .deriveBaryonResult => [page 51 "obtain mass, size, and shape scaling"]
  | .retainPrintedLeadingBaryonMassBalance =>
      [page 45 "retain the printed leading mass balance in equation (11)"]
  | .stateHartreeSetup => [page 46 "select heavy quarks and the symmetric product sector"]
  | .supplyHartreeCalculation => [page 49 "vary the product ansatz" .reconstructedStep]
  | .deriveHartreeResult => [page 55 "identify Hartree as the leading 1/N term"]
  | .retainPrintedStaticHartreeFormula =>
      [page 49 "retain the product ansatz and static Hartree equation"]
  | .supplyScatteringCalculation => [page 57 "derive coupled and background-field equations" .reconstructedStep]
  | .deriveScatteringResult => [page 65 "state the smooth scattering limits"]
  | .supplyExcitationCalculation => [page 70 "apply periodic-orbit quantization" .reconstructedStep]
  | .deriveExcitationResult => [page 75 "state conditional collective and bound-state conclusions"]
  | .stateProductionInputs => [page 77 "select pair-production and form-factor regimes"]
  | .supplyProductionCalculation => [page 78 "multiply pair and overlap factors" .reconstructedStep]
  | .deriveProductionResult => [page 81 "separate exponential suppression from threshold annihilation"]
  | .stateLightQuarkSetup => [page 83 "include many-body forces and the bilocal field"]
  | .supplyStationaryPhaseCalculation => [page 94 "factor N from the effective action" .reconstructedStep]
  | .deriveRelativisticHartreeResult => [page 96 "recover the relativistic saddle and fluctuations"]
  | .stateAnalogyInputs => [page 99 "collect inverse-coupling scaling data"]
  | .supplyAnalogyCalculation => [page 100 "compare baryons with weak-coupling solitons" .reconstructedStep]
  | .deriveAnalogyResult => [page 101 "state the monopole analogy"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def planarRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .reviewedPlanarCounting, kind := .reviewedDiagramSelection,
    dependsOn := [],
    steps := [.statePlanarSetup, .statePlanarSelectionInputs,
      .supplyPlanarCalculation, .derivePlanarResult],
    outputs := [.planarResult] }

def mesonRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .reviewedMesonPicture, kind := .confinementAndPlanarity,
    dependsOn := [.reviewedPlanarCounting],
    steps := [.stateConfinement, .supplyMesonCalculation,
      .deriveMesonResult],
    outputs := [.mesonResult] }

def phenomenologyRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .phenomenologicalAssessment, kind := .diagnosticEvidence,
    dependsOn := [.reviewedMesonPicture],
    steps := [.statePhenomenologyInputs,
      .supplyPhenomenologyCalculation, .derivePhenomenologyResult],
    outputs := [.phenomenologyResult] }

def baryonRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .baryonRankCounting, kind := .baryonCombinatorics,
    dependsOn := [],
    steps := [.stateBaryonSetup, .supplyBaryonCalculation,
      .deriveBaryonResult, .retainPrintedLeadingBaryonMassBalance],
    outputs := [.baryonResult, .baryonMassFormula] }

def hartreeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .heavyQuarkHartree, kind := .controlledMeanFieldLimit,
    dependsOn := [.baryonRankCounting],
    steps := [.stateHartreeSetup, .supplyHartreeCalculation,
      .deriveHartreeResult, .retainPrintedStaticHartreeFormula],
    outputs := [.hartreeResult, .staticHartreeFormula] }

def scatteringRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .baryonScattering, kind := .relativeEnergyScaling,
    dependsOn := [.heavyQuarkHartree],
    steps := [.supplyScatteringCalculation, .deriveScatteringResult],
    outputs := [.scatteringResult] }

def excitationRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .excitedBaryons, kind := .conditionalCollectiveQuantization,
    dependsOn := [.heavyQuarkHartree],
    steps := [.supplyExcitationCalculation, .deriveExcitationResult],
    outputs := [.excitationResult] }

def productionRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .exponentiallySuppressedProduction,
    kind := .nonperturbativeSuppression,
    dependsOn := [],
    steps := [.stateProductionInputs, .supplyProductionCalculation,
      .deriveProductionResult],
    outputs := [.productionResult] }

def lightQuarkRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .lightQuarkStationaryPhase, kind := .relativisticSaddlePoint,
    dependsOn := [],
    steps := [.stateLightQuarkSetup, .supplyStationaryPhaseCalculation,
      .deriveRelativisticHartreeResult],
    outputs := [.relativisticHartreeResult] }

def analogyRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .monopoleAnalogy, kind := .structuralInterpretation,
    dependsOn := [.reviewedMesonPicture, .baryonRankCounting,
      .lightQuarkStationaryPhase],
    steps := [.stateAnalogyInputs, .supplyAnalogyCalculation,
      .deriveAnalogyResult],
    outputs := [.analogyResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [planarRoute, mesonRoute, phenomenologyRoute, baryonRoute,
    hartreeRoute, scatteringRoute, excitationRoute, productionRoute,
    lightQuarkRoute, analogyRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  {
    title := "Witten 1979 large-N baryon argument"
    sources :=
      [originalPaper "complete original preprint, pp. 1-103" .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .relativisticHartreeResult
  }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by rfl
theorem argument_auditable : argument.auditable = true := by rfl
theorem routes_wellFormed : routedArgument.wellFormed = true := by rfl

theorem routes_have_exact_predecessor_graph :
    planarRoute.dependsOn = [] ∧
      mesonRoute.dependsOn = [.reviewedPlanarCounting] ∧
      phenomenologyRoute.dependsOn = [.reviewedMesonPicture] ∧
      baryonRoute.dependsOn = [] ∧
      hartreeRoute.dependsOn = [.baryonRankCounting] ∧
      scatteringRoute.dependsOn = [.heavyQuarkHartree] ∧
      excitationRoute.dependsOn = [.heavyQuarkHartree] ∧
      productionRoute.dependsOn = [] ∧
      lightQuarkRoute.dependsOn = [] ∧
      analogyRoute.dependsOn =
        [.reviewedMesonPicture, .baryonRankCounting,
          .lightQuarkStationaryPhase] := by
  native_decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds planarRoute = [] ∧
      routedArgument.routeDependencyIds mesonRoute =
        [.reviewedPlanarCounting] ∧
      routedArgument.routeDependencyIds phenomenologyRoute =
        [.reviewedMesonPicture, .reviewedPlanarCounting] ∧
      routedArgument.routeDependencyIds baryonRoute = [] ∧
      routedArgument.routeDependencyIds hartreeRoute =
        [.baryonRankCounting] ∧
      routedArgument.routeDependencyIds scatteringRoute =
        [.heavyQuarkHartree, .baryonRankCounting] ∧
      routedArgument.routeDependencyIds excitationRoute =
        [.heavyQuarkHartree, .baryonRankCounting] ∧
      routedArgument.routeDependencyIds productionRoute = [] ∧
      routedArgument.routeDependencyIds lightQuarkRoute = [] ∧
      routedArgument.routeDependencyIds analogyRoute =
        [.reviewedMesonPicture, .baryonRankCounting,
          .lightQuarkStationaryPhase, .reviewedPlanarCounting] := by
  repeat' constructor

theorem routes_expose_only_terminal_outputs :
    planarRoute.outputs = [.planarResult] ∧
      mesonRoute.outputs = [.mesonResult] ∧
      phenomenologyRoute.outputs = [.phenomenologyResult] ∧
      baryonRoute.outputs = [.baryonResult, .baryonMassFormula] ∧
      hartreeRoute.outputs = [.hartreeResult, .staticHartreeFormula] ∧
      scatteringRoute.outputs = [.scatteringResult] ∧
      excitationRoute.outputs = [.excitationResult] ∧
      productionRoute.outputs = [.productionResult] ∧
      lightQuarkRoute.outputs = [.relativisticHartreeResult] ∧
      analogyRoute.outputs = [.analogyResult] := by
  repeat' constructor

theorem local_inputs_are_independent_hypotheses :
    argument.stepRule? .statePlanarSetup =
        some ([], .planarSetup) ∧
      argument.stepRule? .statePlanarSelectionInputs =
        some ([], .planarSelectionInputs) ∧
      argument.stepRule? .stateConfinement =
        some ([], .confinementInput) ∧
      argument.stepRule? .statePhenomenologyInputs =
        some ([], .phenomenologyInputs) ∧
      argument.stepRule? .stateBaryonSetup =
        some ([], .baryonSetup) ∧
      argument.stepRule? .stateHartreeSetup =
        some ([], .hartreeLocalSetup) ∧
      argument.stepRule? .stateProductionInputs =
        some ([], .productionInputs) ∧
      argument.stepRule? .stateLightQuarkSetup =
        some ([], .lightQuarkSetup) ∧
      argument.stepRule? .stateAnalogyInputs =
        some ([], .analogyInputs) := by
  native_decide

-- The implication-shaped calculations are source-supplied contracts. Result
-- steps, rather than supply steps, apply them to selected inputs.
theorem calculation_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyPlanarCalculation =
        some ([], .planarCalculation) ∧
      argument.stepRule? .supplyMesonCalculation =
        some ([], .mesonCalculation) ∧
      argument.stepRule? .supplyPhenomenologyCalculation =
        some ([], .phenomenologyCalculation) ∧
      argument.stepRule? .supplyBaryonCalculation =
        some ([], .baryonCalculation) ∧
      argument.stepRule? .supplyHartreeCalculation =
        some ([], .hartreeCalculation) ∧
      argument.stepRule? .supplyScatteringCalculation =
        some ([], .scatteringCalculation) ∧
      argument.stepRule? .supplyExcitationCalculation =
        some ([], .excitationCalculation) ∧
      argument.stepRule? .supplyProductionCalculation =
        some ([], .productionCalculation) ∧
      argument.stepRule? .supplyStationaryPhaseCalculation =
        some ([], .stationaryPhaseCalculation) ∧
      argument.stepRule? .supplyAnalogyCalculation =
        some ([], .analogyCalculation) := by
  native_decide

theorem early_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .derivePlanarResult =
        some ([.planarSetup, .planarSelectionInputs,
          .planarCalculation], .planarResult) ∧
      argument.stepRule? .deriveMesonResult =
        some ([.planarResult, .confinementInput,
          .mesonCalculation], .mesonResult) ∧
      argument.stepRule? .derivePhenomenologyResult =
        some ([.mesonResult, .phenomenologyInputs,
          .phenomenologyCalculation], .phenomenologyResult) ∧
      argument.stepRule? .deriveBaryonResult =
        some ([.baryonSetup, .baryonCalculation],
          .baryonResult) ∧
      argument.stepRule? .retainPrintedLeadingBaryonMassBalance =
        some ([.baryonSetup, .baryonCalculation],
          .baryonMassFormula) ∧
      argument.stepRule? .deriveHartreeResult =
        some ([.baryonResult, .hartreeLocalSetup,
          .hartreeCalculation], .hartreeResult) ∧
      argument.stepRule? .retainPrintedStaticHartreeFormula =
        some ([.baryonResult, .hartreeLocalSetup,
          .hartreeCalculation], .staticHartreeFormula) := by
  native_decide

theorem late_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveScatteringResult =
        some ([.hartreeResult, .scatteringCalculation],
          .scatteringResult) ∧
      argument.stepRule? .deriveExcitationResult =
        some ([.hartreeResult, .excitationCalculation],
          .excitationResult) ∧
      argument.stepRule? .deriveProductionResult =
        some ([.productionInputs, .productionCalculation],
          .productionResult) ∧
      argument.stepRule? .deriveRelativisticHartreeResult =
        some ([.lightQuarkSetup, .stationaryPhaseCalculation],
          .relativisticHartreeResult) ∧
      argument.stepRule? .deriveAnalogyResult =
        some ([.mesonResult, .baryonResult,
          .relativisticHartreeResult, .analogyInputs,
          .analogyCalculation], .analogyResult) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .mesonResult .derivePlanarResult ∧
      argument.ClaimReliesOnStep
        .phenomenologyResult .deriveMesonResult ∧
      argument.ClaimReliesOnStep
        .hartreeResult .deriveBaryonResult ∧
      argument.ClaimReliesOnStep
        .scatteringResult .deriveHartreeResult ∧
      argument.ClaimReliesOnStep
        .excitationResult .deriveHartreeResult ∧
      argument.ClaimReliesOnStep
        .analogyResult .deriveMesonResult ∧
      argument.ClaimReliesOnStep
        .analogyResult .deriveBaryonResult ∧
      argument.ClaimReliesOnStep
        .analogyResult .deriveRelativisticHartreeResult := by
  native_decide

theorem formula_claims_are_retained_from_exact_route_inputs :
    argument.stepRule? .retainPrintedLeadingBaryonMassBalance =
        some ([.baryonSetup, .baryonCalculation],
          .baryonMassFormula) ∧
      argument.stepRule? .retainPrintedStaticHartreeFormula =
        some ([.baryonResult, .hartreeLocalSetup,
          .hartreeCalculation], .staticHartreeFormula) ∧
        argument.ClaimReliesOnStep
          .baryonMassFormula
            .retainPrintedLeadingBaryonMassBalance ∧
          argument.ClaimReliesOnStep
            .staticHartreeFormula
              .retainPrintedStaticHartreeFormula := by
  native_decide

theorem reviewed_material_retains_imported_status :
    argument.ClaimReliesOnJustification
      .mesonResult .importedResult := by decide

theorem hartree_limit_retains_controlled_approximation :
    argument.ClaimReliesOnJustification
      .hartreeResult .controlledApproximation := by decide

theorem monopole_conclusion_retains_interpretive_status :
    argument.ClaimReliesOnJustification
      .analogyResult .interpretiveInference := by decide

end PhysicsLogic.Papers.WittenBaryons1979
