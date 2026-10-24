import PhysicsLogic.Logic.Route

/-!
# Albrecht-Steinhardt 1982 Source Map

This auxiliary module records primary-source provenance and paper order. The
physical semantics remain in `PhysicsLogic.Papers.AlbrechtSteinhardt1982`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.AlbrechtSteinhardt1982

open PhysicsLogic.Logic

inductive Atom where
  | hotBigBangPuzzleSetup
  | hotBigBangPuzzleCalculation
  | threeCosmologicalPuzzles
  | thermalPotentialSetup
  | thermalPhaseCalculation
  | firstOrderPhaseStructure
  | standardNucleationSetup
  | standardNucleationCalculation
  | standardNucleationResult
  | oldInflationExpansionSetup
  | oldInflationFailureCalculation
  | oldInflationFailure
  | fluctuationBreakdownSetup
  | fluctuationRegimeCalculation
  | generalFluctuationRegion
  | slowFieldSetup
  | slowFieldExpansionCalculation
  | prolongedFluctuationExpansion
  | regionSizeCalculation
  | observedRegionContainment
  | tuningAndApproximation
  | cosmologicalConsequenceSetup
  | distinctCosmologicalTargets
  | cosmologicalConsequenceCalculation
  | homogeneityAndFlatnessResolution
  | defectAndEntropyConsequences
  | deferredPhysicsAssessment
  | curvatureThermalizationBaryogenesisOpen
deriving DecidableEq, Repr

inductive ClaimId where
  | puzzleSetup
  | puzzleCalculation
  | puzzleResult
  | potentialSetup
  | phaseCalculation
  | phaseStructure
  | nucleationSetup
  | nucleationCalculation
  | nucleationResult
  | oldExpansionSetup
  | oldFailureCalculation
  | oldFailure
  | fluctuationSetup
  | fluctuationCalculation
  | fluctuationRegion
  | slowSetup
  | slowCalculation
  | prolongedExpansion
  | radiusCalculation
  | regionContainment
  | tuningApproximation
  | consequenceSetup
  | distinctTargets
  | consequenceCalculation
  | cosmologicalResolution
  | defectEntropy
  | scopeAssessment
  | deferredPhysics
deriving DecidableEq, Repr

inductive StepId where
  | statePuzzleSetup
  | supplyPuzzleCalculation
  | derivePuzzleResult
  | statePotentialSetup
  | supplyPhaseCalculation
  | derivePhaseStructure
  | stateNucleationSetup
  | supplyNucleationCalculation
  | deriveNucleationResult
  | stateOldExpansionSetup
  | supplyOldFailureCalculation
  | deriveOldFailure
  | stateFluctuationSetup
  | supplyFluctuationCalculation
  | deriveFluctuationRegion
  | stateSlowSetup
  | supplySlowCalculation
  | deriveProlongedExpansion
  | supplyRadiusCalculation
  | deriveRegionContainment
  | retainTuningApproximation
  | stateConsequenceSetup
  | stateDistinctTargets
  | supplyConsequenceCalculation
  | deriveCosmologicalResolution
  | deriveDefectEntropy
  | stateScopeAssessment
  | retainDeferredPhysics
deriving DecidableEq, Repr

inductive RouteId where
  | cosmologicalPuzzles
  | thermalPhaseStructure
  | oldInflationFailure
  | fluctuationSlowExpansion
  | expandedRegion
  | cosmologicalResolution
  | scope
deriving DecidableEq, Repr

inductive RouteKind where
  | initialConditionDiagnosis
  | finiteTemperaturePhaseAnalysis
  | failedBubbleCompletion
  | postSteepestDescentDynamics
  | approximateRegionGrowth
  | scopedCosmologicalInterpretation
  | deferredCalculations
deriving DecidableEq, Repr

def originalPaper
    (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "A. Albrecht and P. J. Steinhardt, Cosmology for Grand Unified Theories with Radiatively Induced Symmetry Breaking, Physical Review Letters 48, 1220-1223 (1982)"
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
    paperClaim .puzzleSetup .hotBigBangPuzzleSetup .setupPremise
      [journalPage 1220
        "hot big-bang cosmology confronts observed homogeneity and nearly critical density"],
    paperClaim .puzzleCalculation .hotBigBangPuzzleCalculation .intermediate
      [journalPage 1220
        "diagnose special initial homogeneity, flatness, and excess monopole production"
        .reconstructedStep],
    paperClaim .puzzleResult .threeCosmologicalPuzzles .mainConclusion
      [journalPage 1220
        "state the homogeneity, flatness, and monopole puzzles"],
    paperClaim .potentialSetup .thermalPotentialSetup .setupPremise
      [journalPage 1220
        "select radiatively induced CW and near-CW SU(5) models and retain the one-loop finite-temperature potential equation (1)"],
    paperClaim .phaseCalculation .thermalPhaseCalculation .intermediate
      [pageRange "pp. 1220-1221, eq. (1) and Fig. 1"
        "analyze the temperature-dependent extrema and barrier"
        .reconstructedStep],
    paperClaim .phaseStructure .firstOrderPhaseStructure .mainConclusion
      [pageRange "pp. 1220-1221"
        "symmetric phase is stable above the critical temperature, degenerate at it, and metastable below it"],
    paperClaim .nucleationSetup .standardNucleationSetup .setupPremise
      [journalPage 1221
        "use steepest descent only when the bubble free-energy ratio exceeds its independently retained validity threshold"],
    paperClaim .nucleationCalculation .standardNucleationCalculation
      .intermediate
      [journalPage 1221
        "retain the Coleman-Linde T^4 exp(-F_bubble/(kT)) steepest-descent bubble rate"
        .reconstructedStep],
    paperClaim .nucleationResult .standardNucleationResult .intermediate
      [journalPage 1221
        "select the dominant bubble path and its computed nucleation rate"
        .reconstructedStep],
    paperClaim .oldExpansionSetup .oldInflationExpansionSetup .setupPremise
      [journalPage 1221
        "retain vacuum-dominated Friedmann equation (2) and its exponential scale-factor consequence while requiring enough false-vacuum expansion and bubble-growth dominance"],
    paperClaim .oldFailureCalculation .oldInflationFailureCalculation
      .intermediate
      [journalPage 1221
        "apply the bubble-coalescence and entropy assessment"
        .reconstructedStep],
    paperClaim .oldFailure .oldInflationFailure .mainConclusion
      [journalPage 1221
        "positive nucleation and an order-one converted fraction need not connect bubbles; the transition fails and a rare-bubble universe has an entropy problem"],
    paperClaim .fluctuationSetup .fluctuationBreakdownSetup .setupPremise
      [journalPage 1222
        "for CW and sufficiently near-CW models steepest descent fails before transition completion while its breakdown temperature remains above strong coupling"],
    paperClaim .fluctuationCalculation .fluctuationRegimeCalculation
      .intermediate
      [journalPage 1222
        "replace one dominant bubble by many thermal fluctuation paths"
        .reconstructedStep],
    paperClaim .fluctuationRegion .generalFluctuationRegion .mainConclusion
      [journalPage 1222
        "multiple fluctuation paths replace a dominant bubble and approximately constant-field regions satisfy phi of order T and initial radius of order 1/T"],
    paperClaim .slowSetup .slowFieldSetup .setupPremise
      [journalPage 1222
        "field lies on the stable side but moves through an extremely flat effective potential"],
    paperClaim .slowCalculation .slowFieldExpansionCalculation .intermediate
      [journalPage 1222
        "retain the full phi-double-dot + 3H phi-dot + V-prime Klein-Gordon drag relation and N = H tau while estimating the classical-field evolution time"
        .reconstructedStep],
    paperClaim .prolongedExpansion .prolongedFluctuationExpansion
      .mainConclusion
      [journalPage 1222
        "approximately constant vacuum energy drives many e-foldings before the field changes appreciably"],
    paperClaim .radiusCalculation .regionSizeCalculation .intermediate
      [journalPage 1222
        "combine the initial fluctuation size with N = H tau and R_final = R_initial exp(N), retaining scale-factor drag and source parameter tuning"
        .reconstructedStep],
    paperClaim .regionContainment .observedRegionContainment .mainConclusion
      [pageRange "pp. 1222-1223 and Table I"
        "with the stated tuning one fluctuation region exceeds the observed universe"],
    paperClaim .tuningApproximation .tuningAndApproximation .intermediate
      [journalPage 1222
        "retain the delta_H < 3.6e-11 parameter tuning, curvature-coupling bound, and flat-space approximation"],
    paperClaim .consequenceSetup .cosmologicalConsequenceSetup .setupPremise
      [journalPage 1223
        "place the observed universe inside one expanded, approximately constant-field region"],
    paperClaim .distinctTargets .distinctCosmologicalTargets .setupPremise
      [journalPage 1223
        "retain homogeneity and flatness as distinct cosmological targets"
        .reconstructedStep],
    paperClaim .consequenceCalculation
      .cosmologicalConsequenceCalculation .intermediate
      [journalPage 1223
        "apply the paper's homogeneity, flatness, defect, and reheating interpretations"
        .reconstructedStep],
    paperClaim .cosmologicalResolution
      .homogeneityAndFlatnessResolution .mainConclusion
      [journalPage 1223
        "small homogeneous-region expansion resolves homogeneity and the large scale factor resolves flatness"],
    paperClaim .defectEntropy .defectAndEntropyConsequences
      .mainConclusion
      [journalPage 1223
        "nonthermal monopoles are absent while a small thermal population remains allowed; domain walls can exist beyond observation and scalar energy is expected to yield sizable entropy"],
    paperClaim .scopeAssessment .deferredPhysicsAssessment .setupPremise
      [pageRange "pp. 1222-1223"
        "identify the flat-space calculation and promised fuller treatment"],
    paperClaim .deferredPhysics
      .curvatureThermalizationBaryogenesisOpen .mainConclusion
      [pageRange "pp. 1222-1223"
        "curvature effects, thermal-equilibrium evolution, and baryon asymmetry remain for future publications"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .statePuzzleSetup, premises := [],
      conclusion := .puzzleSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyPuzzleCalculation, premises := [],
      conclusion := .puzzleCalculation, inference := .reduction,
      justification := .paperDerivation },
    { id := .derivePuzzleResult,
      premises := [.puzzleSetup, .puzzleCalculation],
      conclusion := .puzzleResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .statePotentialSetup, premises := [],
      conclusion := .potentialSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyPhaseCalculation, premises := [],
      conclusion := .phaseCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .derivePhaseStructure,
      premises := [.potentialSetup, .phaseCalculation],
      conclusion := .phaseStructure, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateNucleationSetup, premises := [],
      conclusion := .nucleationSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .supplyNucleationCalculation, premises := [],
      conclusion := .nucleationCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveNucleationResult,
      premises := [.nucleationSetup, .nucleationCalculation],
      conclusion := .nucleationResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateOldExpansionSetup,
      premises := [.phaseStructure],
      conclusion := .oldExpansionSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyOldFailureCalculation,
      premises := [],
      conclusion := .oldFailureCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveOldFailure,
      premises := [.oldExpansionSetup, .oldFailureCalculation],
      conclusion := .oldFailure, inference := .obstruction,
      justification := .paperDerivation },
    { id := .stateFluctuationSetup,
      premises := [.oldFailure],
      conclusion := .fluctuationSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyFluctuationCalculation,
      premises := [],
      conclusion := .fluctuationCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveFluctuationRegion,
      premises := [.potentialSetup, .fluctuationSetup,
        .fluctuationCalculation],
      conclusion := .fluctuationRegion,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateSlowSetup,
      premises := [.fluctuationRegion],
      conclusion := .slowSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplySlowCalculation,
      premises := [],
      conclusion := .slowCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveProlongedExpansion,
      premises := [.fluctuationRegion, .slowSetup, .slowCalculation],
      conclusion := .prolongedExpansion,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyRadiusCalculation,
      premises := [],
      conclusion := .radiusCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveRegionContainment,
      premises := [.fluctuationRegion, .prolongedExpansion,
        .radiusCalculation],
      conclusion := .regionContainment, inference := .computation,
      justification := .paperDerivation },
    { id := .retainTuningApproximation,
      premises := [.fluctuationRegion, .prolongedExpansion,
        .radiusCalculation],
      conclusion := .tuningApproximation,
      inference := .logicalComposition,
      justification := .controlledApproximation },
    { id := .stateConsequenceSetup,
      premises := [.puzzleResult],
      conclusion := .consequenceSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateDistinctTargets, premises := [],
      conclusion := .distinctTargets, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyConsequenceCalculation, premises := [],
      conclusion := .consequenceCalculation, inference := .reduction,
      justification := .interpretiveInference },
    { id := .deriveCosmologicalResolution,
      premises := [.consequenceSetup, .fluctuationRegion,
        .prolongedExpansion, .regionContainment,
        .consequenceCalculation, .distinctTargets],
      conclusion := .cosmologicalResolution,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveDefectEntropy,
      premises := [.fluctuationRegion, .regionContainment,
        .consequenceCalculation],
      conclusion := .defectEntropy,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .stateScopeAssessment, premises := [],
      conclusion := .scopeAssessment, inference := .introduce,
      justification := .controlledApproximation },
    { id := .retainDeferredPhysics,
      premises := [.scopeAssessment],
      conclusion := .deferredPhysics, inference := .obstruction,
      justification := .openObligation }
  ]

def stepSources : StepId → List SourceRef
  | .statePuzzleSetup =>
      [journalPage 1220 "state the observational puzzles"]
  | .supplyPuzzleCalculation =>
      [journalPage 1220 "diagnose required special initial conditions"
        .reconstructedStep]
  | .derivePuzzleResult =>
      [journalPage 1220 "collect the three named puzzles"
        .reconstructedStep]
  | .statePotentialSetup =>
      [journalPage 1220 "select CW and near-CW models"]
  | .supplyPhaseCalculation =>
      [pageRange "pp. 1220-1221, eq. (1) and Fig. 1"
        "analyze the thermal potential" .reconstructedStep]
  | .derivePhaseStructure =>
      [pageRange "pp. 1220-1221"
        "classify stable and metastable phases"
        .reconstructedStep]
  | .stateNucleationSetup =>
      [journalPage 1221
        "state the steepest-descent validity assumption"]
  | .supplyNucleationCalculation =>
      [journalPage 1221 "import the steepest-descent nucleation rate"]
  | .deriveNucleationResult =>
      [journalPage 1221
        "obtain the dominant bubble path and selected rate"
        .reconstructedStep]
  | .stateOldExpansionSetup =>
      [journalPage 1221 "state the expansion-versus-bubble competition"]
  | .supplyOldFailureCalculation =>
      [journalPage 1221 "assess coalescence and entropy"
        .reconstructedStep]
  | .deriveOldFailure =>
      [journalPage 1221 "conclude noncompletion of the original scenario"]
  | .stateFluctuationSetup =>
      [journalPage 1222 "place steepest-descent breakdown before completion"]
  | .supplyFluctuationCalculation =>
      [journalPage 1222 "analyze general thermal fluctuation paths"
        .reconstructedStep]
  | .deriveFluctuationRegion =>
      [journalPage 1222 "derive the approximately constant-field regions"]
  | .stateSlowSetup =>
      [journalPage 1222 "state extreme flatness along the field motion"]
  | .supplySlowCalculation =>
      [journalPage 1222 "estimate the field-evolution time"
        .reconstructedStep]
  | .deriveProlongedExpansion =>
      [journalPage 1222 "deduce many e-foldings before appreciable motion"]
  | .supplyRadiusCalculation =>
      [journalPage 1222 "calculate Table I region radii"
        .reconstructedStep]
  | .deriveRegionContainment =>
      [pageRange "pp. 1222-1223"
        "compare the final region with the observed universe"]
  | .retainTuningApproximation =>
      [journalPage 1222
        "retain parameter tuning, curvature bound, and flat-space qualification"]
  | .stateConsequenceSetup =>
      [journalPage 1223 "select one expanded region as the observed universe"]
  | .stateDistinctTargets =>
      [journalPage 1223
        "retain homogeneity and flatness as distinct targets"
        .reconstructedStep]
  | .supplyConsequenceCalculation =>
      [journalPage 1223 "apply the cosmological interpretation"
        .reconstructedStep]
  | .deriveCosmologicalResolution =>
      [journalPage 1223 "derive homogeneity and flatness resolution"]
  | .deriveDefectEntropy =>
      [journalPage 1223 "derive monopole, wall, and entropy consequences"]
  | .stateScopeAssessment =>
      [pageRange "pp. 1222-1223" "state the calculation's scope"]
  | .retainDeferredPhysics =>
      [journalPage 1223 "retain the promised future calculations"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def puzzleRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .cosmologicalPuzzles, kind := .initialConditionDiagnosis,
    dependsOn := [],
    steps := [.statePuzzleSetup, .supplyPuzzleCalculation,
      .derivePuzzleResult],
    outputs := [.puzzleResult] }

def thermalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .thermalPhaseStructure,
    kind := .finiteTemperaturePhaseAnalysis,
    dependsOn := [],
    steps := [.statePotentialSetup, .supplyPhaseCalculation,
      .derivePhaseStructure],
    outputs := [.potentialSetup, .phaseStructure] }

def oldFailureRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .oldInflationFailure, kind := .failedBubbleCompletion,
    dependsOn := [.thermalPhaseStructure],
    steps := [.stateNucleationSetup, .supplyNucleationCalculation,
      .deriveNucleationResult, .stateOldExpansionSetup,
      .supplyOldFailureCalculation, .deriveOldFailure],
    outputs := [.nucleationResult, .oldFailure] }

def fluctuationRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .fluctuationSlowExpansion,
    kind := .postSteepestDescentDynamics,
    dependsOn := [.thermalPhaseStructure, .oldInflationFailure],
    steps := [.stateFluctuationSetup, .supplyFluctuationCalculation,
      .deriveFluctuationRegion, .stateSlowSetup, .supplySlowCalculation,
      .deriveProlongedExpansion],
    outputs := [.fluctuationRegion, .prolongedExpansion] }

def regionRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .expandedRegion, kind := .approximateRegionGrowth,
    dependsOn := [.fluctuationSlowExpansion],
    steps := [.supplyRadiusCalculation, .deriveRegionContainment,
      .retainTuningApproximation],
    outputs := [.regionContainment, .tuningApproximation] }

def resolutionRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .cosmologicalResolution,
    kind := .scopedCosmologicalInterpretation,
    dependsOn := [.cosmologicalPuzzles, .fluctuationSlowExpansion,
      .expandedRegion],
    steps := [.stateConsequenceSetup, .stateDistinctTargets,
      .supplyConsequenceCalculation, .deriveCosmologicalResolution,
      .deriveDefectEntropy],
    outputs := [.cosmologicalResolution, .defectEntropy] }

def scopeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scope, kind := .deferredCalculations,
    dependsOn := [],
    steps := [.stateScopeAssessment, .retainDeferredPhysics],
    outputs := [.deferredPhysics] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [puzzleRoute, thermalRoute, oldFailureRoute, fluctuationRoute,
    regionRoute, resolutionRoute, scopeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title :=
      "Albrecht-Steinhardt radiatively induced new inflation (1982)"
    sources :=
      [originalPaper "complete original article, journal pp. 1220-1223"
        .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .cosmologicalResolution }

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
    puzzleRoute.dependsOn = [] ∧
      thermalRoute.dependsOn = [] ∧
      oldFailureRoute.dependsOn = [.thermalPhaseStructure] ∧
      fluctuationRoute.dependsOn =
        [.thermalPhaseStructure, .oldInflationFailure] ∧
      regionRoute.dependsOn = [.fluctuationSlowExpansion] ∧
      resolutionRoute.dependsOn =
        [.cosmologicalPuzzles, .fluctuationSlowExpansion,
          .expandedRegion] ∧
      scopeRoute.dependsOn = [] := by
  native_decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds puzzleRoute = [] ∧
      routedArgument.routeDependencyIds thermalRoute = [] ∧
      routedArgument.routeDependencyIds oldFailureRoute =
        [.thermalPhaseStructure] ∧
      routedArgument.routeDependencyIds fluctuationRoute =
        [.thermalPhaseStructure, .oldInflationFailure] ∧
      routedArgument.routeDependencyIds regionRoute =
        [.fluctuationSlowExpansion, .thermalPhaseStructure,
          .oldInflationFailure] ∧
      routedArgument.routeDependencyIds resolutionRoute =
        [.cosmologicalPuzzles, .fluctuationSlowExpansion,
          .expandedRegion, .thermalPhaseStructure,
          .oldInflationFailure] ∧
      routedArgument.routeDependencyIds scopeRoute = [] := by
  native_decide

theorem routes_expose_exact_selected_outputs :
    puzzleRoute.outputs = [.puzzleResult] ∧
      thermalRoute.outputs = [.potentialSetup, .phaseStructure] ∧
      oldFailureRoute.outputs = [.nucleationResult, .oldFailure] ∧
      fluctuationRoute.outputs =
        [.fluctuationRegion, .prolongedExpansion] ∧
      regionRoute.outputs = [.regionContainment, .tuningApproximation] ∧
      resolutionRoute.outputs =
        [.cosmologicalResolution, .defectEntropy] ∧
      scopeRoute.outputs = [.deferredPhysics] := by
  native_decide

theorem root_and_local_inputs_are_independent_hypotheses :
    argument.stepRule? .statePuzzleSetup =
        some ([], .puzzleSetup) ∧
      argument.stepRule? .statePotentialSetup =
        some ([], .potentialSetup) ∧
      argument.stepRule? .stateNucleationSetup =
        some ([], .nucleationSetup) ∧
      argument.stepRule? .stateDistinctTargets =
        some ([], .distinctTargets) ∧
      argument.stepRule? .stateScopeAssessment =
        some ([], .scopeAssessment) := by
  native_decide

-- The calculation clauses are source-supplied contracts. Result steps apply
-- them to local inputs or certified predecessor outputs.
theorem calculation_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyPuzzleCalculation =
        some ([], .puzzleCalculation) ∧
      argument.stepRule? .supplyPhaseCalculation =
        some ([], .phaseCalculation) ∧
      argument.stepRule? .supplyNucleationCalculation =
        some ([], .nucleationCalculation) ∧
      argument.stepRule? .supplyOldFailureCalculation =
        some ([], .oldFailureCalculation) ∧
      argument.stepRule? .supplyFluctuationCalculation =
        some ([], .fluctuationCalculation) ∧
      argument.stepRule? .supplySlowCalculation =
        some ([], .slowCalculation) ∧
      argument.stepRule? .supplyRadiusCalculation =
        some ([], .radiusCalculation) ∧
      argument.stepRule? .supplyConsequenceCalculation =
        some ([], .consequenceCalculation) := by
  native_decide

theorem early_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .derivePuzzleResult =
        some ([.puzzleSetup, .puzzleCalculation], .puzzleResult) ∧
      argument.stepRule? .derivePhaseStructure =
        some ([.potentialSetup, .phaseCalculation], .phaseStructure) ∧
      argument.stepRule? .deriveNucleationResult =
        some ([.nucleationSetup, .nucleationCalculation],
          .nucleationResult) ∧
      argument.stepRule? .stateOldExpansionSetup =
        some ([.phaseStructure], .oldExpansionSetup) ∧
      argument.stepRule? .deriveOldFailure =
        some ([.oldExpansionSetup, .oldFailureCalculation],
          .oldFailure) ∧
      argument.stepRule? .stateFluctuationSetup =
        some ([.oldFailure], .fluctuationSetup) ∧
      argument.stepRule? .deriveFluctuationRegion =
        some ([.potentialSetup, .fluctuationSetup,
          .fluctuationCalculation], .fluctuationRegion) ∧
      argument.stepRule? .stateSlowSetup =
        some ([.fluctuationRegion], .slowSetup) ∧
      argument.stepRule? .deriveProlongedExpansion =
        some ([.fluctuationRegion, .slowSetup, .slowCalculation],
          .prolongedExpansion) := by
  native_decide

theorem late_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveRegionContainment =
        some ([.fluctuationRegion, .prolongedExpansion,
          .radiusCalculation], .regionContainment) ∧
      argument.stepRule? .retainTuningApproximation =
        some ([.fluctuationRegion, .prolongedExpansion,
          .radiusCalculation], .tuningApproximation) ∧
      argument.stepRule? .stateConsequenceSetup =
        some ([.puzzleResult], .consequenceSetup) ∧
      argument.stepRule? .deriveCosmologicalResolution =
        some ([.consequenceSetup, .fluctuationRegion,
          .prolongedExpansion, .regionContainment,
          .consequenceCalculation, .distinctTargets],
          .cosmologicalResolution) ∧
      argument.stepRule? .deriveDefectEntropy =
        some ([.fluctuationRegion, .regionContainment,
          .consequenceCalculation], .defectEntropy) ∧
      argument.stepRule? .retainDeferredPhysics =
        some ([.scopeAssessment], .deferredPhysics) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.stepRule? .stateOldExpansionSetup =
        some ([.phaseStructure], .oldExpansionSetup) ∧
      argument.stepRule? .stateFluctuationSetup =
        some ([.oldFailure], .fluctuationSetup) ∧
      argument.stepRule? .deriveFluctuationRegion =
        some ([.potentialSetup, .fluctuationSetup,
          .fluctuationCalculation], .fluctuationRegion) ∧
      argument.stepRule? .stateSlowSetup =
        some ([.fluctuationRegion], .slowSetup) ∧
      argument.stepRule? .deriveRegionContainment =
        some ([.fluctuationRegion, .prolongedExpansion,
          .radiusCalculation], .regionContainment) ∧
      argument.stepRule? .stateConsequenceSetup =
        some ([.puzzleResult], .consequenceSetup) ∧
      argument.stepRule? .deriveCosmologicalResolution =
        some ([.consequenceSetup, .fluctuationRegion,
          .prolongedExpansion, .regionContainment,
          .consequenceCalculation, .distinctTargets],
          .cosmologicalResolution) := by
  native_decide

theorem phase_structure_retains_deferred_effective_potential_calculation :
    argument.ClaimReliesOnJustification
      .phaseStructure .deferredCalculation := by
  decide

theorem region_containment_retains_controlled_flat_space_approximation :
    argument.ClaimReliesOnJustification
      .regionContainment .controlledApproximation := by
  decide

theorem final_resolution_retains_interpretive_bridges :
    argument.ClaimReliesOnJustification
      .cosmologicalResolution .interpretiveInference := by
  decide

theorem scope_retains_open_future_calculations :
    argument.ClaimReliesOnJustification
      .deferredPhysics .openObligation := by
  decide

end PhysicsLogic.Papers.AlbrechtSteinhardt1982
