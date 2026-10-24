import PhysicsLogic.Logic.Route

/-!
# Gurney-Condon 1928 Source Map

Auxiliary provenance and route order for the primary semantic formalization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.GurneyCondon1928

open PhysicsLogic.Logic

inductive Atom where
  | lowerRadioactivitySetup
  | lowerWaveOverlapCalculation
  | lowerWaveOverlapDecay
  | higherRadioactivitySetup
  | higherWaveOverlapCalculation
  | higherWaveOverlapDecay
  | overlapRateComparisonCalculation
  | establishedOverlapRateComparison
  | scatteringConsistencyCalculation
  | establishedScatteringConsistency
  | interpretiveScope
  | completeScopedResult
deriving DecidableEq, Repr

inductive ClaimId where
  | lowerSetup
  | lowerWaveCalculation
  | lowerDecayResult
  | higherSetup
  | higherWaveCalculation
  | higherDecayResult
  | comparisonCalculation
  | comparisonResult
  | scatteringCalculation
  | scatteringResult
  | interpretiveScope
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateLowerRadioactivitySetup
  | supplyLowerWaveOverlapCalculation
  | deriveLowerDecay
  | stateHigherRadioactivitySetup
  | supplyHigherWaveOverlapCalculation
  | deriveHigherDecay
  | supplyOverlapRateComparisonCalculation
  | deriveEnergyRateTrend
  | supplyScatteringConsistencyCalculation
  | deriveScatteringConsistency
  | retainInterpretiveScope
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | lowerWaveOverlapDecay
  | higherWaveOverlapDecay
  | overlapRateComparison
  | scatteringConsistency
  | interpretiveScope
  | completeScopedResult
deriving DecidableEq, Repr

inductive RouteKind where
  | waveOverlapEscape
  | conditionalEnergyRateTrend
  | incomingScatteringConsistency
  | analogyAndMechanismInterpretation
  | completePaperAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "R. W. Gurney and E. U. Condon, Wave Mechanics and Radioactive Disintegration, Nature 122, 439 (1928)"
    locator := locator ++ ": " ++ description
    relation := relation }

def journalPage
    (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper "journal page 439" description relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .lowerSetup .lowerRadioactivitySetup .setupPremise
      [journalPage
        "take the observed positive-rate exponential lifetime law as input, derive future survival and escape by conditioning actual record events, retain the separate author history/chance interpretation, nuclear-scale wave mechanics, an attractive interior orbit, exterior Coulomb motion, a finite barrier, classical confinement, and the original alpha-energy example of 4 million volts"],
    paperClaim .lowerWaveCalculation .lowerWaveOverlapCalculation .intermediate
      [journalPage
        "select and construct an interior/exterior wavefunction pair, retain exponential under-barrier decay plus selected small-finite overlap, positive decay rate, positive observation duration, and the corresponding elapsed-time escape probability, and turn its overlap into radioactive decay"
        .reconstructedStep],
    paperClaim .lowerDecayResult .lowerWaveOverlapDecay .mainConclusion
      [journalPage
        "establish spontaneous chance-governed escape from the selected lower-energy interior/exterior wave pair"
        .reconstructedStep],

    paperClaim .higherSetup .higherRadioactivitySetup .setupPremise
      [journalPage
        "select a second radioactive nucleus with its own observed exponential record law and physically bound positive rate; derive age-independent residual-lifetime probabilities for the conditional energy-rate comparison"],
    paperClaim .higherWaveCalculation .higherWaveOverlapCalculation .intermediate
      [journalPage
        "select a second interior/exterior wave pair with its own small-finite overlap, positive decay rate, positive observation duration, and elapsed-time escape chance, and apply the same overlapping-wave route to the higher-energy selection"
        .reconstructedStep],
    paperClaim .higherDecayResult .higherWaveOverlapDecay .mainConclusion
      [journalPage
        "establish spontaneous chance-governed escape from the selected higher-energy interior/exterior wave pair"
        .reconstructedStep],

    paperClaim .comparisonCalculation .overlapRateComparisonCalculation
      .intermediate
      [journalPage
        "relate decay rate to overlap and barrier height and, conditional on similar potential curves and equal positive observation durations, retain distinct strict selected energy, overlap, decay-rate, and escape-probability orderings"
        .reconstructedStep],
    paperClaim .comparisonResult .establishedOverlapRateComparison
      .mainConclusion
      [journalPage
        "obtain a qualitative understanding of the Geiger-Nuttall relation and the broad range of radioactive lifetimes"
        .reconstructedStep],

    paperClaim .scatteringCalculation .scatteringConsistencyCalculation
      .intermediate
      [journalPage
        "retain the original uranium alpha range of 2.7 cm and argue that a faster incoming alpha below the Coulomb barrier turns at an exterior radius, preserving the inverse-square force without reaching the nuclear region"
        .reconstructedStep],
    paperClaim .scatteringResult .establishedScatteringConsistency
      .mainConclusion
      [journalPage
        "reconcile the decay model with the observed absence of inverse-square-law deviations in uranium scattering"
        .reconstructedStep],

    paperClaim .interpretiveScope .interpretiveScope .intermediate
      [journalPage
        "compare the mechanism with field emission without deriving nuclear escape from that analogy, reject explosive ejection, and do not attribute a printed quantitative tunneling exponent or complex-energy calculation to the letter"],
    paperClaim .completeResult .completeScopedResult .mainConclusion
      [originalPaper "complete Nature letter"
        "assemble the decay, comparison, scattering, and interpretive routes"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateLowerRadioactivitySetup, premises := [],
      conclusion := .lowerSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyLowerWaveOverlapCalculation, premises := [],
      conclusion := .lowerWaveCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveLowerDecay,
      premises := [.lowerSetup, .lowerWaveCalculation],
      conclusion := .lowerDecayResult, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateHigherRadioactivitySetup, premises := [],
      conclusion := .higherSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyHigherWaveOverlapCalculation, premises := [],
      conclusion := .higherWaveCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveHigherDecay,
      premises := [.higherSetup, .higherWaveCalculation],
      conclusion := .higherDecayResult, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .supplyOverlapRateComparisonCalculation,
      premises := [],
      conclusion := .comparisonCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveEnergyRateTrend,
      premises := [.lowerDecayResult, .higherDecayResult,
        .comparisonCalculation],
      conclusion := .comparisonResult, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .supplyScatteringConsistencyCalculation,
      premises := [],
      conclusion := .scatteringCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveScatteringConsistency,
      premises := [.lowerDecayResult, .scatteringCalculation],
      conclusion := .scatteringResult, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .retainInterpretiveScope, premises := [],
      conclusion := .interpretiveScope, inference := .introduce,
      justification := .interpretiveInference },
    { id := .assembleCompleteResult,
      premises := [.comparisonResult, .scatteringResult, .interpretiveScope],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .paperDerivation }
  ]

def stepSources : StepId → List SourceRef
  | .stateLowerRadioactivitySetup =>
      [journalPage "state the radioactive and finite-barrier setup"]
  | .supplyLowerWaveOverlapCalculation =>
      [journalPage
        "calculate the escape route and retain small-finite source values for the selected interior/exterior wave pair"]
  | .deriveLowerDecay =>
      [journalPage
        "derive spontaneous chance-governed decay from the selected wave pair"]
  | .stateHigherRadioactivitySetup =>
      [journalPage "select the comparison nucleus"]
  | .supplyHigherWaveOverlapCalculation =>
      [journalPage
        "select the second wave pair, retain its source values, and apply the overlap calculation to the comparison nucleus"]
  | .deriveHigherDecay =>
      [journalPage "derive the second decay result from its selected wave pair"]
  | .supplyOverlapRateComparisonCalculation =>
      [journalPage
        "compare the selected wave pairs and retain strict conditional energy-overlap-rate ordering"]
  | .deriveEnergyRateTrend =>
      [journalPage "interpret the comparison as a qualitative Geiger-Nuttall account"]
  | .supplyScatteringConsistencyCalculation =>
      [journalPage "calculate the incoming-particle turning-point behavior"]
  | .deriveScatteringConsistency =>
      [journalPage "derive consistency with inverse-square scattering"]
  | .retainInterpretiveScope =>
      [journalPage "retain the field-emission analogy and slipping-away picture"]
  | .assembleCompleteResult =>
      [originalPaper "complete Nature letter" "assemble all scoped routes"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def lowerDecayRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .lowerWaveOverlapDecay, kind := .waveOverlapEscape,
    dependsOn := [],
    steps := [.stateLowerRadioactivitySetup,
      .supplyLowerWaveOverlapCalculation,
      .deriveLowerDecay],
    outputs := [.lowerSetup, .lowerWaveCalculation, .lowerDecayResult] }

def higherDecayRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .higherWaveOverlapDecay, kind := .waveOverlapEscape,
    dependsOn := [],
    steps := [.stateHigherRadioactivitySetup,
      .supplyHigherWaveOverlapCalculation,
      .deriveHigherDecay],
    outputs := [.higherSetup, .higherWaveCalculation, .higherDecayResult] }

def comparisonRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .overlapRateComparison, kind := .conditionalEnergyRateTrend,
    dependsOn := [.lowerWaveOverlapDecay, .higherWaveOverlapDecay],
    steps := [.supplyOverlapRateComparisonCalculation,
      .deriveEnergyRateTrend],
    outputs := [.comparisonCalculation, .comparisonResult] }

def scatteringRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scatteringConsistency, kind := .incomingScatteringConsistency,
    dependsOn := [.lowerWaveOverlapDecay],
    steps := [.supplyScatteringConsistencyCalculation,
      .deriveScatteringConsistency],
    outputs := [.scatteringCalculation, .scatteringResult] }

def scopeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .interpretiveScope, kind := .analogyAndMechanismInterpretation,
    dependsOn := [], steps := [.retainInterpretiveScope],
    outputs := [.interpretiveScope] }

def completeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeScopedResult, kind := .completePaperAssessment,
    dependsOn := [.overlapRateComparison, .scatteringConsistency,
      .interpretiveScope],
    steps := [.assembleCompleteResult],
    outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [lowerDecayRoute, higherDecayRoute, comparisonRoute,
    scatteringRoute, scopeRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Gurney-Condon wave mechanics of radioactive decay (1928)"
    sources :=
      [originalPaper "complete original letter"
        "original Nature letter"]
    claims := claims
    steps := steps
    mainConclusion := .completeResult }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by decide

theorem argument_auditable : argument.auditable = true := by decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by decide

theorem wave_and_comparison_routes_expose_source_value_packages :
    lowerDecayRoute.steps.contains .deriveLowerDecay = true ∧
      lowerDecayRoute.outputs.contains .lowerDecayResult = true ∧
        higherDecayRoute.steps.contains .deriveHigherDecay = true ∧
          higherDecayRoute.outputs.contains .higherDecayResult = true ∧
            comparisonRoute.steps.contains .deriveEnergyRateTrend = true ∧
              comparisonRoute.outputs.contains .comparisonResult = true := by
  native_decide

theorem routes_have_exact_predecessor_graph :
    lowerDecayRoute.dependsOn = [] ∧
      higherDecayRoute.dependsOn = [] ∧
      comparisonRoute.dependsOn =
        [.lowerWaveOverlapDecay, .higherWaveOverlapDecay] ∧
      scatteringRoute.dependsOn = [.lowerWaveOverlapDecay] ∧
      scopeRoute.dependsOn = [] ∧
      completeRoute.dependsOn =
        [.overlapRateComparison, .scatteringConsistency,
          .interpretiveScope] := by
  native_decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds lowerDecayRoute = [] ∧
      routedArgument.routeDependencyIds higherDecayRoute = [] ∧
      routedArgument.routeDependencyIds comparisonRoute =
        [.lowerWaveOverlapDecay, .higherWaveOverlapDecay] ∧
      routedArgument.routeDependencyIds scatteringRoute =
        [.lowerWaveOverlapDecay] ∧
      routedArgument.routeDependencyIds scopeRoute = [] ∧
      routedArgument.routeDependencyIds completeRoute =
        [.overlapRateComparison, .scatteringConsistency,
          .interpretiveScope, .lowerWaveOverlapDecay,
          .higherWaveOverlapDecay] := by
  native_decide

theorem local_inputs_are_independent_hypotheses :
    argument.stepRule? .stateLowerRadioactivitySetup =
        some ([], .lowerSetup) ∧
      argument.stepRule? .stateHigherRadioactivitySetup =
        some ([], .higherSetup) ∧
      argument.stepRule? .retainInterpretiveScope =
        some ([], .interpretiveScope) := by
  native_decide

-- These implication-shaped calculations are source-supplied contracts. Their
-- antecedents are selected only when the result steps apply them.
theorem calculation_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyLowerWaveOverlapCalculation =
        some ([], .lowerWaveCalculation) ∧
      argument.stepRule? .supplyHigherWaveOverlapCalculation =
        some ([], .higherWaveCalculation) ∧
      argument.stepRule? .supplyOverlapRateComparisonCalculation =
        some ([], .comparisonCalculation) ∧
      argument.stepRule? .supplyScatteringConsistencyCalculation =
        some ([], .scatteringCalculation) := by
  native_decide

theorem result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveLowerDecay =
        some ([.lowerSetup, .lowerWaveCalculation],
          .lowerDecayResult) ∧
      argument.stepRule? .deriveHigherDecay =
        some ([.higherSetup, .higherWaveCalculation],
          .higherDecayResult) ∧
      argument.stepRule? .deriveEnergyRateTrend =
        some ([.lowerDecayResult, .higherDecayResult,
          .comparisonCalculation], .comparisonResult) ∧
      argument.stepRule? .deriveScatteringConsistency =
        some ([.lowerDecayResult, .scatteringCalculation],
          .scatteringResult) ∧
      argument.stepRule? .assembleCompleteResult =
        some ([.comparisonResult, .scatteringResult, .interpretiveScope],
          .completeResult) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .comparisonResult .deriveLowerDecay ∧
      argument.ClaimReliesOnStep
        .comparisonResult .deriveHigherDecay ∧
      argument.ClaimReliesOnStep
        .scatteringResult .deriveLowerDecay ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveEnergyRateTrend ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveScatteringConsistency ∧
      argument.ClaimReliesOnStep
        .completeResult .retainInterpretiveScope := by
  native_decide

theorem decay_results_retain_interpretive_status :
    argument.ClaimReliesOnJustification
        .lowerDecayResult .interpretiveInference ∧
      argument.ClaimReliesOnJustification
        .higherDecayResult .interpretiveInference := by
  decide

theorem comparison_retains_conditional_interpretive_status :
    argument.ClaimReliesOnJustification
      .comparisonResult .interpretiveInference := by
  decide

theorem scope_retains_analogy_interpretive_status :
    argument.ClaimReliesOnJustification
      .interpretiveScope .interpretiveInference := by
  decide

end PhysicsLogic.Papers.GurneyCondon1928
