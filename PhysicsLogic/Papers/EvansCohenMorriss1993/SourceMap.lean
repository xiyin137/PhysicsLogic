import PhysicsLogic.Logic.Route

/-!
# Source Map for Evans, Cohen, and Morriss 1993

This auxiliary graph records provenance, paper order, and epistemic status.
The semantic propositions and checked deductions live in the paper root and
coverage module. The reversal route retains the paper's distinction between
ordinary time reversal and the fixed-shear combined transformation, and the
ratio route is anchored to aggregated stress windows rather than one segment.
The measure and ratio results retain the value-level equations (1) and (8)
through paper-local readouts rather than only named relation families.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.EvansCohenMorriss1993

open PhysicsLogic.Logic

inductive Atom where
  | segmentMeasureSetup
  | segmentMeasureProposal
  | establishedSegmentMeasure
  | reversalPairSetup
  | reversalPairCalculation
  | establishedReversalPair
  | probabilityRatioSetup
  | probabilityRatioCalculation
  | establishedProbabilityRatio
  | simulationSetup
  | simulationCalculation
  | indirectSupportBridge
  | establishedNumericalAssessment
  | secondLawSetup
  | entropyInterpretation
  | secondLawBridge
  | establishedSecondLawAssessment
  | scopeSetup
  | scopeCalculation
  | establishedScopeAssessment
  | completeResult
deriving DecidableEq, Repr

inductive ClaimId where
  | measureSetup
  | measureProposal
  | measureResult
  | reversalSetup
  | reversalCalculation
  | reversalResult
  | ratioSetup
  | ratioCalculation
  | ratioResult
  | simulationSetup
  | simulationCalculation
  | simulationBridge
  | simulationResult
  | secondLawSetup
  | entropyInterpretation
  | secondLawBridge
  | secondLawResult
  | scopeSetup
  | scopeCalculation
  | scopeResult
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateMeasureSetup
  | proposeSegmentMeasure
  | establishSegmentMeasure
  | stateReversalSetup
  | calculateReversalPair
  | establishReversalPair
  | stateRatioSetup
  | calculateProbabilityRatio
  | establishProbabilityRatio
  | stateSimulationSetup
  | calculateSimulationSlope
  | stateIndirectSupportBridge
  | establishNumericalAssessment
  | stateSecondLawSetup
  | interpretEntropyProduction
  | stateSecondLawBridge
  | establishSecondLawAssessment
  | stateScopeSetup
  | calculateScope
  | establishScopeAssessment
  | combineCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | segmentMeasure
  | reversalPair
  | probabilityRatio
  | numericalAssessment
  | secondLawAssessment
  | scopeAssessment
  | completeAssessment
deriving DecidableEq, Repr

inductive RouteKind where
  | conjecturedFiniteSegmentMeasure
  | fixedShearCombinedReversalPair
  | finiteSegmentProbabilityRatio
  | molecularDynamicsComparison
  | finiteViolationAsymptoticSecondLaw
  | qualifiedApplicabilityScope
  | scopedSynthesis
deriving DecidableEq, Repr

def originalPaper
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "D. J. Evans, E. G. D. Cohen, and G. P. Morriss, Probability of Second Law Violations in Shearing Steady States, Physical Review Letters 71 (1993) 2401-2404"
    locator := "journal p. " ++ toString page ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .measureSetup .segmentMeasureSetup .setupPremise
      [originalPaper 2401
        "select finite trajectory segments and their expanding stability eigenvalues"
        .normalizedStatement],
    paperClaim .measureProposal .segmentMeasureProposal .intermediate
      [originalPaper 2401
        "propose equation (1) as the normalized inverse-stability and exponential-Lyapunov finite-segment measure without claiming a direct observational test of its individual segment weights"],
    paperClaim .measureResult .establishedSegmentMeasure .mainConclusion
      [originalPaper 2401
        "describe the many-particle measure as not yet well founded but potentially useful"],

    paperClaim .reversalSetup .reversalPairSetup .setupPremise
      [originalPaper 2402
        "choose a thermostatted SLLOD shearing steady state with fixed internal energy",
       originalPaper 2402
        "distinguish the ordinary time reverse, which keeps stress but reverses shear, from the sampled opposite-stress partner"],
    paperClaim .reversalCalculation .reversalPairCalculation .intermediate
      [originalPaper 2401 "derive equations (4)-(5) from reversed local Lyapunov exponents",
       originalPaper 2402
        "apply the combined fixed-shear transformation and reverse the local Lyapunov exponents"
        .reconstructedStep],
    paperClaim .reversalResult .establishedReversalPair .mainConclusion
      [originalPaper 2402
        "pair positive and negative shear-stress segments at the imposed shear rate without identifying the pair with the ordinary time reverse"],

    paperClaim .ratioSetup .probabilityRatioSetup .setupPremise
      [originalPaper 2402
        "collect segments with fixed opposite stress values and aggregate their proposed-measure weights"
        .normalizedStatement],
    paperClaim .ratioCalculation .probabilityRatioCalculation .intermediate
      [originalPaper 2402
        "calculate equation (8), the exponential ratio with the starred conditional average of N d <alpha_i>_tau tau on the selected stress window"],
    paperClaim .ratioResult .establishedProbabilityRatio .mainConclusion
      [originalPaper 2402
        "obtain a finite-segment stress-window probability ratio controlled by conditional phase contraction"],

    paperClaim .simulationSetup .simulationSetup .setupPremise
      [originalPaper 2402
        "simulate 56 thermostatted WCA disks at selected shear rates and segment durations"],
    paperClaim .simulationCalculation .simulationCalculation .intermediate
      [originalPaper 2403
        "fit the logarithmic probability-ratio slope and compare its long-time approach with the predicted contraction slope without directly measuring the proposed individual trajectory-segment weights"],
    paperClaim .simulationBridge .indirectSupportBridge .intermediate
      [originalPaper 2403
        "interpret agreement with the ratio consequence as indirect support and not as a direct validation of the normalized proposed segment measure"
        .normalizedStatement],
    paperClaim .simulationResult .establishedNumericalAssessment .evidence
      [originalPaper 2403
        "report agreement with equation (8) as an indirect fluctuation-ratio test while leaving a direct equation-(1) measure test unavailable"],

    paperClaim .secondLawSetup .secondLawSetup .setupPremise
      [originalPaper 2402
        "observe finite positive-stress tail segments with negative entropy production"],
    paperClaim .entropyInterpretation .entropyInterpretation .intermediate
      [originalPaper 2403
        "identify long-time phase contraction divided by Boltzmann's constant with generalized entropy production"
        .normalizedStatement],
    paperClaim .secondLawBridge .secondLawBridge .intermediate
      [originalPaper 2402
        "read finite negative-production segments as temporary violations whose probability is suppressed with time"
        .reconstructedStep,
       originalPaper 2403
        "recover the ensemble second law only in the long-time limit"
        .reconstructedStep],
    paperClaim .secondLawResult .establishedSecondLawAssessment .mainConclusion
      [originalPaper 2402
        "sample finite negative-production segments and interpret them as temporary second-law violations rather than excluding them pathwise"
        .reconstructedStep,
       originalPaper 2403
        "recover the second-law statement only asymptotically as the violation probability disappears in the infinite-time limit"],

    paperClaim .scopeSetup .scopeSetup .setupPremise
      [originalPaper 2401 "state that the proposed measure is not yet well founded"],
    paperClaim .scopeCalculation .scopeCalculation .intermediate
      [originalPaper 2403
        "explain the independent-segment versus observable-fluctuation sampling compromise"
        .normalizedStatement],
    paperClaim .scopeResult .establishedScopeAssessment .mainConclusion
      [originalPaper 2403 "call the ratio comparison an indirect rather than direct measure test",
       originalPaper 2404 "hope for tests on other statistical-mechanics problems"],

    paperClaim .completeResult .completeResult .mainConclusion
      [originalPaper 2401 "proposed dynamical measure and finite-segment ratio",
       originalPaper 2403 "simulation, entropy interpretation, and limitations",
       originalPaper 2404 "qualified extension outlook"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateMeasureSetup, premises := [], conclusion := .measureSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .proposeSegmentMeasure, premises := [],
      conclusion := .measureProposal, inference := .computation,
      justification := .conjecture },
    { id := .establishSegmentMeasure,
      premises := [.measureSetup, .measureProposal],
      conclusion := .measureResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .stateReversalSetup, premises := [],
      conclusion := .reversalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .calculateReversalPair, premises := [],
      conclusion := .reversalCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .establishReversalPair,
      premises := [.measureResult, .reversalSetup, .reversalCalculation],
      conclusion := .reversalResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateRatioSetup, premises := [],
      conclusion := .ratioSetup, inference := .introduce,
      justification := .conjecture },
    { id := .calculateProbabilityRatio, premises := [],
      conclusion := .ratioCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .establishProbabilityRatio,
      premises := [.reversalResult, .ratioSetup, .ratioCalculation],
      conclusion := .ratioResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateSimulationSetup, premises := [],
      conclusion := .simulationSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .calculateSimulationSlope, premises := [],
      conclusion := .simulationCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .stateIndirectSupportBridge, premises := [],
      conclusion := .simulationBridge, inference := .introduce,
      justification := .interpretiveInference },
    { id := .establishNumericalAssessment,
      premises := [.ratioResult, .simulationSetup, .simulationCalculation,
        .simulationBridge],
      conclusion := .simulationResult, inference := .evidentialSupport,
      justification := .interpretiveInference },

    { id := .stateSecondLawSetup, premises := [],
      conclusion := .secondLawSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .interpretEntropyProduction, premises := [],
      conclusion := .entropyInterpretation, inference := .approximation,
      justification := .controlledApproximation },
    { id := .stateSecondLawBridge, premises := [],
      conclusion := .secondLawBridge, inference := .introduce,
      justification := .interpretiveInference },
    { id := .establishSecondLawAssessment,
      premises := [.ratioResult, .simulationResult, .secondLawSetup,
        .entropyInterpretation, .secondLawBridge],
      conclusion := .secondLawResult, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateScopeSetup,
      premises := [.measureResult, .simulationResult, .secondLawResult],
      conclusion := .scopeSetup, inference := .introduce,
      justification := .logicalRule },
    { id := .calculateScope, premises := [],
      conclusion := .scopeCalculation, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .establishScopeAssessment,
      premises := [.scopeSetup, .scopeCalculation],
      conclusion := .scopeResult, inference := .logicalComposition,
      justification := .authorExpectation },

    { id := .combineCompleteResult,
      premises := [.measureResult, .reversalResult, .ratioResult,
        .simulationResult, .secondLawResult, .scopeResult],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .logicalRule }
  ]

def stepSources : StepId -> List SourceRef
  | .stateMeasureSetup => [originalPaper 2401 "finite trajectory segments"]
  | .proposeSegmentMeasure => [originalPaper 2401 "equation (1)"]
  | .establishSegmentMeasure => [originalPaper 2401 "measure qualification"]
  | .stateReversalSetup =>
      [originalPaper 2402 "ordinary reverse versus fixed-shear combined map"]
  | .calculateReversalPair =>
      [originalPaper 2402 "fixed-shear stress-reversing transformation"]
  | .establishReversalPair =>
      [originalPaper 2402 "paired segment states at unchanged shear rate"]
  | .stateRatioSetup =>
      [originalPaper 2402 "opposite-stress segment classes and proposed weights"]
  | .calculateProbabilityRatio =>
      [originalPaper 2402 "equation (8) conditional stress-window contraction"]
  | .establishProbabilityRatio =>
      [originalPaper 2402 "finite-segment stress-window ratio"]
  | .stateSimulationSetup => [originalPaper 2402 "WCA simulation"]
  | .calculateSimulationSlope => [originalPaper 2403 "figures 2 and 3"]
  | .stateIndirectSupportBridge =>
      [originalPaper 2403 "interpret slope agreement as indirect evidence"]
  | .establishNumericalAssessment => [originalPaper 2403 "indirect agreement"]
  | .stateSecondLawSetup => [originalPaper 2402 "negative-production tail"]
  | .interpretEntropyProduction => [originalPaper 2403 "long-time production identification"]
  | .stateSecondLawBridge =>
      [originalPaper 2402 "temporary negative-production violations",
       originalPaper 2403 "long-time ensemble-law recovery"]
  | .establishSecondLawAssessment =>
      [originalPaper 2402 "sampled finite pathwise violation" .reconstructedStep,
       originalPaper 2403 "asymptotic ensemble-law recovery"]
  | .stateScopeSetup => [originalPaper 2401 "measure status"]
  | .calculateScope => [originalPaper 2403 "segment sampling compromise"]
  | .establishScopeAssessment => [originalPaper 2404 "extension hope"]
  | .combineCompleteResult => [originalPaper 2401 "paper program", originalPaper 2404 "conclusion"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Probability of Second Law Violations in Shearing Steady States (1993)"
    sources := [originalPaper 2401 "complete original paper, pp. 2401-2404"]
    claims := claims
    steps := steps
    mainConclusion := .completeResult }

def measureRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .segmentMeasure, kind := .conjecturedFiniteSegmentMeasure,
    dependsOn := [],
    steps := [.stateMeasureSetup, .proposeSegmentMeasure,
      .establishSegmentMeasure], outputs := [.measureResult] }

def reversalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .reversalPair, kind := .fixedShearCombinedReversalPair,
    dependsOn := [.segmentMeasure],
    steps := [.stateReversalSetup, .calculateReversalPair,
      .establishReversalPair], outputs := [.reversalResult] }

def ratioRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .probabilityRatio, kind := .finiteSegmentProbabilityRatio,
    dependsOn := [.reversalPair],
    steps := [.stateRatioSetup, .calculateProbabilityRatio,
      .establishProbabilityRatio], outputs := [.ratioResult] }

def numericalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .numericalAssessment, kind := .molecularDynamicsComparison,
    dependsOn := [.probabilityRatio],
    steps := [.stateSimulationSetup, .calculateSimulationSlope,
      .stateIndirectSupportBridge, .establishNumericalAssessment],
    outputs := [.simulationResult] }

def secondLawRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .secondLawAssessment,
    kind := .finiteViolationAsymptoticSecondLaw,
    dependsOn := [.probabilityRatio, .numericalAssessment],
    steps := [.stateSecondLawSetup, .interpretEntropyProduction,
      .stateSecondLawBridge, .establishSecondLawAssessment],
    outputs := [.secondLawResult] }

def scopeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scopeAssessment, kind := .qualifiedApplicabilityScope,
    dependsOn := [.segmentMeasure, .numericalAssessment,
      .secondLawAssessment],
    steps := [.stateScopeSetup, .calculateScope,
      .establishScopeAssessment], outputs := [.scopeResult] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeAssessment, kind := .scopedSynthesis,
    dependsOn := [.segmentMeasure, .reversalPair, .probabilityRatio,
      .numericalAssessment, .secondLawAssessment, .scopeAssessment],
    steps := [.combineCompleteResult], outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [measureRoute, reversalRoute, ratioRoute, numericalRoute, secondLawRoute,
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
    measureRoute.dependsOn = [] ∧
      reversalRoute.dependsOn = [.segmentMeasure] ∧
      ratioRoute.dependsOn = [.reversalPair] ∧
      numericalRoute.dependsOn = [.probabilityRatio] ∧
      secondLawRoute.dependsOn =
        [.probabilityRatio, .numericalAssessment] ∧
      scopeRoute.dependsOn =
        [.segmentMeasure, .numericalAssessment,
          .secondLawAssessment] ∧
      completeRoute.dependsOn =
        [.segmentMeasure, .reversalPair, .probabilityRatio,
          .numericalAssessment, .secondLawAssessment,
          .scopeAssessment] := by
  decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds measureRoute = [] ∧
      routedArgument.routeDependencyIds reversalRoute =
        [.segmentMeasure] ∧
      routedArgument.routeDependencyIds ratioRoute =
        [.reversalPair, .segmentMeasure] ∧
      routedArgument.routeDependencyIds numericalRoute =
        [.probabilityRatio, .reversalPair, .segmentMeasure] ∧
      routedArgument.routeDependencyIds secondLawRoute =
        [.probabilityRatio, .numericalAssessment, .reversalPair,
          .segmentMeasure] ∧
      routedArgument.routeDependencyIds scopeRoute =
        [.segmentMeasure, .numericalAssessment, .secondLawAssessment,
          .probabilityRatio, .reversalPair] ∧
      routedArgument.routeDependencyIds completeRoute =
        [.segmentMeasure, .reversalPair, .probabilityRatio,
          .numericalAssessment, .secondLawAssessment,
          .scopeAssessment] := by
  decide

-- Local setup tails and implication-shaped calculations are source inputs.
-- The result steps below join them to inherited predecessor outputs.
theorem local_inputs_and_contracts_are_independent_hypotheses :
    argument.stepRule? .stateMeasureSetup =
        some ([], .measureSetup) ∧
      argument.stepRule? .proposeSegmentMeasure =
        some ([], .measureProposal) ∧
      argument.stepRule? .stateReversalSetup =
        some ([], .reversalSetup) ∧
      argument.stepRule? .calculateReversalPair =
        some ([], .reversalCalculation) ∧
      argument.stepRule? .stateRatioSetup =
        some ([], .ratioSetup) ∧
      argument.stepRule? .calculateProbabilityRatio =
        some ([], .ratioCalculation) ∧
      argument.stepRule? .stateSimulationSetup =
        some ([], .simulationSetup) ∧
      argument.stepRule? .calculateSimulationSlope =
        some ([], .simulationCalculation) ∧
      argument.stepRule? .stateIndirectSupportBridge =
        some ([], .simulationBridge) ∧
      argument.stepRule? .stateSecondLawSetup =
        some ([], .secondLawSetup) ∧
      argument.stepRule? .interpretEntropyProduction =
        some ([], .entropyInterpretation) ∧
      argument.stepRule? .stateSecondLawBridge =
        some ([], .secondLawBridge) ∧
      argument.stepRule? .calculateScope =
        some ([], .scopeCalculation) := by
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor <;> rfl

theorem result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .establishSegmentMeasure =
        some ([.measureSetup, .measureProposal], .measureResult) ∧
      argument.stepRule? .establishReversalPair =
        some ([.measureResult, .reversalSetup, .reversalCalculation],
          .reversalResult) ∧
      argument.stepRule? .establishProbabilityRatio =
        some ([.reversalResult, .ratioSetup, .ratioCalculation],
          .ratioResult) ∧
      argument.stepRule? .establishNumericalAssessment =
        some ([.ratioResult, .simulationSetup, .simulationCalculation,
          .simulationBridge], .simulationResult) ∧
      argument.stepRule? .establishSecondLawAssessment =
        some ([.ratioResult, .simulationResult, .secondLawSetup,
          .entropyInterpretation, .secondLawBridge],
          .secondLawResult) ∧
      argument.stepRule? .stateScopeSetup =
        some ([.measureResult, .simulationResult, .secondLawResult],
          .scopeSetup) ∧
      argument.stepRule? .establishScopeAssessment =
        some ([.scopeSetup, .scopeCalculation], .scopeResult) ∧
      argument.stepRule? .combineCompleteResult =
        some ([.measureResult, .reversalResult, .ratioResult,
          .simulationResult, .secondLawResult, .scopeResult],
          .completeResult) := by
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor <;> rfl

theorem measure_result_retains_conjectural_status :
    argument.ClaimReliesOnJustification .measureResult .conjecture := by
  decide

theorem numerical_result_retains_deferred_and_interpretive_status :
    argument.ClaimReliesOnJustification
        .simulationResult .deferredCalculation ∧
      argument.ClaimReliesOnJustification
        .simulationResult .interpretiveInference := by
  decide

theorem second_law_result_retains_approximate_and_interpretive_status :
    argument.ClaimReliesOnJustification
        .secondLawResult .controlledApproximation ∧
      argument.ClaimReliesOnJustification
        .secondLawResult .interpretiveInference := by
  decide

theorem complete_result_retains_conjectural_deferred_approximate_and_expected_inputs :
    argument.ClaimReliesOnJustification .completeResult .conjecture ∧
      argument.ClaimReliesOnJustification
          .completeResult .deferredCalculation ∧
        argument.ClaimReliesOnJustification
            .completeResult .controlledApproximation ∧
          argument.ClaimReliesOnJustification
            .completeResult .authorExpectation := by
  decide

end PhysicsLogic.Papers.EvansCohenMorriss1993
