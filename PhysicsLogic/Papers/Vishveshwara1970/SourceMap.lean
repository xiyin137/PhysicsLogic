import PhysicsLogic.Logic.Route

/-!
# Source Map for Vishveshwara 1970

This auxiliary graph records paper order, provenance, dependencies, and
epistemic status. Semantic content lives in the paper root and coverage file.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Vishveshwara1970

open PhysicsLogic.Logic

inductive Atom where
  | kruskalSetup
  | kruskalCalculation
  | establishedKruskalProblem
  | oddHigherSetup
  | oddHigherCalculation
  | establishedOddHigherStability
  | oddDipoleSetup
  | oddDipoleCalculation
  | establishedOddDipoleRemoval
  | evenSetup
  | evenCalculation
  | establishedEvenStability
  | realPacketSetup
  | realPacketCalculation
  | establishedRealPackets
  | stationarySetup
  | stationaryCalculation
  | establishedStationarySector
  | complexSetup
  | complexCalculation
  | establishedComplexInterpretation
  | completenessSetup
  | oddCompletenessInput
  | evenCompletenessGap
  | establishedCompletenessScope
  | completeResult
deriving DecidableEq, Repr

inductive ClaimId where
  | kruskalSetup
  | kruskalCalculation
  | kruskalResult
  | oddHigherSetup
  | oddHigherCalculation
  | oddHigherResult
  | oddDipoleSetup
  | oddDipoleCalculation
  | oddDipoleResult
  | evenSetup
  | evenCalculation
  | evenResult
  | realPacketSetup
  | realPacketCalculation
  | realPacketResult
  | stationarySetup
  | stationaryCalculation
  | stationaryResult
  | complexSetup
  | complexCalculation
  | complexResult
  | completenessSetup
  | oddCompletenessInput
  | evenCompletenessGap
  | completenessResult
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateKruskalSetup
  | calculateKruskalBoundaryProblem
  | establishKruskalProblem
  | stateOddHigherSetup
  | calculateOddHigherExclusion
  | establishOddHigherStability
  | stateOddDipoleSetup
  | calculateOddDipoleGaugeRemoval
  | establishOddDipoleRemoval
  | stateEvenSetup
  | calculateEvenExclusion
  | establishEvenStability
  | stateRealPacketSetup
  | calculateRealWavePackets
  | establishRealPackets
  | stateStationarySetup
  | calculateStationarySector
  | establishStationarySector
  | stateComplexSetup
  | interpretComplexFrequencies
  | establishComplexInterpretation
  | stateCompletenessSetup
  | importOddCompleteness
  | retainEvenCompletenessGap
  | establishCompletenessScope
  | combineCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | kruskalProblem
  | oddHigherModeStability
  | oddDipoleGaugeRemoval
  | evenModeStability
  | realFrequencyWavePackets
  | stationarySector
  | complexFrequencyInterpretation
  | completenessScope
  | completeAssessment
deriving DecidableEq, Repr

inductive RouteKind where
  | kruskalRegularBoundaryProblem
  | oddImaginaryFrequencyExclusion
  | dipoleGaugeRemoval
  | evenImaginaryFrequencyExclusion
  | realFrequencyPacketRegularization
  | stationaryModeClassification
  | dampingResonanceInterpretation
  | qualifiedModeStability
  | scopedSynthesis
deriving DecidableEq, Repr

def originalPaper
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "C. V. Vishveshwara, Stability of the Schwarzschild Metric, Physical Review D 1 (1970) 2870-2879"
    locator := "journal p. " ++ toString page ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .kruskalSetup .kruskalSetup .setupPremise
      [originalPaper 2871
        "adopt the Regge-Wheeler parity modes and first-order Schwarzschild perturbations"],
    paperClaim .kruskalCalculation .kruskalCalculation .intermediate
      [originalPaper 2873
        "use corrected radial equations and replace the Schwarzschild-surface condition by smallness in Kruskal coordinates"
        .reconstructedStep],
    paperClaim .kruskalResult .establishedKruskalProblem .mainConclusion
      [originalPaper 2873
        "formulate the asymptotically flat, Kruskal-regular linear stability test"],

    paperClaim .oddHigherSetup .oddHigherSetup .setupPremise
      [originalPaper 2874
        "retain equations (4.6a) and (4.7a-c) for the tortoise coordinate, odd master variable Q, effective potential, homogeneous wave equation, and h0 reconstruction; r* = r + 2m log(r/(2m)-1), Q = (1-2m/r)h1/r, and V_eff = (1-2m/r)[l(l+1)/r^2-6m/r^3]",
       originalPaper 2875
        "retain equations (4.8a-b) after specializing k = i alpha with positive alpha to exponential growth; Q'' = (alpha^2 + V_eff)Q and h0 = (1/alpha)(rQ)'_*"],
    paperClaim .oddHigherCalculation .oddHigherCalculation .intermediate
      [originalPaper 2875
        "continue the infinity-decaying odd solution to the horizon and transform its forced branch to Kruskal coordinates; Q_outer = exp(-alpha r*) while the opposite-horizon continuation grows as r* tends to minus infinity"
        .reconstructedStep],
    paperClaim .oddHigherResult .establishedOddHigherStability .mainConclusion
      [originalPaper 2876
        "exclude physically admissible growing odd modes with angular momentum greater than one"],

    paperClaim .oddDipoleSetup .oddDipoleSetup .setupPremise
      [originalPaper 2876 "separate the odd angular-momentum-one sector"],
    paperClaim .oddDipoleCalculation .oddDipoleCalculation .intermediate
      [originalPaper 2876
        "use the dipole field equations and cited gauge analysis to remove nonzero-frequency odd dipole perturbations; the nonstationary l = 1 dipole is pure gauge"],
    paperClaim .oddDipoleResult .establishedOddDipoleRemoval .mainConclusion
      [originalPaper 2876
        "classify the nonstationary odd dipole as gauge rather than a physical growing mode"],

    paperClaim .evenSetup .evenSetup .setupPremise
      [originalPaper 2877
        "select the even canonical equations and a purely imaginary frequency"],
    paperClaim .evenCalculation .evenCalculation .intermediate
      [originalPaper 2878
        "use coefficient positivity, incompatible decaying branches, Kruskal divergence, and dipole gauge removal"
        .reconstructedStep],
    paperClaim .evenResult .establishedEvenStability .mainConclusion
      [originalPaper 2878 "exclude physically admissible growing even modes"],

    paperClaim .realPacketSetup .realPacketSetup .setupPremise
      [originalPaper 2876
        "treat odd and even perturbations with real frequencies as gravitational waves"],
    paperClaim .realPacketCalculation .realPacketCalculation .intermediate
      [originalPaper 2878
        "superpose the full real-frequency range into wave packets to remove monochromatic Kruskal-coordinate divergences"],
    paperClaim .realPacketResult .establishedRealPackets .mainConclusion
      [originalPaper 2878 "retain regular incoming and outgoing wave packets"],

    paperClaim .stationarySetup .stationarySetup .setupPremise
      [originalPaper 2878 "set the frequency to zero and classify stationary perturbations"],
    paperClaim .stationaryCalculation .stationaryCalculation .intermediate
      [originalPaper 2878
        "calculate the odd dipole, identify it with source rotation, and exclude higher stationary modes; the stationary l = 1 rotation remains nonzero"],
    paperClaim .stationaryResult .establishedStationarySector .mainConclusion
      [originalPaper 2879
        "retain rotation as the only nontrivial stationary perturbation"],

    paperClaim .complexSetup .complexSetup .setupPremise
      [originalPaper 2879
        "impose outgoing radiation at infinity and ingoing radiation at the horizon"],
    paperClaim .complexCalculation .complexCalculation .intermediate
      [originalPaper 2879
        "interpret lower-half-plane frequencies as damping and scattering resonances, with causal packet propagation; Im k < 0 and the outgoing-infinity and ingoing-horizon conditions remain independent"],
    paperClaim .complexResult .establishedComplexInterpretation .mainConclusion
      [originalPaper 2879
        "connect complex frequencies to damping, resonances, and an indirect stability indication"],

    paperClaim .completenessSetup .completenessSetup .setupPremise
      [originalPaper 2879
        "distinguish exclusion of each imaginary-frequency mode from stability against arbitrary initial perturbations"],
    paperClaim .oddCompletenessInput .oddCompletenessInput .intermediate
      [originalPaper 2879
        "invoke Sturm-Liouville completeness for the odd real-frequency modes"],
    paperClaim .evenCompletenessGap .evenCompletenessGap .intermediate
      [originalPaper 2879
        "state that no parallel even-parity completeness theorem is available and further work is required; odd Sturm-Liouville completeness does not supply even completeness or nonlinear stability"],
    paperClaim .completenessResult .establishedCompletenessScope .mainConclusion
      [originalPaper 2879
        "retain a formal linear mode-stability conclusion while withholding a fully rigorous arbitrary-perturbation theorem"],

    paperClaim .completeResult .completeResult .mainConclusion
      [originalPaper 2870 "paper abstract and stability program",
       originalPaper 2879 "qualified conclusion and remaining completeness problem"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateKruskalSetup, premises := [],
      conclusion := .kruskalSetup, inference := .introduce,
      justification := .importedResult },
    { id := .calculateKruskalBoundaryProblem,
      premises := [], conclusion := .kruskalCalculation,
      inference := .reduction, justification := .paperDerivation },
    { id := .establishKruskalProblem,
      premises := [.kruskalSetup, .kruskalCalculation],
      conclusion := .kruskalResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateOddHigherSetup, premises := [.kruskalResult],
      conclusion := .oddHigherSetup, inference := .introduce,
      justification := .logicalRule },
    { id := .calculateOddHigherExclusion,
      premises := [], conclusion := .oddHigherCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .establishOddHigherStability,
      premises := [.oddHigherSetup, .oddHigherCalculation],
      conclusion := .oddHigherResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateOddDipoleSetup, premises := [.kruskalResult],
      conclusion := .oddDipoleSetup, inference := .introduce,
      justification := .logicalRule },
    { id := .calculateOddDipoleGaugeRemoval,
      premises := [], conclusion := .oddDipoleCalculation,
      inference := .reduction, justification := .importedResult },
    { id := .establishOddDipoleRemoval,
      premises := [.oddDipoleSetup, .oddDipoleCalculation],
      conclusion := .oddDipoleResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateEvenSetup, premises := [.kruskalResult],
      conclusion := .evenSetup, inference := .introduce,
      justification := .logicalRule },
    { id := .calculateEvenExclusion, premises := [],
      conclusion := .evenCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .establishEvenStability,
      premises := [.evenSetup, .evenCalculation],
      conclusion := .evenResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateRealPacketSetup,
      premises := [.oddHigherResult, .evenResult],
      conclusion := .realPacketSetup, inference := .introduce,
      justification := .logicalRule },
    { id := .calculateRealWavePackets, premises := [],
      conclusion := .realPacketCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .establishRealPackets,
      premises := [.realPacketSetup, .realPacketCalculation],
      conclusion := .realPacketResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateStationarySetup, premises := [.kruskalResult],
      conclusion := .stationarySetup, inference := .introduce,
      justification := .logicalRule },
    { id := .calculateStationarySector, premises := [],
      conclusion := .stationaryCalculation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .establishStationarySector,
      premises := [.stationarySetup, .stationaryCalculation],
      conclusion := .stationaryResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateComplexSetup, premises := [.realPacketResult],
      conclusion := .complexSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .interpretComplexFrequencies, premises := [],
      conclusion := .complexCalculation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .establishComplexInterpretation,
      premises := [.complexSetup, .complexCalculation],
      conclusion := .complexResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateCompletenessSetup,
      premises := [.oddHigherResult, .oddDipoleResult, .evenResult,
        .realPacketResult, .stationaryResult, .complexResult],
      conclusion := .completenessSetup, inference := .introduce,
      justification := .logicalRule },
    { id := .importOddCompleteness, premises := [],
      conclusion := .oddCompletenessInput,
      inference := .logicalComposition, justification := .importedResult },
    { id := .retainEvenCompletenessGap, premises := [],
      conclusion := .evenCompletenessGap, inference := .obstruction,
      justification := .openObligation },
    { id := .establishCompletenessScope,
      premises := [.completenessSetup, .oddCompletenessInput,
        .evenCompletenessGap],
      conclusion := .completenessResult,
      inference := .logicalComposition, justification := .logicalRule },

    { id := .combineCompleteResult,
      premises := [.kruskalResult, .oddHigherResult, .oddDipoleResult,
        .evenResult, .realPacketResult, .stationaryResult,
        .complexResult, .completenessResult],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .logicalRule }
  ]

def stepSources : StepId -> List SourceRef
  | .stateKruskalSetup =>
      [originalPaper 2871 "Regge-Wheeler modes and corrected field equations"]
  | .calculateKruskalBoundaryProblem =>
      [originalPaper 2873 "Kruskal-coordinate boundary criterion"]
  | .establishKruskalProblem =>
      [originalPaper 2873 "regular-horizon stability formulation"]
  | .stateOddHigherSetup =>
      [originalPaper 2874 "odd master equation and imaginary frequency"]
  | .calculateOddHigherExclusion =>
      [originalPaper 2875 "odd asymptotic branch calculation"]
  | .establishOddHigherStability =>
      [originalPaper 2876 "odd higher-mode exclusion"]
  | .stateOddDipoleSetup => [originalPaper 2876 "odd dipole case"]
  | .calculateOddDipoleGaugeRemoval =>
      [originalPaper 2876 "dipole gauge reduction"]
  | .establishOddDipoleRemoval =>
      [originalPaper 2876 "odd dipole has no physical existence"]
  | .stateEvenSetup => [originalPaper 2877 "even imaginary-frequency case"]
  | .calculateEvenExclusion =>
      [originalPaper 2878 "positivity, branch mismatch, and Kruskal divergence"]
  | .establishEvenStability =>
      [originalPaper 2878 "even mode-stability conclusion"]
  | .stateRealPacketSetup =>
      [originalPaper 2876 "odd real-frequency waves",
       originalPaper 2878 "even real-frequency waves"]
  | .calculateRealWavePackets =>
      [originalPaper 2878 "wave-packet superposition removes divergence"]
  | .establishRealPackets =>
      [originalPaper 2878 "regular wave-packet conclusion"]
  | .stateStationarySetup => [originalPaper 2878 "zero-frequency sector"]
  | .calculateStationarySector =>
      [originalPaper 2878 "rotation and stationary higher-mode analysis"]
  | .establishStationarySector =>
      [originalPaper 2879 "stationary-mode classification"]
  | .stateComplexSetup =>
      [originalPaper 2879 "outgoing and ingoing radiation conditions"]
  | .interpretComplexFrequencies =>
      [originalPaper 2879 "damping, resonance, and causality interpretation"]
  | .establishComplexInterpretation =>
      [originalPaper 2879 "complex-frequency significance"]
  | .stateCompletenessSetup =>
      [originalPaper 2879 "single-mode versus arbitrary-perturbation stability"]
  | .importOddCompleteness =>
      [originalPaper 2879 "odd Sturm-Liouville completeness"]
  | .retainEvenCompletenessGap =>
      [originalPaper 2879 "missing even completeness theorem"]
  | .establishCompletenessScope =>
      [originalPaper 2879 "formal rather than fully rigorous conclusion"]
  | .combineCompleteResult =>
      [originalPaper 2870 "abstract", originalPaper 2879 "conclusion"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Stability of the Schwarzschild Metric (1970)"
    sources := [originalPaper 2870 "complete original paper, pp. 2870-2879"]
    claims := claims
    steps := steps
    mainConclusion := .completeResult }

def kruskalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .kruskalProblem, kind := .kruskalRegularBoundaryProblem,
    dependsOn := [],
    steps := [.stateKruskalSetup, .calculateKruskalBoundaryProblem,
      .establishKruskalProblem], outputs := [.kruskalResult] }

def oddHigherRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .oddHigherModeStability,
    kind := .oddImaginaryFrequencyExclusion,
    dependsOn := [.kruskalProblem],
    steps := [.stateOddHigherSetup, .calculateOddHigherExclusion,
      .establishOddHigherStability], outputs := [.oddHigherResult] }

def oddDipoleRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .oddDipoleGaugeRemoval, kind := .dipoleGaugeRemoval,
    dependsOn := [.kruskalProblem],
    steps := [.stateOddDipoleSetup, .calculateOddDipoleGaugeRemoval,
      .establishOddDipoleRemoval], outputs := [.oddDipoleResult] }

def evenRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .evenModeStability, kind := .evenImaginaryFrequencyExclusion,
    dependsOn := [.kruskalProblem],
    steps := [.stateEvenSetup, .calculateEvenExclusion,
      .establishEvenStability], outputs := [.evenResult] }

def realPacketRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .realFrequencyWavePackets,
    kind := .realFrequencyPacketRegularization,
    dependsOn := [.oddHigherModeStability, .evenModeStability],
    steps := [.stateRealPacketSetup, .calculateRealWavePackets,
      .establishRealPackets], outputs := [.realPacketResult] }

def stationaryRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .stationarySector, kind := .stationaryModeClassification,
    dependsOn := [.kruskalProblem],
    steps := [.stateStationarySetup, .calculateStationarySector,
      .establishStationarySector], outputs := [.stationaryResult] }

def complexRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .complexFrequencyInterpretation,
    kind := .dampingResonanceInterpretation,
    dependsOn := [.realFrequencyWavePackets],
    steps := [.stateComplexSetup, .interpretComplexFrequencies,
      .establishComplexInterpretation], outputs := [.complexResult] }

def completenessRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completenessScope, kind := .qualifiedModeStability,
    dependsOn := [.oddHigherModeStability, .oddDipoleGaugeRemoval,
      .evenModeStability, .realFrequencyWavePackets, .stationarySector,
      .complexFrequencyInterpretation],
    steps := [.stateCompletenessSetup, .importOddCompleteness,
      .retainEvenCompletenessGap, .establishCompletenessScope],
    outputs := [.completenessResult] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeAssessment, kind := .scopedSynthesis,
    dependsOn := [.kruskalProblem, .oddHigherModeStability,
      .oddDipoleGaugeRemoval, .evenModeStability,
      .realFrequencyWavePackets, .stationarySector,
      .complexFrequencyInterpretation, .completenessScope],
    steps := [.combineCompleteResult], outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [kruskalRoute, oddHigherRoute, oddDipoleRoute, evenRoute,
    realPacketRoute, stationaryRoute, complexRoute, completenessRoute,
    completeRoute]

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
    kruskalRoute.dependsOn = [] ∧
      oddHigherRoute.dependsOn = [.kruskalProblem] ∧
      oddDipoleRoute.dependsOn = [.kruskalProblem] ∧
      evenRoute.dependsOn = [.kruskalProblem] ∧
      realPacketRoute.dependsOn =
        [.oddHigherModeStability, .evenModeStability] ∧
      stationaryRoute.dependsOn = [.kruskalProblem] ∧
      complexRoute.dependsOn = [.realFrequencyWavePackets] ∧
      completenessRoute.dependsOn =
        [.oddHigherModeStability, .oddDipoleGaugeRemoval,
          .evenModeStability, .realFrequencyWavePackets,
          .stationarySector, .complexFrequencyInterpretation] ∧
      completeRoute.dependsOn =
        [.kruskalProblem, .oddHigherModeStability,
          .oddDipoleGaugeRemoval, .evenModeStability,
          .realFrequencyWavePackets, .stationarySector,
          .complexFrequencyInterpretation, .completenessScope] := by
  native_decide

theorem source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateKruskalSetup =
        some ([], .kruskalSetup) ∧
      argument.stepRule? .calculateKruskalBoundaryProblem =
        some ([], .kruskalCalculation) ∧
      argument.stepRule? .calculateOddHigherExclusion =
        some ([], .oddHigherCalculation) ∧
      argument.stepRule? .calculateOddDipoleGaugeRemoval =
        some ([], .oddDipoleCalculation) ∧
      argument.stepRule? .calculateEvenExclusion =
        some ([], .evenCalculation) ∧
      argument.stepRule? .calculateRealWavePackets =
        some ([], .realPacketCalculation) ∧
      argument.stepRule? .calculateStationarySector =
        some ([], .stationaryCalculation) ∧
      argument.stepRule? .interpretComplexFrequencies =
        some ([], .complexCalculation) ∧
      argument.stepRule? .importOddCompleteness =
        some ([], .oddCompletenessInput) ∧
      argument.stepRule? .retainEvenCompletenessGap =
        some ([], .evenCompletenessGap) := by
  native_decide

theorem dependent_setups_apply_exact_predecessors :
    argument.stepRule? .stateOddHigherSetup =
        some ([.kruskalResult], .oddHigherSetup) ∧
      argument.stepRule? .stateOddDipoleSetup =
        some ([.kruskalResult], .oddDipoleSetup) ∧
      argument.stepRule? .stateEvenSetup =
        some ([.kruskalResult], .evenSetup) ∧
      argument.stepRule? .stateRealPacketSetup =
        some ([.oddHigherResult, .evenResult], .realPacketSetup) ∧
      argument.stepRule? .stateStationarySetup =
        some ([.kruskalResult], .stationarySetup) ∧
      argument.stepRule? .stateComplexSetup =
        some ([.realPacketResult], .complexSetup) ∧
      argument.stepRule? .stateCompletenessSetup =
        some ([.oddHigherResult, .oddDipoleResult, .evenResult,
          .realPacketResult, .stationaryResult, .complexResult],
          .completenessSetup) := by
  native_decide

theorem result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .establishKruskalProblem =
        some ([.kruskalSetup, .kruskalCalculation], .kruskalResult) ∧
      argument.stepRule? .establishOddHigherStability =
        some ([.oddHigherSetup, .oddHigherCalculation],
          .oddHigherResult) ∧
      argument.stepRule? .establishOddDipoleRemoval =
        some ([.oddDipoleSetup, .oddDipoleCalculation],
          .oddDipoleResult) ∧
      argument.stepRule? .establishEvenStability =
        some ([.evenSetup, .evenCalculation], .evenResult) ∧
      argument.stepRule? .establishRealPackets =
        some ([.realPacketSetup, .realPacketCalculation],
          .realPacketResult) ∧
      argument.stepRule? .establishStationarySector =
        some ([.stationarySetup, .stationaryCalculation],
          .stationaryResult) ∧
      argument.stepRule? .establishComplexInterpretation =
        some ([.complexSetup, .complexCalculation], .complexResult) ∧
      argument.stepRule? .establishCompletenessScope =
        some ([.completenessSetup, .oddCompletenessInput,
          .evenCompletenessGap], .completenessResult) ∧
      argument.stepRule? .combineCompleteResult =
        some ([.kruskalResult, .oddHigherResult, .oddDipoleResult,
          .evenResult, .realPacketResult, .stationaryResult,
          .complexResult, .completenessResult], .completeResult) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .oddHigherResult .establishKruskalProblem ∧
      argument.ClaimReliesOnStep
        .oddDipoleResult .establishKruskalProblem ∧
        argument.ClaimReliesOnStep
          .evenResult .establishKruskalProblem ∧
          argument.ClaimReliesOnStep
            .realPacketResult .establishOddHigherStability ∧
            argument.ClaimReliesOnStep
              .realPacketResult .establishEvenStability ∧
              argument.ClaimReliesOnStep
                .stationaryResult .establishKruskalProblem ∧
                argument.ClaimReliesOnStep
                  .complexResult .establishRealPackets ∧
                  argument.ClaimReliesOnStep
                    .completenessResult .establishOddHigherStability ∧
                    argument.ClaimReliesOnStep
                      .completenessResult .establishOddDipoleRemoval ∧
                      argument.ClaimReliesOnStep
                        .completenessResult .establishEvenStability ∧
                        argument.ClaimReliesOnStep
                          .completenessResult .establishRealPackets ∧
                          argument.ClaimReliesOnStep
                            .completenessResult .establishStationarySector ∧
                            argument.ClaimReliesOnStep
                              .completenessResult
                                .establishComplexInterpretation ∧
                              argument.ClaimReliesOnStep
                                .completeResult .establishKruskalProblem ∧
                                argument.ClaimReliesOnStep
                                  .completeResult
                                    .establishOddHigherStability ∧
                                  argument.ClaimReliesOnStep
                                    .completeResult
                                      .establishOddDipoleRemoval ∧
                                    argument.ClaimReliesOnStep
                                      .completeResult
                                        .establishEvenStability ∧
                                      argument.ClaimReliesOnStep
                                        .completeResult
                                          .establishRealPackets ∧
                                        argument.ClaimReliesOnStep
                                          .completeResult
                                            .establishStationarySector ∧
                                          argument.ClaimReliesOnStep
                                            .completeResult
                                              .establishComplexInterpretation ∧
                                            argument.ClaimReliesOnStep
                                              .completeResult
                                                .establishCompletenessScope := by
  native_decide

theorem kruskal_result_retains_imported_setup :
    argument.ClaimReliesOnJustification
      .kruskalResult .importedResult := by
  decide

theorem odd_dipole_result_retains_imported_gauge_analysis :
    argument.ClaimReliesOnJustification
      .oddDipoleResult .importedResult := by
  decide

theorem even_result_retains_deferred_positivity_calculation :
    argument.ClaimReliesOnJustification
      .evenResult .deferredCalculation := by
  decide

theorem stationary_and_complex_results_retain_interpretive_status :
    argument.ClaimReliesOnJustification
        .stationaryResult .interpretiveInference ∧
      argument.ClaimReliesOnJustification
        .complexResult .interpretiveInference := by
  decide

theorem completeness_result_retains_imported_and_open_status :
    argument.ClaimReliesOnJustification
        .completenessResult .importedResult ∧
      argument.ClaimReliesOnJustification
        .completenessResult .openObligation := by
  decide

theorem complete_result_retains_all_epistemic_qualifiers :
    argument.ClaimReliesOnJustification
        .completeResult .importedResult ∧
      argument.ClaimReliesOnJustification
          .completeResult .deferredCalculation ∧
        argument.ClaimReliesOnJustification
            .completeResult .interpretiveInference ∧
          argument.ClaimReliesOnJustification
            .completeResult .openObligation := by
  decide

end PhysicsLogic.Papers.Vishveshwara1970
