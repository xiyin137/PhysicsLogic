import PhysicsLogic.Logic.Route

/-!
# Creutz 1980 Source Map

This auxiliary module records paper order, provenance, and epistemic status.
The proposition-valued physics is in `PhysicsLogic.Papers.Creutz1980`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Creutz1980

open PhysicsLogic.Logic

inductive Atom where
  | latticeMonteCarloSetup
  | regulatedGaugeCalculation
  | regulatedGaugeResult
  | heatBathSetup
  | heatBathCalculation
  | equilibriumSamplingResult
  | perturbativeScalingSetup
  | perturbativeScalingCalculation
  | asymptoticFreedomPrediction
  | loopTensionSetup
  | loopFitCalculation
  | linearPotentialBridge
  | confinementBridge
  | regulatedConfinementResult
  | numericalReliabilitySetup
  | numericalReliabilityCalculation
  | reliableLoopData
  | scalingComparisonSetup
  | scalingComparisonCalculation
  | coexistenceEvidenceBridge
  | coexistenceEvidence
  | scopeAssessment
  | qualifiedConclusion
deriving DecidableEq, Repr

inductive ClaimId where
  | latticeSetup
  | gaugeCalculation
  | gaugeResult
  | heatBathSetup
  | heatBathCalculation
  | equilibriumResult
  | scalingSetup
  | scalingCalculation
  | scalingPrediction
  | loopSetup
  | loopCalculation
  | potentialBridge
  | confinementBridge
  | confinementResult
  | reliabilitySetup
  | reliabilityCalculation
  | reliabilityResult
  | comparisonSetup
  | comparisonCalculation
  | evidenceBridge
  | coexistenceResult
  | scopeAssessment
  | qualifiedConclusion
deriving DecidableEq, Repr

inductive StepId where
  | stateLatticeSetup
  | supplyGaugeCalculation
  | deriveGaugeResult
  | stateHeatBathSetup
  | supplyHeatBathCalculation
  | deriveEquilibriumResult
  | stateScalingSetup
  | supplyScalingCalculation
  | deriveScalingPrediction
  | stateLoopSetup
  | supplyLoopCalculation
  | supplyPotentialBridge
  | supplyConfinementBridge
  | deriveConfinementResult
  | stateReliabilitySetup
  | supplyReliabilityCalculation
  | deriveReliabilityResult
  | stateComparisonSetup
  | supplyComparisonCalculation
  | supplyEvidenceBridge
  | deriveCoexistenceResult
  | stateScopeAssessment
  | retainQualifiedConclusion
deriving DecidableEq, Repr

inductive RouteId where
  | regulatedGaugeConstruction
  | heatBathEquilibrium
  | perturbativeScaling
  | loopAreaConfinement
  | numericalReliability
  | coexistenceEvidence
  | scope
deriving DecidableEq, Repr

inductive RouteKind where
  | exactRegulatedConstruction
  | equilibriumSampling
  | conditionalPerturbativePrediction
  | fittedLoopConfinement
  | numericalCrossCheck
  | qualifiedPhysicalEvidence
  | continuumAndFitLimitation
deriving DecidableEq, Repr

def originalPaper
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "M. Creutz, Monte Carlo Study of Quantized SU(2) Gauge Theory, Physical Review D 21 (1980) 2308-2315"
    locator :=
      "Physical Review D p. " ++ toString page ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .latticeSetup .latticeMonteCarloSetup .setupPremise
      [originalPaper 2309
        "section II selects pure SU(2) fields on a periodic four-dimensional hypercubic lattice"],
    paperClaim .gaugeCalculation .regulatedGaugeCalculation .intermediate
      [originalPaper 2309
        "equations (2.1)-(2.7) define link inversion, the invariant group measure, the plaquette action, closed Wilson loops, and local gauge transformations; the action and closed observables are invariant"
        .reconstructedStep],
    paperClaim .gaugeResult .regulatedGaugeResult .mainConclusion
      [originalPaper 2309
        "the regulated path integral preserves exact local gauge symmetry, action and closed-observable invariance, and is simulated without gauge fixing while gauge-invariant correlations remain unchanged"],

    paperClaim .heatBathSetup .heatBathSetup .setupPremise
      [originalPaper 2309
        "each link is successively replaced by an element drawn from the entire group with local Boltzmann weight; detailed balance is required for every local replacement, not asserted for a fixed ordered sweep"
        .reconstructedStep,
       originalPaper 2309
        "successive entire-group support supplies access to the selected lattice configuration space"
        .reconstructedStep],
    paperClaim .heatBathCalculation .heatBathCalculation .intermediate
      [originalPaper 2309
        "the full-support heat-bath construction and detailed-balance condition supply eventual convergence; a separate interpretation bridge maps that limiting ensemble to equilibrium simulation"
        .reconstructedStep],
    paperClaim .equilibriumResult .equilibriumSamplingResult .mainConclusion
      [originalPaper 2309
        "repeated updates converge, and only through the explicit interpretation bridge is the limiting ensemble used as equilibrium for gauge-invariant correlation measurements"],

    paperClaim .scalingSetup .perturbativeScalingSetup .setupPremise
      [originalPaper 2311
        "section III relates the lattice parameter to the classical Yang-Mills coupling and assumes no nonzero fixed-point obstruction"],
    paperClaim .scalingCalculation .perturbativeScalingCalculation
      .intermediate
      [originalPaper 2311
        "equations (3.10)-(3.17) integrate the perturbative beta function"
        .reconstructedStep],
    paperClaim .scalingPrediction .asymptoticFreedomPrediction
      .mainConclusion
      [originalPaper 2311
        "the bare coupling must decrease logarithmically as the cutoff length is reduced"],

    paperClaim .loopSetup .loopTensionSetup .setupPremise
      [originalPaper 2312
        "equations (3.18)-(3.21) select large Wilson loops, minimum spanning area, static sources, and positive string tension"],
    paperClaim .loopCalculation .loopFitCalculation .intermediate
      [originalPaper 2312
        "retain equations (3.20)-(3.21): ln W(C) = -K A(C) + O(P(C)) and its lattice-unit rewrite"
        .reconstructedStep,
       originalPaper 2313
        "retain equation (4.3): W(S) = exp[-(A + B S + C S^2)]"
        .reconstructedStep,
       originalPaper 2314
        "retain equation (4.4): C = a^2 K"
        .reconstructedStep],
    paperClaim .potentialBridge .linearPotentialBridge .intermediate
      [originalPaper 2312
        "equation (3.20) identifies large-loop area decay with the asymptotic linear static potential"
        .reconstructedStep],
    paperClaim .confinementBridge .confinementBridge .intermediate
      [originalPaper 2308
        "the string tension is defined as the coefficient of the confining asymptotic linear potential"],
    paperClaim .confinementResult .regulatedConfinementResult
      .mainConclusion
      [originalPaper 2314
        "the fitted loop data retain the displayed area-law and fit formulas, yield a finite-cutoff string tension, and support the observed onset of the confinement mechanism"],

    paperClaim .reliabilitySetup .numericalReliabilitySetup .setupPremise
      [originalPaper 2312
        "ordered and random initial configurations and several lattice sizes are simulated independently"],
    paperClaim .reliabilityCalculation .numericalReliabilityCalculation
      .intermediate
      [originalPaper 2312
        "figures 1-3 compare convergence and finite-size dependence"
        .reconstructedStep],
    paperClaim .reliabilityResult .reliableLoopData .evidence
      [originalPaper 2312
        "agreement of independent starts and stabilization of loops up to side five support use of the selected data"],

    paperClaim .comparisonSetup .scalingComparisonSetup .setupPremise
      [originalPaper 2312
        "the continuum prescription holds physical string tension fixed while reducing lattice spacing"],
    paperClaim .comparisonCalculation .scalingComparisonCalculation
      .intermediate
      [originalPaper 2314
        "figure 6 compares the extracted string tension with strong-coupling and asymptotic-freedom behavior"
        .reconstructedStep],
    paperClaim .evidenceBridge .coexistenceEvidenceBridge .intermediate
      [originalPaper 2309
        "agreement with perturbative scaling in a confinement-based renormalization scheme is interpreted as evidence for coexistence"
        .reconstructedStep],
    paperClaim .coexistenceResult .coexistenceEvidence .evidence
      [originalPaper 2308
        "the abstract says the result supports coexistence of confinement and asymptotic freedom",
       originalPaper 2314
        "the discussion calls the result strongly suggestive rather than a proof"],

    paperClaim .scopeAssessment .scopeAssessment .setupPremise
      [originalPaper 2314
        "above beta 2.5 the area term is too subdominant for accurate extraction and each temperature is treated independently"],
    paperClaim .qualifiedConclusion .qualifiedConclusion .mainConclusion
      [originalPaper 2314
        "no finite-beta transition is observed, while continuum confinement and coexistence remain evidential conclusions"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateLatticeSetup, premises := [],
      conclusion := .latticeSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyGaugeCalculation, premises := [],
      conclusion := .gaugeCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveGaugeResult,
      premises := [.latticeSetup, .gaugeCalculation],
      conclusion := .gaugeResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateHeatBathSetup, premises := [],
      conclusion := .heatBathSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyHeatBathCalculation, premises := [],
      conclusion := .heatBathCalculation, inference := .computation,
      justification := .importedResult },
    { id := .deriveEquilibriumResult,
      premises := [.gaugeResult, .heatBathSetup, .heatBathCalculation],
      conclusion := .equilibriumResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateScalingSetup, premises := [],
      conclusion := .scalingSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyScalingCalculation, premises := [],
      conclusion := .scalingCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveScalingPrediction,
      premises := [.scalingSetup, .scalingCalculation],
      conclusion := .scalingPrediction, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateReliabilitySetup, premises := [],
      conclusion := .reliabilitySetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyReliabilityCalculation, premises := [],
      conclusion := .reliabilityCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveReliabilityResult,
      premises := [.equilibriumResult, .reliabilitySetup,
        .reliabilityCalculation],
      conclusion := .reliabilityResult, inference := .evidentialSupport,
      justification := .controlledApproximation },

    { id := .stateLoopSetup, premises := [],
      conclusion := .loopSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyLoopCalculation, premises := [],
      conclusion := .loopCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .supplyPotentialBridge, premises := [],
      conclusion := .potentialBridge, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .supplyConfinementBridge, premises := [],
      conclusion := .confinementBridge, inference := .logicalComposition,
      justification := .physicalPrinciple },
    { id := .deriveConfinementResult,
      premises := [.reliabilityResult, .loopSetup, .loopCalculation,
        .potentialBridge, .confinementBridge],
      conclusion := .confinementResult,
      inference := .logicalComposition,
      justification := .controlledApproximation },

    { id := .stateComparisonSetup, premises := [],
      conclusion := .comparisonSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyComparisonCalculation, premises := [],
      conclusion := .comparisonCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .supplyEvidenceBridge, premises := [],
      conclusion := .evidenceBridge, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveCoexistenceResult,
      premises := [.scalingPrediction, .confinementResult,
        .comparisonSetup, .comparisonCalculation, .evidenceBridge],
      conclusion := .coexistenceResult, inference := .evidentialSupport,
      justification := .interpretiveInference },

    { id := .stateScopeAssessment, premises := [],
      conclusion := .scopeAssessment, inference := .introduce,
      justification := .openObligation },
    { id := .retainQualifiedConclusion,
      premises := [.scopeAssessment, .coexistenceResult],
      conclusion := .qualifiedConclusion, inference := .obstruction,
      justification := .openObligation }
  ]

def stepSources : StepId → List SourceRef
  | .stateLatticeSetup =>
      [originalPaper 2309 "select the regulated SU(2) lattice model"
        .reconstructedStep]
  | .supplyGaugeCalculation =>
      [originalPaper 2309
        "apply equations (2.1)-(2.7) to the action, invariant measure, and closed Wilson-loop observables"
        .reconstructedStep]
  | .deriveGaugeResult =>
      [originalPaper 2309
        "retain exact finite-cutoff gauge invariance without gauge fixing"
        .reconstructedStep]
  | .stateHeatBathSetup =>
      [originalPaper 2309
        "define successive entire-group heat-bath updates and state detailed balance and target-space access"
        .reconstructedStep]
  | .supplyHeatBathCalculation =>
      [originalPaper 2309
        "use full-support single-link replacement and balance to obtain eventual convergence, retaining a separate bridge from convergence to equilibrium simulation"
        .reconstructedStep]
  | .deriveEquilibriumResult =>
      [originalPaper 2309
        "compose repeated-update convergence with its explicit equilibrium interpretation"
        .reconstructedStep]
  | .stateScalingSetup =>
      [originalPaper 2311 "state the continuum and fixed-point assumptions"
        .reconstructedStep]
  | .supplyScalingCalculation =>
      [originalPaper 2311 "integrate equations (3.10)-(3.17)"
        .reconstructedStep]
  | .deriveScalingPrediction =>
      [originalPaper 2311 "obtain logarithmic bare-coupling scaling"
        .reconstructedStep]
  | .stateLoopSetup =>
      [originalPaper 2311
        "select the Wilson-loop string-tension test of equations (3.20)-(3.21)"
        .reconstructedStep]
  | .supplyLoopCalculation =>
      [originalPaper 2313
        "fit the measured square loops with equation (4.3)"
        .reconstructedStep,
       originalPaper 2314
        "identify the fitted area coefficient by equation (4.4)"
        .reconstructedStep]
  | .supplyPotentialBridge =>
      [originalPaper 2312 "interpret equation (3.20)"
        .reconstructedStep]
  | .supplyConfinementBridge =>
      [originalPaper 2308 "identify positive string tension with confinement"
        .reconstructedStep]
  | .deriveConfinementResult =>
      [originalPaper 2314
        "extract the finite-cutoff confinement result with retained equations (3.20)-(3.21), (4.3), and (4.4)"
        .reconstructedStep]
  | .stateReliabilitySetup =>
      [originalPaper 2312 "compare starts and lattice sizes"
        .reconstructedStep]
  | .supplyReliabilityCalculation =>
      [originalPaper 2312 "analyze figures 1-3"
        .reconstructedStep]
  | .deriveReliabilityResult =>
      [originalPaper 2312 "accept stabilized loops for fitting"
        .reconstructedStep]
  | .stateComparisonSetup =>
      [originalPaper 2312 "hold string tension fixed while reducing cutoff"
        .reconstructedStep]
  | .supplyComparisonCalculation =>
      [originalPaper 2314 "compare figure 6 with both limiting laws"
        .reconstructedStep]
  | .supplyEvidenceBridge =>
      [originalPaper 2309 "interpret agreement within the confinement scheme"
        .reconstructedStep]
  | .deriveCoexistenceResult =>
      [originalPaper 2314 "state the strongly suggestive coexistence result"
        .reconstructedStep]
  | .stateScopeAssessment =>
      [originalPaper 2314 "record the fit and finite-cutoff limitations"
        .reconstructedStep]
  | .retainQualifiedConclusion =>
      [originalPaper 2314 "retain evidence rather than proof"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def latticeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .regulatedGaugeConstruction,
    kind := .exactRegulatedConstruction,
    dependsOn := [],
    steps := [.stateLatticeSetup, .supplyGaugeCalculation,
      .deriveGaugeResult],
    outputs := [.gaugeResult] }

def heatBathRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .heatBathEquilibrium,
    kind := .equilibriumSampling,
    dependsOn := [.regulatedGaugeConstruction],
    steps := [.stateHeatBathSetup, .supplyHeatBathCalculation,
      .deriveEquilibriumResult],
    outputs := [.equilibriumResult] }

def scalingRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .perturbativeScaling,
    kind := .conditionalPerturbativePrediction,
    dependsOn := [],
    steps := [.stateScalingSetup, .supplyScalingCalculation,
      .deriveScalingPrediction],
    outputs := [.scalingPrediction] }

def reliabilityRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .numericalReliability,
    kind := .numericalCrossCheck,
    dependsOn := [.heatBathEquilibrium],
    steps := [.stateReliabilitySetup, .supplyReliabilityCalculation,
      .deriveReliabilityResult],
    outputs := [.reliabilityResult] }

def confinementRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .loopAreaConfinement,
    kind := .fittedLoopConfinement,
    dependsOn := [.numericalReliability],
    steps := [.stateLoopSetup, .supplyLoopCalculation,
      .supplyPotentialBridge, .supplyConfinementBridge,
      .deriveConfinementResult],
    outputs := [.confinementResult] }

def coexistenceRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .coexistenceEvidence,
    kind := .qualifiedPhysicalEvidence,
    dependsOn := [.perturbativeScaling, .loopAreaConfinement],
    steps := [.stateComparisonSetup, .supplyComparisonCalculation,
      .supplyEvidenceBridge, .deriveCoexistenceResult],
    outputs := [.coexistenceResult] }

def scopeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scope,
    kind := .continuumAndFitLimitation,
    dependsOn := [.coexistenceEvidence],
    steps := [.stateScopeAssessment, .retainQualifiedConclusion],
    outputs := [.qualifiedConclusion] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [latticeRoute, heatBathRoute, scalingRoute, reliabilityRoute,
    confinementRoute, coexistenceRoute, scopeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Creutz's 1980 SU(2) lattice Monte Carlo argument"
    sources :=
      [originalPaper 2308 "complete original article, pp. 2308-2315"]
    claims := claims
    steps := steps
    mainConclusion := .qualifiedConclusion }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by rfl

theorem argument_auditable : argument.auditable = true := by rfl

theorem routes_wellFormed : routedArgument.wellFormed = true := by rfl

theorem routes_have_exact_predecessor_graph :
    latticeRoute.dependsOn = [] ∧
      heatBathRoute.dependsOn = [.regulatedGaugeConstruction] ∧
      scalingRoute.dependsOn = [] ∧
      reliabilityRoute.dependsOn = [.heatBathEquilibrium] ∧
      confinementRoute.dependsOn = [.numericalReliability] ∧
      coexistenceRoute.dependsOn =
        [.perturbativeScaling, .loopAreaConfinement] ∧
      scopeRoute.dependsOn = [.coexistenceEvidence] := by
  decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds latticeRoute = [] ∧
      routedArgument.routeDependencyIds heatBathRoute =
        [.regulatedGaugeConstruction] ∧
      routedArgument.routeDependencyIds scalingRoute = [] ∧
      routedArgument.routeDependencyIds reliabilityRoute =
        [.heatBathEquilibrium, .regulatedGaugeConstruction] ∧
      routedArgument.routeDependencyIds confinementRoute =
        [.numericalReliability, .heatBathEquilibrium,
          .regulatedGaugeConstruction] ∧
      routedArgument.routeDependencyIds coexistenceRoute =
        [.perturbativeScaling, .loopAreaConfinement,
          .numericalReliability, .heatBathEquilibrium,
          .regulatedGaugeConstruction] ∧
      routedArgument.routeDependencyIds scopeRoute =
        [.coexistenceEvidence, .perturbativeScaling,
          .loopAreaConfinement, .numericalReliability,
          .heatBathEquilibrium, .regulatedGaugeConstruction] := by
  native_decide

theorem routes_expose_only_terminal_outputs :
    latticeRoute.outputs = [.gaugeResult] ∧
      heatBathRoute.outputs = [.equilibriumResult] ∧
      scalingRoute.outputs = [.scalingPrediction] ∧
      reliabilityRoute.outputs = [.reliabilityResult] ∧
      confinementRoute.outputs = [.confinementResult] ∧
      coexistenceRoute.outputs = [.coexistenceResult] ∧
      scopeRoute.outputs = [.qualifiedConclusion] := by
  native_decide

theorem local_setups_are_independent_hypotheses :
    argument.stepRule? .stateLatticeSetup =
        some ([], .latticeSetup) ∧
      argument.stepRule? .stateHeatBathSetup =
        some ([], .heatBathSetup) ∧
      argument.stepRule? .stateScalingSetup =
        some ([], .scalingSetup) ∧
      argument.stepRule? .stateReliabilitySetup =
        some ([], .reliabilitySetup) ∧
      argument.stepRule? .stateLoopSetup =
        some ([], .loopSetup) ∧
      argument.stepRule? .stateComparisonSetup =
        some ([], .comparisonSetup) ∧
      argument.stepRule? .stateScopeAssessment =
        some ([], .scopeAssessment) := by
  decide

theorem calculation_and_bridge_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyGaugeCalculation =
        some ([], .gaugeCalculation) ∧
      argument.stepRule? .supplyHeatBathCalculation =
        some ([], .heatBathCalculation) ∧
      argument.stepRule? .supplyScalingCalculation =
        some ([], .scalingCalculation) ∧
      argument.stepRule? .supplyReliabilityCalculation =
        some ([], .reliabilityCalculation) ∧
      argument.stepRule? .supplyLoopCalculation =
        some ([], .loopCalculation) ∧
      argument.stepRule? .supplyPotentialBridge =
        some ([], .potentialBridge) ∧
      argument.stepRule? .supplyConfinementBridge =
        some ([], .confinementBridge) ∧
      argument.stepRule? .supplyComparisonCalculation =
        some ([], .comparisonCalculation) ∧
      argument.stepRule? .supplyEvidenceBridge =
        some ([], .evidenceBridge) := by
  decide

theorem result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveGaugeResult =
        some ([.latticeSetup, .gaugeCalculation], .gaugeResult) ∧
      argument.stepRule? .deriveEquilibriumResult =
        some ([.gaugeResult, .heatBathSetup, .heatBathCalculation],
          .equilibriumResult) ∧
      argument.stepRule? .deriveScalingPrediction =
        some ([.scalingSetup, .scalingCalculation],
          .scalingPrediction) ∧
      argument.stepRule? .deriveReliabilityResult =
        some ([.equilibriumResult, .reliabilitySetup,
          .reliabilityCalculation], .reliabilityResult) ∧
      argument.stepRule? .deriveConfinementResult =
        some ([.reliabilityResult, .loopSetup, .loopCalculation,
          .potentialBridge, .confinementBridge], .confinementResult) ∧
      argument.stepRule? .deriveCoexistenceResult =
        some ([.scalingPrediction, .confinementResult,
          .comparisonSetup, .comparisonCalculation, .evidenceBridge],
          .coexistenceResult) ∧
      argument.stepRule? .retainQualifiedConclusion =
        some ([.scopeAssessment, .coexistenceResult],
          .qualifiedConclusion) := by
  decide

theorem result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveGaugeResult =
        some ([.latticeSetup, .gaugeCalculation], .gaugeResult) ∧
      argument.stepRule? .deriveEquilibriumResult =
        some ([.gaugeResult, .heatBathSetup, .heatBathCalculation],
          .equilibriumResult) ∧
      argument.stepRule? .deriveScalingPrediction =
        some ([.scalingSetup, .scalingCalculation],
          .scalingPrediction) ∧
      argument.stepRule? .deriveReliabilityResult =
        some ([.equilibriumResult, .reliabilitySetup,
          .reliabilityCalculation], .reliabilityResult) ∧
      argument.stepRule? .deriveConfinementResult =
        some ([.reliabilityResult, .loopSetup, .loopCalculation,
          .potentialBridge, .confinementBridge], .confinementResult) ∧
      argument.stepRule? .deriveCoexistenceResult =
        some ([.scalingPrediction, .confinementResult,
          .comparisonSetup, .comparisonCalculation, .evidenceBridge],
          .coexistenceResult) ∧
      argument.stepRule? .retainQualifiedConclusion =
        some ([.scopeAssessment, .coexistenceResult],
          .qualifiedConclusion) := by
  decide

theorem confinement_result_retains_controlled_numerical_status :
    argument.ClaimReliesOnJustification
      .confinementResult .controlledApproximation := by decide

theorem coexistence_result_retains_interpretive_status :
    argument.ClaimReliesOnJustification
      .coexistenceResult .interpretiveInference := by decide

theorem coexistence_result_retains_controlled_numerical_input :
    argument.ClaimReliesOnJustification
      .coexistenceResult .controlledApproximation := by decide

theorem dependent_setups_are_local_to_their_routes :
    argument.stepRule? .stateHeatBathSetup =
        some ([], .heatBathSetup) /\
      argument.stepRule? .stateReliabilitySetup =
        some ([], .reliabilitySetup) /\
      argument.stepRule? .stateComparisonSetup =
        some ([], .comparisonSetup) := by
  decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .equilibriumResult .deriveGaugeResult /\
      argument.ClaimReliesOnStep
        .reliabilityResult .deriveEquilibriumResult /\
      argument.ClaimReliesOnStep
        .confinementResult .deriveReliabilityResult /\
      argument.ClaimReliesOnStep
        .coexistenceResult .deriveScalingPrediction /\
      argument.ClaimReliesOnStep
        .coexistenceResult .deriveConfinementResult /\
      argument.ClaimReliesOnStep
        .qualifiedConclusion .deriveCoexistenceResult := by
  decide

theorem qualified_conclusion_retains_open_obligation :
    argument.ClaimReliesOnJustification
      .qualifiedConclusion .openObligation := by decide

end PhysicsLogic.Papers.Creutz1980
