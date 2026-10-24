import PhysicsLogic.Logic.Route

/-!
# Bedaque-Hammer-van Kolck 1998 Source Map

This module records provenance and route order in the original paper. The
semantic formalization remains in
`PhysicsLogic.Papers.BedaqueHammerVanKolck1998`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.BedaqueHammerVanKolck1998

open PhysicsLogic.Logic

inductive Atom where
  | largeLengthSetup
  | resummationCalculation
  | establishedResummation
  | threeBodyEquationCalculation
  | asymptoticCutoffCalculation
  | cutoffObstruction
  | sharedPairwiseInputInsufficiency
  | runningCountertermCalculation
  | equationHRunningFormula
  | establishedRunningCounterterm
  | cutoffCancellationCalculation
  | cutoffIndependentPredictions
  | sharedRenormalizedPrediction
  | datumFixesRunningParameterAndScale
  | oneDatumPredictionCalculation
  | numericalRunningCheck
  | predictiveResult
  | boundStateCalculation
  | boundStateResult
  | heliumInput
  | fermionicEquationSimilarity
  | scopeInterpretation
  | tritonEstimate
deriving DecidableEq, Repr

inductive ClaimId where
  | largeLengthSetup
  | resummationCalculation
  | resummationResult
  | threeBodyEquation
  | asymptoticCalculation
  | cutoffObstruction
  | sharedPairwiseInsufficiency
  | runningCalculation
  | runningFormula
  | runningCounterterm
  | cancellationCalculation
  | cutoffIndependentResult
  | sharedRenormalization
  | fittedDatum
  | predictionCalculation
  | numericalCheck
  | predictiveResult
  | boundCalculation
  | boundResult
  | heliumInput
  | fermionicSimilarity
  | scopeInterpretation
  | tritonEstimate
deriving DecidableEq, Repr

inductive StepId where
  | stateLargeLengthSetup
  | supplyResummationCalculation
  | deriveResummation
  | supplyThreeBodyEquation
  | supplyAsymptoticCalculation
  | deriveCutoffObstruction
  | realizeSharedPairwiseInsufficiency
  | supplyRunningCalculation
  | deriveEquationHRunningFormula
  | deriveRunningCounterterm
  | supplyCancellationCalculation
  | deriveCutoffIndependentPredictions
  | realizeSharedRenormalization
  | fitThreeBodyDatum
  | supplyPredictionCalculation
  | supplyNumericalCheck
  | derivePredictiveResult
  | supplyBoundCalculation
  | deriveBoundResult
  | stateHeliumInput
  | stateFermionicSimilarity
  | stateScopeInterpretation
  | inferTritonEstimate
deriving DecidableEq, Repr

inductive RouteId where
  | largeLengthResummation
  | cutoffObstruction
  | runningRenormalization
  | oneDatumPrediction
  | boundStateScope
deriving DecidableEq, Repr

inductive RouteKind where
  | nonperturbativeTwoBodyResummation
  | resummedThreeBodyCutoffObstruction
  | runningCountertermCancellation
  | oneInputPredictiveConsequence
  | qualifiedBoundStateExtension
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "P. F. Bedaque, H.-W. Hammer, and U. van Kolck, Renormalization of the Three-Body System with Short-Range Interactions, arXiv:nucl-th/9809025v2 (1998)"
    locator := locator ++ ": " ++ description
    relation := relation }

def arxivPage
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper ("arXiv v2 p. " ++ toString page) description relation

def pageRange
    (pages description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper ("arXiv v2 " ++ pages) description relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .largeLengthSetup .largeLengthSetup .setupPremise
      [arxivPage 1
        "short-range system with momentum below the inverse range and an anomalously large two-body scattering length"],
    paperClaim .resummationCalculation .resummationCalculation
      .intermediate
      [pageRange "pp. 1-2, eqs. (1)-(3)"
        "all-order dressing gives the regulated square-root propagator; its lower-side on-shell limit and external-line normalization remain separate"
        .reconstructedStep],
    paperClaim .resummationResult .establishedResummation
      .mainConclusion
      [arxivPage 2
        "the normalized leading resummed two-body amplitude is 1/(-1/a2 - i k), the scattering-length term of effective-range theory"],

    paperClaim .threeBodyEquation .threeBodyEquationCalculation
      .intermediate
      [pageRange "pp. 2-3, eqs. (4)-(5)"
        "sum all leading particle-bound-state diagrams through the integral equation"
        .reconstructedStep],
    paperClaim .asymptoticCalculation .asymptoticCutoffCalculation
      .intermediate
      [pageRange "pp. 2-3, eqs. (6)-(8) and Fig. 2"
        "in 1/a2 << p << Lambda with on-shell k ~ 1/a2, distinguish lambda = 1 bosons from the protected lambda = -1/2 quartet; derive lambda_c = 3sqrt(3)/(4pi) ~= 0.4135 and the characteristic equation 1 - (8lambda/sqrt(3))sin(pi*s/6)/(s*cos(pi*s/2)) = 0; retain its exact s = +/-i*s0 roots separately from reported s0 ~= 1.0064 and the undetermined phase"
        .reconstructedStep],
    paperClaim .cutoffObstruction .cutoffObstruction .mainConclusion
      [arxivPage 3
        "the lambda = 1 bosonic resummed amplitude has a nonunique infinite-cutoff solution and cutoff-sensitive scattering length although each leading diagram is UV finite; finite-loop perturbation misses the effect and the lambda = -1/2 quartet does not require this leading force"],
    paperClaim .sharedPairwiseInsufficiency
      .sharedPairwiseInputInsufficiency .mainConclusion
      [arxivPage 3
        "the pairwise-resummed two-body input leaves the three-body amplitude nonunique and cutoff sensitive"
        .reconstructedStep],

    paperClaim .runningCalculation .runningCountertermCalculation
      .intermediate
      [pageRange "pp. 3-4, eqs. (9)-(12)"
        "promote one three-body force to leading order, lock the asymptotic phase to Lambda-star, compare two cutoff solutions, and compute its cutoff running"
        .reconstructedStep],
    paperClaim .runningFormula .equationHRunningFormula
      .intermediate
      [arxivPage 4
        "equation (12) gives H(Lambda) = -sin(s0*log(Lambda/Lambda_star)-arctan(1/s0))/sin(s0*log(Lambda/Lambda_star)+arctan(1/s0)); away from poles, H(Lambda*exp(pi/s0)) = H(Lambda) is a formal consequence, not an additional displayed source equation"],
    paperClaim .runningCounterterm .establishedRunningCounterterm
      .mainConclusion
      [arxivPage 4
        "the one-parameter three-body force changes the intermediate asymptotic phase, locks it to Lambda-star across cutoffs, makes low-momentum two-cutoff solutions agree only up to O(p/Lambda), and varies nontrivially between discrete repetitions; poles remain excluded"],
    paperClaim .cancellationCalculation .cutoffCancellationCalculation
      .intermediate
      [pageRange "pp. 3-4, eqs. (10)-(12)"
        "use the phase-locked two-cutoff agreement to make selected predictions agree across cutoffs for momenta well below the cutoff"
        .reconstructedStep],
    paperClaim .cutoffIndependentResult .cutoffIndependentPredictions
      .mainConclusion
      [arxivPage 4
        "the low-momentum on-shell amplitude is cutoff independent up to suppressed cutoff corrections"],
    paperClaim .sharedRenormalization .sharedRenormalizedPrediction
      .mainConclusion
      [arxivPage 4
        "running short-distance parameters coexist with invariant selected low-energy predictions represented as amplitudes up to suppressed cutoff corrections"],

    paperClaim .fittedDatum .datumFixesRunningParameterAndScale .setupPremise
      [arxivPage 4
        "fix Lambda-star from one independent atom-dimer datum, choosing fitted a3 = 1.56 a2 for the displayed numerical comparison"],
    paperClaim .predictionCalculation .oneDatumPredictionCalculation
      .intermediate
      [pageRange "pp. 4-5 and Fig. 4"
        "after fitting a3 = 1.56 a2, leave the energy-dependence observable outside that calibration, require no second three-body datum, and calculate cutoff-insensitive energy dependence plus the distinct predicted effective range r3 = 0.57 a2"
        .reconstructedStep],
    paperClaim .numericalCheck .numericalRunningCheck .evidence
      [arxivPage 4
        "numerical running-force values and phase shifts agree with the analytic running argument"],
    paperClaim .predictiveResult .predictiveResult .mainConclusion
      [arxivPage 4
        "the one fitted atom-dimer datum a3 = 1.56 a2 fixes the running parameter while low-energy energy dependence and r3 = 0.57 a2 remain distinct predictions without another three-body datum"],

    paperClaim .boundCalculation .boundStateCalculation .intermediate
      [arxivPage 5
        "apply the same running interaction to the homogeneous bound-state equation and calculate B3 = 1.5/(M*a2^2)"
        .reconstructedStep],
    paperClaim .boundResult .boundStateResult .mainConclusion
      [arxivPage 5
        "B3 = 1.5/(M*a2^2) is cutoff independent within its declared accuracy, but only the shallowest calculated bound state is unequivocally within EFT scope"],
    paperClaim .heliumInput .heliumInput .evidence
      [arxivPage 5
        "the helium application uses independently rounded a2 = 124.7 A, a3 = 195 A, r3 = 71 A, and trimer excitation B3 = 1.2 mK; a3 - 1.56*a2 = 0.468 A and 0.57*a2 - r3 = 0.079 A are nonzero rounded-data residuals"],
    paperClaim .fermionicSimilarity .fermionicEquationSimilarity
      .setupPremise
      [arxivPage 5
        "the nucleon spin-1/2 doublet requires two coupled fermionic integral equations with properties analogous to the single bosonic equation, whereas the spin-3/2 quartet has lambda = -1/2"],
    paperClaim .scopeInterpretation .scopeInterpretation .interpretation
      [arxivPage 5
        "use the analogous two coupled spin-1/2 three-fermion equations and the qualified shallow bound-state result to motivate, but not directly derive, a triton estimate"],
    paperClaim .tritonEstimate .tritonEstimate .interpretation
      [arxivPage 5
        "the triton binding-energy application is only a reasonable estimate from analogous fermionic equations, not a direct bosonic calculation or an established controlled prediction"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateLargeLengthSetup, premises := [],
      conclusion := .largeLengthSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyResummationCalculation,
      premises := [],
      conclusion := .resummationCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveResummation,
      premises := [.largeLengthSetup, .resummationCalculation],
      conclusion := .resummationResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyThreeBodyEquation,
      premises := [],
      conclusion := .threeBodyEquation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyAsymptoticCalculation,
      premises := [],
      conclusion := .asymptoticCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveCutoffObstruction,
      premises := [.resummationResult, .threeBodyEquation,
        .asymptoticCalculation],
      conclusion := .cutoffObstruction,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .realizeSharedPairwiseInsufficiency,
      premises := [.cutoffObstruction],
      conclusion := .sharedPairwiseInsufficiency,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyRunningCalculation,
      premises := [],
      conclusion := .runningCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveEquationHRunningFormula,
      premises := [.cutoffObstruction, .runningCalculation],
      conclusion := .runningFormula, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveRunningCounterterm,
      premises := [.cutoffObstruction, .runningCalculation,
        .runningFormula],
      conclusion := .runningCounterterm,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyCancellationCalculation,
      premises := [],
      conclusion := .cancellationCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveCutoffIndependentPredictions,
      premises := [.runningCounterterm, .cancellationCalculation],
      conclusion := .cutoffIndependentResult,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .realizeSharedRenormalization,
      premises := [.cutoffIndependentResult],
      conclusion := .sharedRenormalization,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .fitThreeBodyDatum,
      premises := [],
      conclusion := .fittedDatum, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyPredictionCalculation,
      premises := [],
      conclusion := .predictionCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyNumericalCheck,
      premises := [],
      conclusion := .numericalCheck,
      inference := .evidentialSupport,
      justification := .paperDerivation },
    { id := .derivePredictiveResult,
      premises := [.cutoffIndependentResult, .fittedDatum,
        .predictionCalculation, .numericalCheck],
      conclusion := .predictiveResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyBoundCalculation,
      premises := [],
      conclusion := .boundCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveBoundResult,
      premises := [.cutoffIndependentResult, .boundCalculation],
      conclusion := .boundResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateHeliumInput, premises := [],
      conclusion := .heliumInput, inference := .evidentialSupport,
      justification := .importedResult },
    { id := .stateFermionicSimilarity, premises := [],
      conclusion := .fermionicSimilarity, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateScopeInterpretation,
      premises := [],
      conclusion := .scopeInterpretation, inference := .interpretation,
      justification := .interpretiveInference },
    { id := .inferTritonEstimate,
      premises := [.boundResult, .fermionicSimilarity,
        .scopeInterpretation],
      conclusion := .tritonEstimate, inference := .interpretation,
      justification := .interpretiveInference }
  ]

def stepSources : StepId → List SourceRef
  | .stateLargeLengthSetup =>
      [arxivPage 1 "state the scale hierarchy and large scattering length"]
  | .supplyResummationCalculation =>
      [pageRange "pp. 1-2" "perform the two-body all-order resummation"]
  | .deriveResummation =>
      [arxivPage 2 "identify the effective-range amplitude"]
  | .supplyThreeBodyEquation =>
      [arxivPage 2 "write equations (4)-(5)"]
  | .supplyAsymptoticCalculation =>
      [pageRange "pp. 2-3" "derive equations (6)-(8) and compare Fig. 2"]
  | .deriveCutoffObstruction =>
      [arxivPage 3 "state the nonperturbative cutoff puzzle"]
  | .realizeSharedPairwiseInsufficiency =>
      [arxivPage 3
        "identify the pairwise-only cutoff obstruction as insufficiency of the calibrated two-body input"
        .reconstructedStep]
  | .supplyRunningCalculation =>
      [pageRange "pp. 3-4"
        "derive equations (9)-(12) through Lambda-star phase locking and a two-cutoff comparison"]
  | .deriveEquationHRunningFormula =>
      [arxivPage 4
        "project the explicit equation-(12) sine-ratio running law from the checked calculation"
        .reconstructedStep]
  | .deriveRunningCounterterm =>
      [arxivPage 4 "identify the leading running three-body force"]
  | .supplyCancellationCalculation =>
      [arxivPage 4
        "carry the phase-locked two-cutoff solution agreement into low-momentum prediction matching"]
  | .deriveCutoffIndependentPredictions =>
      [arxivPage 4 "establish low-momentum cutoff independence"]
  | .realizeSharedRenormalization =>
      [arxivPage 4 "separate running interaction from invariant predictions"]
  | .fitThreeBodyDatum =>
      [arxivPage 4 "fix Lambda-star from one datum"]
  | .supplyPredictionCalculation =>
      [pageRange "pp. 4-5"
        "separate the fitted three-body datum from the unfitted energy dependence and calculate the latter without a second three-body datum"]
  | .supplyNumericalCheck =>
      [arxivPage 4 "compare analytic and numerical running"]
  | .derivePredictiveResult =>
      [arxivPage 4
        "state that one fitted datum leaves a distinct calculated energy-dependence prediction"]
  | .supplyBoundCalculation =>
      [arxivPage 5 "solve the homogeneous bound-state equation"]
  | .deriveBoundResult =>
      [arxivPage 5 "retain only the shallow state inside controlled scope"]
  | .stateHeliumInput =>
      [arxivPage 5 "record the helium phenomenological input"]
  | .stateFermionicSimilarity =>
      [arxivPage 5 "record the similar three-fermion integral equations"]
  | .stateScopeInterpretation =>
      [arxivPage 5 "retain the qualified fermionic bound-state extension"]
  | .inferTritonEstimate =>
      [arxivPage 5 "state the qualified triton estimate"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def resummationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .largeLengthResummation,
    kind := .nonperturbativeTwoBodyResummation,
    dependsOn := [],
    steps := [.stateLargeLengthSetup, .supplyResummationCalculation,
      .deriveResummation],
    outputs := [.resummationResult] }

def obstructionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .cutoffObstruction,
    kind := .resummedThreeBodyCutoffObstruction,
    dependsOn := [.largeLengthResummation],
    steps := [.supplyThreeBodyEquation, .supplyAsymptoticCalculation,
      .deriveCutoffObstruction, .realizeSharedPairwiseInsufficiency],
    outputs := [.cutoffObstruction, .sharedPairwiseInsufficiency] }

def renormalizationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .runningRenormalization,
    kind := .runningCountertermCancellation,
    dependsOn := [.cutoffObstruction],
    steps := [.supplyRunningCalculation, .deriveEquationHRunningFormula,
      .deriveRunningCounterterm,
      .supplyCancellationCalculation,
      .deriveCutoffIndependentPredictions,
      .realizeSharedRenormalization],
    outputs := [.runningFormula, .runningCounterterm, .cutoffIndependentResult,
      .sharedRenormalization] }

def predictionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .oneDatumPrediction,
    kind := .oneInputPredictiveConsequence,
    dependsOn := [.runningRenormalization],
    steps := [.fitThreeBodyDatum, .supplyPredictionCalculation,
      .supplyNumericalCheck, .derivePredictiveResult],
    outputs := [.predictiveResult] }

def boundStateRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .boundStateScope,
    kind := .qualifiedBoundStateExtension,
    dependsOn := [.runningRenormalization],
    steps := [.supplyBoundCalculation, .deriveBoundResult,
      .stateHeliumInput, .stateFermionicSimilarity,
      .stateScopeInterpretation,
      .inferTritonEstimate],
    outputs := [.boundResult, .tritonEstimate] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [resummationRoute, obstructionRoute, renormalizationRoute,
    predictionRoute, boundStateRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title :=
      "Bedaque-Hammer-van Kolck three-body renormalization (1998)"
    sources :=
      [originalPaper "complete arXiv v2 paper, pp. 1-5"
        "all formalized routes"]
    claims := claims
    steps := steps
    mainConclusion := .cutoffIndependentResult }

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
    resummationRoute.dependsOn = [] ∧
      obstructionRoute.dependsOn = [.largeLengthResummation] ∧
      renormalizationRoute.dependsOn = [.cutoffObstruction] ∧
      predictionRoute.dependsOn = [.runningRenormalization] ∧
      boundStateRoute.dependsOn = [.runningRenormalization] := by
  native_decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds resummationRoute = [] ∧
      routedArgument.routeDependencyIds obstructionRoute =
        [.largeLengthResummation] ∧
      routedArgument.routeDependencyIds renormalizationRoute =
        [.cutoffObstruction, .largeLengthResummation] ∧
      routedArgument.routeDependencyIds predictionRoute =
        [.runningRenormalization, .cutoffObstruction,
          .largeLengthResummation] ∧
      routedArgument.routeDependencyIds boundStateRoute =
        [.runningRenormalization, .cutoffObstruction,
          .largeLengthResummation] := by
  native_decide

theorem routes_expose_only_terminal_outputs :
    resummationRoute.outputs = [.resummationResult] ∧
      obstructionRoute.outputs =
        [.cutoffObstruction, .sharedPairwiseInsufficiency] ∧
      renormalizationRoute.outputs =
        [.runningFormula, .runningCounterterm, .cutoffIndependentResult,
          .sharedRenormalization] ∧
      predictionRoute.outputs = [.predictiveResult] ∧
      boundStateRoute.outputs = [.boundResult, .tritonEstimate] := by
  native_decide

-- These implication-shaped calculations and interpretations are applied by
-- result steps; declaring them is not a consequence of their antecedents.
theorem calculation_and_interpretation_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyResummationCalculation =
        some ([], .resummationCalculation) ∧
      argument.stepRule? .supplyThreeBodyEquation =
        some ([], .threeBodyEquation) ∧
      argument.stepRule? .supplyAsymptoticCalculation =
        some ([], .asymptoticCalculation) ∧
      argument.stepRule? .supplyRunningCalculation =
        some ([], .runningCalculation) ∧
      argument.stepRule? .supplyCancellationCalculation =
        some ([], .cancellationCalculation) ∧
      argument.stepRule? .supplyPredictionCalculation =
        some ([], .predictionCalculation) ∧
      argument.stepRule? .supplyNumericalCheck =
        some ([], .numericalCheck) ∧
      argument.stepRule? .supplyBoundCalculation =
        some ([], .boundCalculation) ∧
      argument.stepRule? .stateScopeInterpretation =
        some ([], .scopeInterpretation) := by
  decide

theorem local_inputs_and_evidence_are_independent_hypotheses :
    argument.stepRule? .stateLargeLengthSetup =
        some ([], .largeLengthSetup) ∧
      argument.stepRule? .fitThreeBodyDatum =
        some ([], .fittedDatum) ∧
      argument.stepRule? .stateHeliumInput =
        some ([], .heliumInput) ∧
      argument.stepRule? .stateFermionicSimilarity =
        some ([], .fermionicSimilarity) := by
  decide

theorem resummation_obstruction_and_renormalization_results_apply_selected_inputs :
    argument.stepRule? .deriveResummation =
        some ([.largeLengthSetup, .resummationCalculation],
          .resummationResult) ∧
      argument.stepRule? .deriveCutoffObstruction =
        some ([.resummationResult, .threeBodyEquation,
          .asymptoticCalculation], .cutoffObstruction) ∧
      argument.stepRule? .realizeSharedPairwiseInsufficiency =
        some ([.cutoffObstruction], .sharedPairwiseInsufficiency) ∧
      argument.stepRule? .deriveEquationHRunningFormula =
        some ([.cutoffObstruction, .runningCalculation],
          .runningFormula) ∧
      argument.stepRule? .deriveRunningCounterterm =
        some ([.cutoffObstruction, .runningCalculation,
          .runningFormula],
          .runningCounterterm) ∧
      argument.stepRule? .deriveCutoffIndependentPredictions =
        some ([.runningCounterterm, .cancellationCalculation],
          .cutoffIndependentResult) ∧
      argument.stepRule? .realizeSharedRenormalization =
        some ([.cutoffIndependentResult], .sharedRenormalization) := by
  decide

theorem prediction_and_bound_scope_results_apply_selected_inputs :
    argument.stepRule? .derivePredictiveResult =
        some ([.cutoffIndependentResult, .fittedDatum,
          .predictionCalculation, .numericalCheck], .predictiveResult) ∧
      argument.stepRule? .deriveBoundResult =
        some ([.cutoffIndependentResult, .boundCalculation],
          .boundResult) ∧
      argument.stepRule? .inferTritonEstimate =
        some ([.boundResult, .fermionicSimilarity,
          .scopeInterpretation],
          .tritonEstimate) := by
  decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.stepRule? .deriveCutoffObstruction =
        some ([.resummationResult, .threeBodyEquation,
          .asymptoticCalculation], .cutoffObstruction) ∧
      argument.stepRule? .deriveEquationHRunningFormula =
        some ([.cutoffObstruction, .runningCalculation],
          .runningFormula) ∧
      argument.stepRule? .deriveRunningCounterterm =
        some ([.cutoffObstruction, .runningCalculation,
          .runningFormula],
          .runningCounterterm) ∧
      argument.stepRule? .derivePredictiveResult =
        some ([.cutoffIndependentResult, .fittedDatum,
          .predictionCalculation, .numericalCheck], .predictiveResult) ∧
      argument.stepRule? .deriveBoundResult =
        some ([.cutoffIndependentResult, .boundCalculation],
          .boundResult) := by
  decide

theorem triton_extension_consumes_qualified_bound_state_output :
    argument.stepRule? .inferTritonEstimate =
      some ([.boundResult, .fermionicSimilarity,
        .scopeInterpretation], .tritonEstimate) := by
  decide

theorem cancellation_retains_controlled_approximation :
    argument.ClaimReliesOnJustification
      .cutoffIndependentResult .controlledApproximation := by
  decide

theorem triton_extension_retains_interpretive_status :
    argument.ClaimReliesOnJustification
      .tritonEstimate .interpretiveInference := by
  decide

end PhysicsLogic.Papers.BedaqueHammerVanKolck1998
