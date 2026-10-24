import PhysicsLogic.Logic.Route

/-!
# Bogner-Furnstahl-Perry 2007 Source Map

Auxiliary provenance, paper order, and route dependencies for the original
author TeX of the nucleon-nucleon similarity-RG paper.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.BognerFurnstahlPerry2007

open PhysicsLogic.Logic

inductive Atom where
  | problemSetup
  | problemAssessment
  | problemResult
  | flowSetup
  | flowCalculation
  | flowResult
  | suppressionSetup
  | suppressionCalculation
  | suppressionResult
  | momentumSuppressionFormulaPackage
  | observableSetup
  | observableCalculation
  | observableResult
  | convergenceSetup
  | convergenceCalculation
  | convergenceResult
  | scopeSetup
  | scopeAssessment
  | scopeResult
  | completeResult
deriving DecidableEq, Repr

inductive ClaimId where
  | problemSetup
  | problemAssessment
  | problemResult
  | flowSetup
  | flowCalculation
  | flowResult
  | suppressionSetup
  | suppressionCalculation
  | suppressionResult
  | suppressionFormula
  | observableSetup
  | observableCalculation
  | observableResult
  | convergenceSetup
  | convergenceCalculation
  | convergenceResult
  | scopeSetup
  | scopeAssessment
  | scopeResult
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateProblemSetup
  | assessNuclearProblem
  | deriveProblemResult
  | stateFlowSetup
  | calculateUnitaryFlow
  | deriveFlowResult
  | stateSuppressionSetup
  | calculateMomentumSuppression
  | deriveSuppressionResult
  | retainMomentumSuppressionFormula
  | stateObservableSetup
  | calculateObservablePreservation
  | deriveObservableResult
  | stateConvergenceSetup
  | calculateConvergenceEvidence
  | deriveConvergenceResult
  | stateScopeSetup
  | assessThreeBodyScope
  | deriveScopeResult
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | nuclearProblem
  | continuousUnitaryFlow
  | momentumSuppression
  | observablePreservation
  | convergenceEvidence
  | threeBodyScope
  | completeAssessment
deriving DecidableEq, Repr

inductive RouteKind where
  | hardInteractionDiagnosis
  | antiHermitianFlowConstruction
  | momentumSpaceDecoupling
  | unitaryObservableInvariance
  | numericalConvergenceEvidence
  | omittedThreeBodyAssessment
  | completePaperSynthesis
deriving DecidableEq, Repr

def originalPaper
    (texLines : String) (pdfPages : String) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "S. K. Bogner, R. J. Furnstahl, and R. J. Perry, Similarity Renormalization Group for Nucleon-Nucleon Interactions, arXiv:nucl-th/0611045v1 (2006), published Physical Review C 75, 061001 (2007)"
    locator :=
      "author TeX lines " ++ texLines ++ "; PDF " ++ pdfPages ++ ": " ++
        description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .problemSetup .problemSetup .setupPremise
      [originalPaper "105-126" "p. 1"
        "select phase-equivalent NN interactions and the nuclear many-body problem"
        .normalizedStatement],
    paperClaim .problemAssessment .problemAssessment .intermediate
      [originalPaper "105-126" "p. 1"
        "trace strong correlations and nonperturbative behavior to short-range repulsion and the tensor force"],
    paperClaim .problemResult .problemResult .mainConclusion
      [originalPaper "105-151" "p. 1"
        "motivate decoupling high- and low-momentum physics"],

    paperClaim .flowSetup .flowSetup .setupPremise
      [originalPaper "158-185" "pp. 1-2"
        "define the actual selected Hamiltonian matrices H_s = U(s) H U†(s) = T_rel + V_s, retain two-sided unitarity, select s as the flow parameter, and define the anti-Hermitian generator from dU(s)/ds"
        .normalizedStatement],
    paperClaim .flowCalculation .flowCalculation .intermediate
      [originalPaper "173-199" "p. 2"
        "use the actual operator derivative dH_s/ds, choose eta = [T_rel,H_s], retain anti-Hermiticity, and calculate both matrix commutators in the double-commutator flow equation"
        .reconstructedStep,
       originalPaper "253-258" "p. 2"
        "retain the source resolution lambda = s^(-1/4) as lambda^4 s = 1 and the induced diagonal bandwidth"
        .normalizedStatement],
    paperClaim .flowResult .flowResult .mainConclusion
      [originalPaper "158-199" "pp. 1-2"
        "obtain a unitary Hamiltonian evolution continuous in the selected flow parameter"],

    paperClaim .suppressionSetup .suppressionSetup .setupPremise
      [originalPaper "229-252" "p. 2"
        "select a partial wave and its relative-momentum matrix elements"],
    paperClaim .suppressionCalculation .suppressionCalculation .intermediate
      [originalPaper "229-266" "p. 2"
        "derive equation (6), retaining its selected partial-wave derivative, kinematic first term, radial integral kernel, and the dominance-qualified far-off-diagonal exponential factor"
        .reconstructedStep],
    paperClaim .suppressionResult .suppressionResult .mainConclusion
      [originalPaper "268-285" "p. 2"
        "numerically display systematic flow toward a band-diagonal potential"],
    paperClaim .suppressionFormula .momentumSuppressionFormulaPackage
      .intermediate
      [originalPaper "229-266" "p. 2"
        "retain printed equation (6) and its dominance-qualified far-off-diagonal exponential as a source formula package"
        .normalizedStatement],

    paperClaim .observableSetup .observableSetup .setupPremise
      [originalPaper "128-143; 287-295" "pp. 1-2"
        "select two-body observables and retain the unitary two-body scope"],
    paperClaim .observableCalculation .observableCalculation .intermediate
      [originalPaper "287-295" "p. 2"
        "compare phase shifts, binding energy, and asymptotic normalizations across flow values"
        .reconstructedStep],
    paperClaim .observableResult .observableResult .mainConclusion
      [originalPaper "287-295" "p. 2"
        "preserve selected observables at all displayed energies up to numerical errors"],

    paperClaim .convergenceSetup .convergenceSetup .setupPremise
      [originalPaper "321-350" "pp. 2-3"
        "select a nonpositive energy, the actual ordered free-resolvent potential operator (E-T_rel)^(-1)V_s, a nonzero Weinberg eigenvector, its repulsive eigenvalue, and fixed oscillator-basis calculations"],
    paperClaim .convergenceCalculation .convergenceCalculation .intermediate
      [originalPaper "321-408" "pp. 2-3"
        "retain the Born geometric series 1 + eta + eta^2 + ..., its strict convergence criterion |eta| < 1, reduced repulsive eigenvalues, and improved selected finite-basis convergence"
        .reconstructedStep],
    paperClaim .convergenceResult .convergenceResult .evidence
      [originalPaper "391-408; 449-454" "pp. 3-4"
        "support reduced correlations, greater perturbativeness, and improved convergence numerically"],

    paperClaim .scopeSetup .scopeSetup .setupPremise
      [originalPaper "411-447" "p. 3"
        "compare triton calculations retaining only the evolved two-body interaction"],
    paperClaim .scopeAssessment .scopeAssessment .intermediate
      [originalPaper "422-447" "p. 3"
        "attribute the flow-dependent triton energy to omitted evolving three-body interactions"],
    paperClaim .scopeResult .scopeResult .mainConclusion
      [originalPaper "434-465" "pp. 3-4"
        "leave consistent three-body and non-Hamiltonian operator evolution as future work"],

    paperClaim .completeResult .completeResult .mainConclusion
      [originalPaper "105-465" "pp. 1-4" "complete qualified SRG assessment"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateProblemSetup, premises := [], conclusion := .problemSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .assessNuclearProblem, premises := [],
      conclusion := .problemAssessment, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveProblemResult,
      premises := [.problemSetup, .problemAssessment],
      conclusion := .problemResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateFlowSetup, premises := [],
      conclusion := .flowSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .calculateUnitaryFlow,
      premises := [],
      conclusion := .flowCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveFlowResult,
      premises := [.problemResult, .flowSetup, .flowCalculation],
      conclusion := .flowResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateSuppressionSetup, premises := [],
      conclusion := .suppressionSetup, inference := .introduce,
      justification := .logicalRule },
    { id := .calculateMomentumSuppression,
      premises := [],
      conclusion := .suppressionCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveSuppressionResult,
      premises := [.flowResult, .suppressionSetup, .suppressionCalculation],
      conclusion := .suppressionResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainMomentumSuppressionFormula,
      premises := [.suppressionResult],
      conclusion := .suppressionFormula, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateObservableSetup, premises := [],
      conclusion := .observableSetup, inference := .introduce,
      justification := .logicalRule },
    { id := .calculateObservablePreservation,
      premises := [],
      conclusion := .observableCalculation,
      inference := .computation, justification := .controlledApproximation },
    { id := .deriveObservableResult,
      premises := [.flowResult, .observableSetup, .observableCalculation],
      conclusion := .observableResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateConvergenceSetup, premises := [],
      conclusion := .convergenceSetup, inference := .introduce,
      justification := .logicalRule },
    { id := .calculateConvergenceEvidence,
      premises := [],
      conclusion := .convergenceCalculation, inference := .approximation,
      justification := .controlledApproximation },
    { id := .deriveConvergenceResult,
      premises := [.flowResult, .convergenceSetup, .convergenceCalculation],
      conclusion := .convergenceResult, inference := .evidentialSupport,
      justification := .interpretiveInference },

    { id := .stateScopeSetup, premises := [],
      conclusion := .scopeSetup, inference := .introduce,
      justification := .logicalRule },
    { id := .assessThreeBodyScope,
      premises := [],
      conclusion := .scopeAssessment, inference := .obstruction,
      justification := .paperDerivation },
    { id := .deriveScopeResult,
      premises := [.flowResult, .scopeSetup, .scopeAssessment],
      conclusion := .scopeResult, inference := .logicalComposition,
      justification := .openObligation },

    { id := .assembleCompleteResult,
      premises := [.problemResult, .flowResult, .suppressionResult,
        .observableResult, .convergenceResult, .scopeResult],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .logicalRule }
  ]

def stepSources : StepId -> List SourceRef
  | .stateProblemSetup => [originalPaper "105-126" "p. 1" "nuclear problem"]
  | .assessNuclearProblem => [originalPaper "105-151" "p. 1" "hard interaction diagnosis"]
  | .deriveProblemResult => [originalPaper "128-156" "p. 1" "decoupling objective"]
  | .stateFlowSetup =>
      [originalPaper "158-185" "pp. 1-2"
        "parameterized unitary flow definitions and dU(s)/ds"]
  | .calculateUnitaryFlow => [originalPaper "173-199" "p. 2" "equations (2)-(5)"]
  | .deriveFlowResult =>
      [originalPaper "158-199" "pp. 1-2"
        "continuous flow in the selected parameter"]
  | .stateSuppressionSetup => [originalPaper "229-252" "p. 2" "partial-wave momentum setup"]
  | .calculateMomentumSuppression =>
      [originalPaper "237-266" "p. 2"
        "equation (6), its selected momentum kernel, and dominance-qualified exponential suppression"]
  | .deriveSuppressionResult => [originalPaper "268-285" "p. 2" "band-diagonal evolution"]
  | .retainMomentumSuppressionFormula =>
      [originalPaper "229-266" "p. 2"
        "retain equation (6) and its dominance-qualified exponential formula"]
  | .stateObservableSetup => [originalPaper "128-143" "p. 1" "unitary observable scope"]
  | .calculateObservablePreservation => [originalPaper "287-295" "p. 2" "phase and deuteron checks"]
  | .deriveObservableResult => [originalPaper "287-295" "p. 2" "invariance up to numerical errors"]
  | .stateConvergenceSetup => [originalPaper "321-350" "pp. 2-3" "Weinberg and basis tests"]
  | .calculateConvergenceEvidence => [originalPaper "321-408" "pp. 2-3" "numerical evidence"]
  | .deriveConvergenceResult => [originalPaper "391-408; 449-454" "pp. 3-4" "convergence interpretation"]
  | .stateScopeSetup => [originalPaper "411-425" "p. 3" "two-body-only triton"]
  | .assessThreeBodyScope => [originalPaper "422-447" "p. 3" "omitted three-body contribution"]
  | .deriveScopeResult => [originalPaper "434-465" "pp. 3-4" "open operator evolution"]
  | .assembleCompleteResult => [originalPaper "105-465" "pp. 1-4" "paper synthesis"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Similarity Renormalization Group for Nucleon-Nucleon Interactions (2007)"
    sources := [originalPaper "71-465" "pp. 1-4" "complete original paper"]
    claims := claims
    steps := steps
    mainConclusion := .completeResult }

def problemRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .nuclearProblem, kind := .hardInteractionDiagnosis, dependsOn := [],
    steps := [.stateProblemSetup, .assessNuclearProblem,
      .deriveProblemResult], outputs := [.problemResult] }

def flowRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .continuousUnitaryFlow, kind := .antiHermitianFlowConstruction,
    dependsOn := [.nuclearProblem],
    steps := [.stateFlowSetup, .calculateUnitaryFlow, .deriveFlowResult],
    outputs := [.flowResult] }

def suppressionRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .momentumSuppression, kind := .momentumSpaceDecoupling,
    dependsOn := [.continuousUnitaryFlow],
    steps := [.stateSuppressionSetup, .calculateMomentumSuppression,
      .deriveSuppressionResult, .retainMomentumSuppressionFormula],
    outputs := [.suppressionFormula, .suppressionResult] }

def observableRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .observablePreservation, kind := .unitaryObservableInvariance,
    dependsOn := [.continuousUnitaryFlow],
    steps := [.stateObservableSetup, .calculateObservablePreservation,
      .deriveObservableResult], outputs := [.observableResult] }

def convergenceRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .convergenceEvidence, kind := .numericalConvergenceEvidence,
    dependsOn := [.continuousUnitaryFlow],
    steps := [.stateConvergenceSetup, .calculateConvergenceEvidence,
      .deriveConvergenceResult], outputs := [.convergenceResult] }

def scopeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .threeBodyScope, kind := .omittedThreeBodyAssessment,
    dependsOn := [.continuousUnitaryFlow],
    steps := [.stateScopeSetup, .assessThreeBodyScope, .deriveScopeResult],
    outputs := [.scopeAssessment, .scopeResult] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeAssessment, kind := .completePaperSynthesis,
    dependsOn := [.nuclearProblem, .continuousUnitaryFlow,
      .momentumSuppression, .observablePreservation,
      .convergenceEvidence, .threeBodyScope],
    steps := [.assembleCompleteResult], outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [problemRoute, flowRoute, suppressionRoute, observableRoute,
    convergenceRoute, scopeRoute, completeRoute]

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by native_decide
theorem argument_auditable : argument.auditable = true := by native_decide
theorem routes_wellFormed : routedArgument.wellFormed = true := by native_decide

theorem routes_have_exact_predecessor_graph :
    problemRoute.dependsOn = [] ∧
      flowRoute.dependsOn = [.nuclearProblem] ∧
      suppressionRoute.dependsOn = [.continuousUnitaryFlow] ∧
      observableRoute.dependsOn = [.continuousUnitaryFlow] ∧
      convergenceRoute.dependsOn = [.continuousUnitaryFlow] ∧
      scopeRoute.dependsOn = [.continuousUnitaryFlow] ∧
      completeRoute.dependsOn =
        [.nuclearProblem, .continuousUnitaryFlow, .momentumSuppression,
          .observablePreservation, .convergenceEvidence,
          .threeBodyScope] := by
  native_decide

theorem dependent_setups_are_local_to_their_routes :
    argument.stepRule? .stateProblemSetup =
        some ([], .problemSetup) ∧
      argument.stepRule? .stateFlowSetup =
        some ([], .flowSetup) ∧
      argument.stepRule? .stateSuppressionSetup =
        some ([], .suppressionSetup) ∧
      argument.stepRule? .stateObservableSetup =
        some ([], .observableSetup) ∧
      argument.stepRule? .stateConvergenceSetup =
        some ([], .convergenceSetup) ∧
      argument.stepRule? .stateScopeSetup =
        some ([], .scopeSetup) := by
  decide

theorem calculation_and_assessment_contracts_are_premise_free :
    argument.stepRule? .assessNuclearProblem =
        some ([], .problemAssessment) ∧
      argument.stepRule? .calculateUnitaryFlow =
        some ([], .flowCalculation) ∧
      argument.stepRule? .calculateMomentumSuppression =
        some ([], .suppressionCalculation) ∧
      argument.stepRule? .calculateObservablePreservation =
        some ([], .observableCalculation) ∧
      argument.stepRule? .calculateConvergenceEvidence =
        some ([], .convergenceCalculation) ∧
      argument.stepRule? .assessThreeBodyScope =
        some ([], .scopeAssessment) := by
  native_decide

theorem result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveProblemResult =
        some ([.problemSetup, .problemAssessment], .problemResult) ∧
      argument.stepRule? .deriveFlowResult =
        some ([.problemResult, .flowSetup, .flowCalculation],
          .flowResult) ∧
      argument.stepRule? .deriveSuppressionResult =
        some ([.flowResult, .suppressionSetup, .suppressionCalculation],
          .suppressionResult) ∧
      argument.stepRule? .retainMomentumSuppressionFormula =
        some ([.suppressionResult], .suppressionFormula) ∧
      argument.stepRule? .deriveObservableResult =
        some ([.flowResult, .observableSetup, .observableCalculation],
          .observableResult) ∧
      argument.stepRule? .deriveConvergenceResult =
        some ([.flowResult, .convergenceSetup, .convergenceCalculation],
          .convergenceResult) ∧
      argument.stepRule? .deriveScopeResult =
        some ([.flowResult, .scopeSetup, .scopeAssessment],
          .scopeResult) ∧
      argument.stepRule? .assembleCompleteResult =
        some ([.problemResult, .flowResult, .suppressionResult,
          .observableResult, .convergenceResult, .scopeResult],
          .completeResult) := by
  native_decide

theorem momentum_suppression_route_exposes_equation_six_formula_package :
    suppressionRoute.steps =
        [.stateSuppressionSetup, .calculateMomentumSuppression,
          .deriveSuppressionResult, .retainMomentumSuppressionFormula] ∧
      suppressionRoute.outputs =
        [.suppressionFormula, .suppressionResult] ∧
      argument.stepRule? .retainMomentumSuppressionFormula =
        some ([.suppressionResult], .suppressionFormula) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep .flowResult .deriveProblemResult ∧
      argument.ClaimReliesOnStep .suppressionResult .deriveFlowResult ∧
      argument.ClaimReliesOnStep .observableResult .deriveFlowResult ∧
      argument.ClaimReliesOnStep .convergenceResult .deriveFlowResult ∧
      argument.ClaimReliesOnStep .scopeResult .deriveFlowResult ∧
      argument.ClaimReliesOnStep .completeResult .deriveProblemResult ∧
      argument.ClaimReliesOnStep .completeResult .deriveFlowResult ∧
      argument.ClaimReliesOnStep .completeResult .deriveSuppressionResult ∧
      argument.ClaimReliesOnStep .completeResult .deriveObservableResult ∧
      argument.ClaimReliesOnStep .completeResult .deriveConvergenceResult ∧
      argument.ClaimReliesOnStep .completeResult .deriveScopeResult := by
  decide

theorem observable_result_retains_numerical_qualification :
    argument.ClaimReliesOnJustification
      .observableResult .controlledApproximation := by
  decide

theorem convergence_result_retains_approximate_and_interpretive_status :
    argument.ClaimReliesOnJustification
        .convergenceResult .controlledApproximation ∧
      argument.ClaimReliesOnJustification
        .convergenceResult .interpretiveInference := by
  decide

theorem complete_result_retains_open_three_body_scope :
    argument.ClaimReliesOnJustification .completeResult .openObligation := by
  decide

theorem
    observable_preservation_retains_unitary_not_suppression_dependency :
    observableRoute.dependsOn = [.continuousUnitaryFlow] ∧
      ∃ step ∈ steps,
        step.id = .deriveObservableResult ∧
          step.premises =
            [.flowResult, .observableSetup, .observableCalculation] := by
  native_decide

theorem
    convergence_evidence_retains_flow_not_suppression_dependency :
    convergenceRoute.dependsOn = [.continuousUnitaryFlow] ∧
      ∃ step ∈ steps,
        step.id = .deriveConvergenceResult ∧
          step.premises =
            [.flowResult, .convergenceSetup, .convergenceCalculation] := by
  native_decide

theorem
    three_body_scope_retains_flow_not_convergence_dependency :
    scopeRoute.dependsOn = [.continuousUnitaryFlow] ∧
      ∃ step ∈ steps,
        step.id = .deriveScopeResult ∧
          step.premises = [.flowResult, .scopeSetup, .scopeAssessment] := by
  native_decide

end PhysicsLogic.Papers.BognerFurnstahlPerry2007
