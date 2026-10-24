import PhysicsLogic.Logic.Route

/-!
# Głazek-Wilson 1993 Source Map

Auxiliary provenance, paper order, and route dependencies for the original
similarity-renormalization paper. Semantic content lives in the paper root and
coverage module.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.GlazekWilson1993

open PhysicsLogic.Logic

inductive Atom where
  | diagnosisSetup
  | diagnosisCalculation
  | diagnosisResult
  | diagnosticThreeLevelHamiltonian
  | similaritySetup
  | similarityCalculation
  | similarityResult
  | recursionSetup
  | recursionCalculation
  | recursionResult
  | modelSetup
  | modelCalculation
  | modelResult
  | runningCountertermFormulaPackage
  | scopeSetup
  | scopeAssessment
  | scopeResult
  | completeResult
deriving DecidableEq, Repr

inductive ClaimId where
  | diagnosisSetup
  | diagnosisCalculation
  | diagnosisResult
  | diagnosisHamiltonian
  | similaritySetup
  | similarityCalculation
  | similarityResult
  | recursionSetup
  | recursionCalculation
  | recursionResult
  | modelSetup
  | modelCalculation
  | modelResult
  | modelFormula
  | scopeSetup
  | scopeAssessment
  | scopeResult
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateDiagnosisSetup
  | calculateDiagnosis
  | deriveDiagnosis
  | retainDiagnosticThreeLevelHamiltonian
  | stateSimilaritySetup
  | calculateSimilarity
  | deriveSimilarity
  | stateRecursionSetup
  | deriveCountertermRecursion
  | deriveFiniteOrderResult
  | stateModelSetup
  | calculateSolvableModel
  | deriveModelResult
  | retainRunningCountertermFormula
  | stateScopeSetup
  | assessNonperturbativeScope
  | deriveScopeResult
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | divergenceDiagnosis
  | similarityConstruction
  | countertermRecursion
  | solvableModel
  | nonperturbativeScope
  | completeAssessment
deriving DecidableEq, Repr

inductive RouteKind where
  | ultravioletAndDenominatorDiagnosis
  | finiteUnitarySimilarityTransformation
  | perturbativeCountertermInduction
  | analyticallySolvableModel
  | explicitNonperturbativeLimitation
  | completePaperSynthesis
deriving DecidableEq, Repr

def originalPaper
    (pages : String) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "S. D. Głazek and K. G. Wilson, Renormalization of Hamiltonians, Physical Review D 48 (1993) 5863-5872"
    locator := "journal pp. " ++ pages ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .diagnosisSetup .diagnosisSetup .setupPremise
      [originalPaper "5863-5864"
        "decompose the finite-cutoff Hamiltonian in a known free eigenbasis"
        .normalizedStatement],
    paperClaim .diagnosisCalculation .diagnosisCalculation .intermediate
      [originalPaper "5863-5864"
        "separate large-energy-jump ultraviolet terms from nearly degenerate small denominators"],
    paperClaim .diagnosisResult .diagnosisResult .mainConclusion
      [originalPaper "5864"
        "identify the two distinct obstacles that the new construction must address"],
    paperClaim .diagnosisHamiltonian .diagnosticThreeLevelHamiltonian
      .intermediate
      [originalPaper "5863-5864"
        "retain the printed three-level Hamiltonian with diagonal (Lambda,m,m), ultraviolet transitions g Lambda, and degenerate-sector transitions g m"
        .normalizedStatement],

    paperClaim .similaritySetup .similaritySetup .setupPremise
      [originalPaper "5864-5865"
        "select a unitary similarity matrix, diagonal proximum, and diagonal remotum"
        .normalizedStatement],
    paperClaim .similarityCalculation .similarityCalculation .intermediate
      [originalPaper "5864-5866"
        "derive equations (2.2)-(2.25), eliminate the remotum, and bound the remaining denominators"
        .reconstructedStep],
    paperClaim .similarityResult .similarityResult .mainConclusion
      [originalPaper "5864-5866"
        "obtain a band-diagonal Hamiltonian with the same spectrum and no near-vanishing denominators in the transformation"],

    paperClaim .recursionSetup .recursionSetup .setupPremise
      [originalPaper "5865-5866"
        "expand the interaction, similarity matrix, and counterterms by perturbative order"],
    paperClaim .recursionCalculation .recursionCalculation .intermediate
      [originalPaper "5866; 5870-5871"
        "derive the recursive Q_n equation and inductive counterterm construction"
        .reconstructedStep],
    paperClaim .recursionResult .recursionResult .mainConclusion
      [originalPaper "5869-5871"
        "make finite-index transformed-Hamiltonian matrix elements cutoff independent through arbitrary finite order"],

    paperClaim .modelSetup .modelSetup .setupPremise
      [originalPaper "5867"
        "select the logarithmically divergent exactly solvable integral Hamiltonian"],
    paperClaim .modelCalculation .modelCalculation .intermediate
      [originalPaper "5867-5870"
        "calculate constant counterterms, prove the all-order induction, and solve their cutoff running"
        .reconstructedStep],
    paperClaim .modelResult .modelResult .mainConclusion
      [originalPaper "5869-5870"
        "obtain cutoff-independent observables in the model after fitting one finite parameter"],
    paperClaim .modelFormula .runningCountertermFormulaPackage .intermediate
      [originalPaper "5870"
        "retain equations (4.2)-(4.3): the running u(Lambda) quotient and transformed interaction matrix element"],

    paperClaim .scopeSetup .scopeSetup .setupPremise
      [originalPaper "5866; 5871"
        "retain possible large matrix elements within the selected band"],
    paperClaim .scopeAssessment .scopeAssessment .intermediate
      [originalPaper "5866; 5871"
        "exhibit a band-diagonal matrix with nonperturbative cutoff dependence and require case-by-case convergence"
        .reconstructedStep],
    paperClaim .scopeResult .scopeResult .mainConclusion
      [originalPaper "5866; 5869-5871"
        "limit the general result to perturbative finite-order cutoff independence rather than universal nonperturbative convergence"],

    paperClaim .completeResult .completeResult .mainConclusion
      [originalPaper "5863-5872" "complete qualified renormalization argument"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateDiagnosisSetup, premises := [], conclusion := .diagnosisSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .calculateDiagnosis, premises := [],
      conclusion := .diagnosisCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveDiagnosis,
      premises := [.diagnosisSetup, .diagnosisCalculation],
      conclusion := .diagnosisResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainDiagnosticThreeLevelHamiltonian,
      premises := [.diagnosisResult], conclusion := .diagnosisHamiltonian,
      inference := .logicalComposition, justification := .logicalRule },

    { id := .stateSimilaritySetup, premises := [],
      conclusion := .similaritySetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .calculateSimilarity, premises := [],
      conclusion := .similarityCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveSimilarity,
      premises := [.diagnosisResult, .similaritySetup, .similarityCalculation],
      conclusion := .similarityResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateRecursionSetup, premises := [],
      conclusion := .recursionSetup, inference := .introduce,
      justification := .logicalRule },
    { id := .deriveCountertermRecursion, premises := [],
      conclusion := .recursionCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveFiniteOrderResult,
      premises := [.similarityResult, .recursionSetup, .recursionCalculation],
      conclusion := .recursionResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateModelSetup, premises := [],
      conclusion := .modelSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .calculateSolvableModel, premises := [],
      conclusion := .modelCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveModelResult,
      premises := [.recursionResult, .modelSetup, .modelCalculation],
      conclusion := .modelResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainRunningCountertermFormula,
      premises := [.modelResult], conclusion := .modelFormula,
      inference := .logicalComposition, justification := .logicalRule },

    { id := .stateScopeSetup, premises := [],
      conclusion := .scopeSetup, inference := .introduce,
      justification := .logicalRule },
    { id := .assessNonperturbativeScope, premises := [],
      conclusion := .scopeAssessment, inference := .obstruction,
      justification := .openObligation },
    { id := .deriveScopeResult,
      premises := [.similarityResult, .scopeSetup, .scopeAssessment],
      conclusion := .scopeResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .assembleCompleteResult,
      premises := [.diagnosisResult, .similarityResult, .recursionResult,
        .modelResult, .scopeResult],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .logicalRule }
  ]

def stepSources : StepId -> List SourceRef
  | .stateDiagnosisSetup => [originalPaper "5863-5864" "Hamiltonian setup"]
  | .calculateDiagnosis => [originalPaper "5863-5864" "3 by 3 diagnostic model"]
  | .deriveDiagnosis => [originalPaper "5864" "two perturbative obstacles"]
  | .retainDiagnosticThreeLevelHamiltonian =>
      [originalPaper "5863-5864"
        "retain all nine entries of the original ultraviolet/degenerate-sector Hamiltonian"
        .reconstructedStep]
  | .stateSimilaritySetup => [originalPaper "5864-5865" "equations (2.1)-(2.11)"]
  | .calculateSimilarity => [originalPaper "5865-5866" "equations (2.12)-(2.25)"]
  | .deriveSimilarity => [originalPaper "5864-5866" "band and spectrum result"]
  | .stateRecursionSetup => [originalPaper "5865-5866" "power-series setup"]
  | .deriveCountertermRecursion => [originalPaper "5866; 5870-5871" "recursive induction"]
  | .deriveFiniteOrderResult => [originalPaper "5869; 5871" "finite-order cutoff result"]
  | .stateModelSetup => [originalPaper "5867" "equation (3.1)"]
  | .calculateSolvableModel => [originalPaper "5867-5870" "model calculation"]
  | .deriveModelResult => [originalPaper "5870" "equations (4.2)-(4.3)"]
  | .retainRunningCountertermFormula =>
      [originalPaper "5870"
        "retain the printed running-counterterm formulas from the established solvable model"
        .reconstructedStep]
  | .stateScopeSetup => [originalPaper "5866; 5871" "large within-band terms"]
  | .assessNonperturbativeScope => [originalPaper "5871" "Appendix B counterexample"]
  | .deriveScopeResult => [originalPaper "5866; 5869-5871" "qualified scope"]
  | .assembleCompleteResult => [originalPaper "5863-5872" "paper synthesis"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Renormalization of Hamiltonians (1993)"
    sources := [originalPaper "5863-5872" "complete original article"]
    claims := claims
    steps := steps
    mainConclusion := .completeResult }

def diagnosisRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .divergenceDiagnosis, kind := .ultravioletAndDenominatorDiagnosis,
    dependsOn := [],
    steps := [.stateDiagnosisSetup, .calculateDiagnosis, .deriveDiagnosis,
      .retainDiagnosticThreeLevelHamiltonian],
    outputs := [.diagnosisResult, .diagnosisHamiltonian] }

def similarityRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .similarityConstruction,
    kind := .finiteUnitarySimilarityTransformation,
    dependsOn := [.divergenceDiagnosis],
    steps := [.stateSimilaritySetup, .calculateSimilarity, .deriveSimilarity],
    outputs := [.similarityResult] }

def recursionRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .countertermRecursion, kind := .perturbativeCountertermInduction,
    dependsOn := [.similarityConstruction],
    steps := [.stateRecursionSetup, .deriveCountertermRecursion,
      .deriveFiniteOrderResult], outputs := [.recursionResult] }

def modelRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .solvableModel, kind := .analyticallySolvableModel,
    dependsOn := [.countertermRecursion],
    steps := [.stateModelSetup, .calculateSolvableModel, .deriveModelResult,
      .retainRunningCountertermFormula],
    outputs := [.modelResult, .modelFormula] }

def scopeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .nonperturbativeScope, kind := .explicitNonperturbativeLimitation,
    dependsOn := [.similarityConstruction],
    steps := [.stateScopeSetup, .assessNonperturbativeScope,
      .deriveScopeResult], outputs := [.scopeAssessment, .scopeResult] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeAssessment, kind := .completePaperSynthesis,
    dependsOn := [.divergenceDiagnosis, .similarityConstruction,
      .countertermRecursion, .solvableModel, .nonperturbativeScope],
    steps := [.assembleCompleteResult], outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [diagnosisRoute, similarityRoute, recursionRoute, modelRoute,
    scopeRoute, completeRoute]

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by native_decide
theorem argument_auditable : argument.auditable = true := by native_decide
theorem routes_wellFormed : routedArgument.wellFormed = true := by native_decide

theorem routes_have_exact_predecessor_graph :
    diagnosisRoute.dependsOn = [] ∧
      similarityRoute.dependsOn = [.divergenceDiagnosis] ∧
      recursionRoute.dependsOn = [.similarityConstruction] ∧
      modelRoute.dependsOn = [.countertermRecursion] ∧
      scopeRoute.dependsOn = [.similarityConstruction] ∧
      completeRoute.dependsOn =
        [.divergenceDiagnosis, .similarityConstruction,
          .countertermRecursion, .solvableModel,
          .nonperturbativeScope] := by
  native_decide

theorem local_setup_steps_are_premise_free :
    argument.stepRule? .stateDiagnosisSetup =
        some ([], .diagnosisSetup) ∧
      argument.stepRule? .stateSimilaritySetup =
        some ([], .similaritySetup) ∧
      argument.stepRule? .stateRecursionSetup =
        some ([], .recursionSetup) ∧
      argument.stepRule? .stateModelSetup =
        some ([], .modelSetup) ∧
      argument.stepRule? .stateScopeSetup =
        some ([], .scopeSetup) := by
  native_decide

theorem calculation_and_assessment_contracts_are_premise_free :
    argument.stepRule? .calculateDiagnosis =
        some ([], .diagnosisCalculation) ∧
      argument.stepRule? .calculateSimilarity =
        some ([], .similarityCalculation) ∧
      argument.stepRule? .deriveCountertermRecursion =
        some ([], .recursionCalculation) ∧
      argument.stepRule? .calculateSolvableModel =
        some ([], .modelCalculation) ∧
      argument.stepRule? .assessNonperturbativeScope =
        some ([], .scopeAssessment) := by
  native_decide

theorem result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveDiagnosis =
        some ([.diagnosisSetup, .diagnosisCalculation], .diagnosisResult) ∧
      argument.stepRule? .retainDiagnosticThreeLevelHamiltonian =
        some ([.diagnosisResult], .diagnosisHamiltonian) ∧
      argument.stepRule? .deriveSimilarity =
        some ([.diagnosisResult, .similaritySetup,
          .similarityCalculation], .similarityResult) ∧
      argument.stepRule? .deriveFiniteOrderResult =
        some ([.similarityResult, .recursionSetup,
          .recursionCalculation], .recursionResult) ∧
      argument.stepRule? .deriveModelResult =
        some ([.recursionResult, .modelSetup, .modelCalculation],
          .modelResult) ∧
      argument.stepRule? .retainRunningCountertermFormula =
        some ([.modelResult], .modelFormula) ∧
      argument.stepRule? .deriveScopeResult =
        some ([.similarityResult, .scopeSetup, .scopeAssessment],
          .scopeResult) ∧
      argument.stepRule? .assembleCompleteResult =
        some ([.diagnosisResult, .similarityResult, .recursionResult,
          .modelResult, .scopeResult], .completeResult) := by
  native_decide

/-- The diagnosis route exports the actual original matrix, not just its label. -/
theorem diagnosis_route_exposes_original_three_level_hamiltonian :
    diagnosisRoute.outputs = [.diagnosisResult, .diagnosisHamiltonian] := by
  rfl

theorem running_counterterm_formula_is_retained_from_model_result :
    argument.stepRule? .retainRunningCountertermFormula =
      some ([.modelResult], .modelFormula) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep .similarityResult .deriveDiagnosis ∧
      argument.ClaimReliesOnStep .recursionResult .deriveSimilarity ∧
        argument.ClaimReliesOnStep
          .modelResult .deriveFiniteOrderResult ∧
          argument.ClaimReliesOnStep .scopeResult .deriveSimilarity ∧
            argument.ClaimReliesOnStep .completeResult .deriveDiagnosis ∧
              argument.ClaimReliesOnStep
                .completeResult .deriveSimilarity ∧
                argument.ClaimReliesOnStep
                  .completeResult .deriveFiniteOrderResult ∧
                  argument.ClaimReliesOnStep
                    .completeResult .deriveModelResult ∧
                    argument.ClaimReliesOnStep
                      .completeResult .deriveScopeResult := by
  native_decide

theorem scope_result_retains_open_nonperturbative_obligation :
    argument.ClaimReliesOnJustification .scopeResult .openObligation := by
  decide

theorem complete_result_retains_nonperturbative_limitation :
    argument.ClaimReliesOnJustification .completeResult .openObligation := by
  decide

end PhysicsLogic.Papers.GlazekWilson1993
