import PhysicsLogic.Papers.GlazekWilson1993
import PhysicsLogic.Papers.GlazekWilson1993.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Głazek-Wilson 1993

Every source-map atom is interpreted by a paper-local proposition, and every
declared route is certified through its substantive theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.GlazekWilson1993

open PhysicsLogic.Logic

structure SemanticContext (T : GlazekWilsonTypes) where
  framework : PaperFramework T

namespace SemanticContext

variable {T : GlazekWilsonTypes}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .diagnosisSetup => context.framework.DivergenceDiagnosisSetup
  | .diagnosisCalculation => context.framework.DivergenceDiagnosisCalculation
  | .diagnosisResult => context.framework.EstablishedDivergenceDiagnosis
  | .diagnosticThreeLevelHamiltonian =>
      context.framework.DiagnosticThreeLevelHamiltonianPackageAt
  | .similaritySetup => context.framework.SimilarityConstructionLocalSetup
  | .similarityCalculation => context.framework.SimilarityConstructionCalculation
  | .similarityResult => context.framework.EstablishedSimilarityConstruction
  | .recursionSetup => context.framework.CountertermRecursionLocalSetup
  | .recursionCalculation => context.framework.CountertermRecursionCalculation
  | .recursionResult => context.framework.EstablishedCountertermRecursion
  | .modelSetup => context.framework.SolvableModelLocalSetup
  | .modelCalculation => context.framework.SolvableModelCalculation
  | .modelResult => context.framework.EstablishedSolvableModel
  | .runningCountertermFormulaPackage =>
      context.framework.RunningCountertermFormulaPackageAt
  | .scopeSetup => context.framework.NonperturbativeScopeLocalSetup
  | .scopeAssessment => context.framework.NonperturbativeScopeAssessment
  | .scopeResult => context.framework.EstablishedNonperturbativeScope
  | .completeResult => context.framework.CompleteResult

def interpretFormula
    (context : SemanticContext T) (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context : SemanticContext T) : List (ClaimId × Prop) :=
  claims.map fun claim => (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context : SemanticContext T) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

/-- The certified diagnosis result retains the journal's actual 3-by-3 matrix. -/
theorem diagnosis_result_atom_retains_original_three_level_hamiltonian
    (context : SemanticContext T)
    (diagnosis : context.interpretAtom .diagnosisResult) :
    context.framework.DiagnosticThreeLevelHamiltonianPackageAt := by
  change context.framework.EstablishedDivergenceDiagnosis at diagnosis
  exact context.framework
    |>.established_diagnosis_retains_original_three_level_hamiltonian diagnosis

private theorem atomClaim
    (context : SemanticContext T)
    (id : ClaimId) (atom : Atom)
    (lookup : argument.claimFormula? id = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.ClaimHolds context.interpretAtom id :=
  PaperArgument.claimHolds_of_formula
    argument context.interpretAtom id (.atom atom) lookup holds

private theorem certifyPremiseFreeStep
    (context : SemanticContext T)
    (id : StepId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusion))
    (holds : argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom id conclusion
      (by decide) lookup holds

private theorem atomOfPremise
    (context : SemanticContext T)
    (premiseIds : List ClaimId)
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup :
      argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  PaperArgument.formula_eval_of_claimHolds
    argument context.interpretAtom id (.atom atom)
      formulaLookup (premises id membership)

private theorem certifyPremiseAwareStep
    (context : SemanticContext T)
    (id : StepId) (premises : List ClaimId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some (premises, conclusion))
    (rule :
      argument.ClaimsHold context.interpretAtom premises ->
        argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premises conclusion
      (by decide) lookup rule

private theorem certifyRoute
    (context : SemanticContext T)
    (id : RouteId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routedArgument.route? id = some route)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds route))
    (stepsSound : argument.StepsSound context.interpretAtom route.steps)
    (derivable :
      RoutedArgument.stepsDerivableFrom argument
        (routedArgument.routeDependencyClaims route) route.steps = true)
    (noReductio :
      RoutedArgument.stepsContainNoReductio argument route.steps = true)
    (outputs :
      route.outputs.all
        (RoutedArgument.claimsAfterSteps argument
          (routedArgument.routeDependencyClaims route)
            route.steps).contains = true) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom id :=
  RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom id route lookup
      (by decide) dependencies stepsSound derivable noReductio outputs

theorem divergence_diagnosis_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.DivergenceDiagnosisSetup)
    (calculation : context.framework.DivergenceDiagnosisCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .divergenceDiagnosis := by
  have setupClaim := atomClaim context .diagnosisSetup .diagnosisSetup
    (by rfl) setup
  have calculationClaim := atomClaim context .diagnosisCalculation
    .diagnosisCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom diagnosisRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateDiagnosisSetup, .calculateDiagnosis, .deriveDiagnosis,
        .retainDiagnosticThreeLevelHamiltonian]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateDiagnosisSetup
        .diagnosisSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateDiagnosis
        .diagnosisCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveDiagnosis
        [.diagnosisSetup, .diagnosisCalculation] .diagnosisResult
          (by decide)
      intro premises
      have selectedSetup := atomOfPremise context
        [.diagnosisSetup, .diagnosisCalculation] premises
          .diagnosisSetup .diagnosisSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.diagnosisSetup, .diagnosisCalculation] premises
          .diagnosisCalculation .diagnosisCalculation (by simp) (by rfl)
      exact atomClaim context .diagnosisResult .diagnosisResult (by rfl)
        (context.framework
          |>.large_jumps_and_near_degeneracy_expose_perturbative_obstacles
            selectedSetup selectedCalculation)
    · apply certifyPremiseAwareStep context
        .retainDiagnosticThreeLevelHamiltonian [.diagnosisResult]
        .diagnosisHamiltonian (by decide)
      intro premises
      have selectedDiagnosis := atomOfPremise context
        [.diagnosisResult] premises
          .diagnosisResult .diagnosisResult (by simp) (by rfl)
      exact atomClaim context .diagnosisHamiltonian
        .diagnosticThreeLevelHamiltonian (by rfl)
        (context.framework
          |>.established_diagnosis_retains_original_three_level_hamiltonian
            selectedDiagnosis)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds diagnosisRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .divergenceDiagnosis diagnosisRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem similarity_construction_route_is_semantically_realized
    (context : SemanticContext T)
    (diagnosisCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .divergenceDiagnosis)
    (setup : context.framework.SimilarityConstructionLocalSetup)
    (calculation : context.framework.SimilarityConstructionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .similarityConstruction := by
  have setupClaim := atomClaim context .similaritySetup .similaritySetup
    (by rfl) setup
  have calculationClaim := atomClaim context .similarityCalculation
    .similarityCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom similarityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSimilaritySetup, .calculateSimilarity, .deriveSimilarity]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSimilaritySetup
        .similaritySetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateSimilarity
        .similarityCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveSimilarity
        [.diagnosisResult, .similaritySetup, .similarityCalculation]
          .similarityResult (by decide)
      intro premises
      have selectedDiagnosis := atomOfPremise context
        [.diagnosisResult, .similaritySetup, .similarityCalculation]
        premises .diagnosisResult .diagnosisResult (by simp) (by rfl)
      have selectedLocalSetup := atomOfPremise context
        [.diagnosisResult, .similaritySetup, .similarityCalculation]
        premises .similaritySetup .similaritySetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.diagnosisResult, .similaritySetup, .similarityCalculation]
        premises .similarityCalculation .similarityCalculation
          (by simp) (by rfl)
      have selectedSetup : context.framework.SimilarityConstructionSetup :=
        ⟨selectedDiagnosis, selectedLocalSetup⟩
      exact atomClaim context .similarityResult .similarityResult (by rfl)
        (context.framework
          |>.unitary_similarity_eliminates_far_off_diagonal_elements_and_preserves_spectrum
            selectedSetup selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds similarityRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.divergenceDiagnosis]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact diagnosisCertificate
  exact certifyRoute context .similarityConstruction similarityRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem counterterm_recursion_route_is_semantically_realized
    (context : SemanticContext T)
    (diagnosisCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .divergenceDiagnosis)
    (similarityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .similarityConstruction)
    (setup : context.framework.CountertermRecursionLocalSetup)
    (calculation : context.framework.CountertermRecursionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .countertermRecursion := by
  have setupClaim := atomClaim context .recursionSetup .recursionSetup
    (by rfl) setup
  have calculationClaim := atomClaim context .recursionCalculation
    .recursionCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom recursionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateRecursionSetup, .deriveCountertermRecursion,
        .deriveFiniteOrderResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateRecursionSetup
        .recursionSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .deriveCountertermRecursion
        .recursionCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveFiniteOrderResult
        [.similarityResult, .recursionSetup, .recursionCalculation]
          .recursionResult (by decide)
      intro premises
      have selectedSimilarity := atomOfPremise context
        [.similarityResult, .recursionSetup, .recursionCalculation]
        premises .similarityResult .similarityResult (by simp) (by rfl)
      have selectedLocalSetup := atomOfPremise context
        [.similarityResult, .recursionSetup, .recursionCalculation]
        premises .recursionSetup .recursionSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.similarityResult, .recursionSetup, .recursionCalculation]
        premises .recursionCalculation .recursionCalculation
          (by simp) (by rfl)
      have selectedSetup : context.framework.CountertermRecursionSetup :=
        ⟨selectedSimilarity, selectedLocalSetup⟩
      exact atomClaim context .recursionResult .recursionResult (by rfl)
        (context.framework
          |>.recursive_counterterms_establish_finite_order_cutoff_independence
            selectedSetup selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds recursionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.similarityConstruction, .divergenceDiagnosis]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact similarityCertificate
    · exact diagnosisCertificate
  exact certifyRoute context .countertermRecursion recursionRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem solvable_model_route_is_semantically_realized
    (context : SemanticContext T)
    (diagnosisCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .divergenceDiagnosis)
    (similarityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .similarityConstruction)
    (recursionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .countertermRecursion)
    (setup : context.framework.SolvableModelLocalSetup)
    (calculation : context.framework.SolvableModelCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .solvableModel := by
  have setupClaim := atomClaim context .modelSetup .modelSetup
    (by rfl) setup
  have calculationClaim := atomClaim context .modelCalculation
    .modelCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom modelRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateModelSetup, .calculateSolvableModel, .deriveModelResult,
        .retainRunningCountertermFormula]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateModelSetup
        .modelSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateSolvableModel
        .modelCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveModelResult
        [.recursionResult, .modelSetup, .modelCalculation]
          .modelResult (by decide)
      intro premises
      have selectedRecursion := atomOfPremise context
        [.recursionResult, .modelSetup, .modelCalculation]
        premises .recursionResult .recursionResult (by simp) (by rfl)
      have selectedLocalSetup := atomOfPremise context
        [.recursionResult, .modelSetup, .modelCalculation]
        premises .modelSetup .modelSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.recursionResult, .modelSetup, .modelCalculation]
        premises .modelCalculation .modelCalculation (by simp) (by rfl)
      have selectedSetup : context.framework.SolvableModelSetup :=
        ⟨selectedRecursion, selectedLocalSetup⟩
      exact atomClaim context .modelResult .modelResult (by rfl)
        (context.framework.constant_counterterm_model_closes_all_orders
          selectedSetup selectedCalculation)
    · apply certifyPremiseAwareStep context .retainRunningCountertermFormula
        [.modelResult] .modelFormula (by decide)
      intro premises
      have selectedModel := atomOfPremise context
        [.modelResult] premises .modelResult .modelResult
          (by simp) (by rfl)
      exact atomClaim context .modelFormula
        .runningCountertermFormulaPackage (by rfl)
        (context.framework
          |>.established_solvable_model_retains_running_counterterm_formula_package
            selectedModel)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds modelRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.countertermRecursion, .similarityConstruction, .divergenceDiagnosis]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact recursionCertificate
    · exact similarityCertificate
    · exact diagnosisCertificate
  exact certifyRoute context .solvableModel modelRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem nonperturbative_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (diagnosisCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .divergenceDiagnosis)
    (similarityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .similarityConstruction)
    (setup : context.framework.NonperturbativeScopeLocalSetup)
    (assessment : context.framework.NonperturbativeScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .nonperturbativeScope := by
  have setupClaim := atomClaim context .scopeSetup .scopeSetup
    (by rfl) setup
  have assessmentClaim := atomClaim context .scopeAssessment .scopeAssessment
    (by rfl) assessment
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateScopeSetup, .assessNonperturbativeScope, .deriveScopeResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateScopeSetup
        .scopeSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .assessNonperturbativeScope
        .scopeAssessment (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context .deriveScopeResult
        [.similarityResult, .scopeSetup, .scopeAssessment]
          .scopeResult (by decide)
      intro premises
      have selectedSimilarity := atomOfPremise context
        [.similarityResult, .scopeSetup, .scopeAssessment]
        premises .similarityResult .similarityResult (by simp) (by rfl)
      have selectedLocalSetup := atomOfPremise context
        [.similarityResult, .scopeSetup, .scopeAssessment]
        premises .scopeSetup .scopeSetup (by simp) (by rfl)
      have selectedAssessment := atomOfPremise context
        [.similarityResult, .scopeSetup, .scopeAssessment]
        premises .scopeAssessment .scopeAssessment (by simp) (by rfl)
      have selectedSetup : context.framework.NonperturbativeScopeSetup :=
        ⟨selectedSimilarity, selectedLocalSetup⟩
      exact atomClaim context .scopeResult .scopeResult (by rfl)
        (context.framework
          |>.band_diagonal_counterexample_limits_nonperturbative_claim
            selectedSetup selectedAssessment)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.similarityConstruction, .divergenceDiagnosis]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact similarityCertificate
    · exact diagnosisCertificate
  exact certifyRoute context .nonperturbativeScope scopeRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem complete_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (diagnosisCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .divergenceDiagnosis)
    (similarityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .similarityConstruction)
    (recursionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .countertermRecursion)
    (modelCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .solvableModel)
    (scopeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .nonperturbativeScope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom [.assembleCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareStep context .assembleCompleteResult
      [.diagnosisResult, .similarityResult, .recursionResult,
        .modelResult, .scopeResult]
      .completeResult (by decide)
    intro premises
    have selectedDiagnosis := atomOfPremise context
      [.diagnosisResult, .similarityResult, .recursionResult,
        .modelResult, .scopeResult]
      premises .diagnosisResult .diagnosisResult (by simp) (by rfl)
    have selectedSimilarity := atomOfPremise context
      [.diagnosisResult, .similarityResult, .recursionResult,
        .modelResult, .scopeResult]
      premises .similarityResult .similarityResult (by simp) (by rfl)
    have selectedRecursion := atomOfPremise context
      [.diagnosisResult, .similarityResult, .recursionResult,
        .modelResult, .scopeResult]
      premises .recursionResult .recursionResult (by simp) (by rfl)
    have selectedModel := atomOfPremise context
      [.diagnosisResult, .similarityResult, .recursionResult,
        .modelResult, .scopeResult]
      premises .modelResult .modelResult (by simp) (by rfl)
    have selectedScope := atomOfPremise context
      [.diagnosisResult, .similarityResult, .recursionResult,
        .modelResult, .scopeResult]
      premises .scopeResult .scopeResult (by simp) (by rfl)
    exact atomClaim context .completeResult .completeResult (by rfl)
      (context.framework.complete_glazek_wilson_1993_logic
        selectedDiagnosis selectedSimilarity selectedRecursion
          selectedModel selectedScope)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.divergenceDiagnosis, .similarityConstruction, .countertermRecursion,
        .solvableModel, .nonperturbativeScope]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact diagnosisCertificate
    · exact similarityCertificate
    · exact recursionCertificate
    · exact modelCertificate
    · exact scopeCertificate
  exact certifyRoute context .completeAssessment completeRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (diagnosisSetup : context.framework.DivergenceDiagnosisSetup)
    (diagnosisCalculation : context.framework.DivergenceDiagnosisCalculation)
    (similaritySetup : context.framework.SimilarityConstructionLocalSetup)
    (similarityCalculation :
      context.framework.SimilarityConstructionCalculation)
    (recursionSetup : context.framework.CountertermRecursionLocalSetup)
    (recursionCalculation : context.framework.CountertermRecursionCalculation)
    (modelSetup : context.framework.SolvableModelLocalSetup)
    (modelCalculation : context.framework.SolvableModelCalculation)
    (scopeSetup : context.framework.NonperturbativeScopeLocalSetup)
    (scopeAssessment : context.framework.NonperturbativeScopeAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have diagnosisCertificate :=
    divergence_diagnosis_route_is_semantically_realized
      context diagnosisSetup diagnosisCalculation
  have similarityCertificate :=
    similarity_construction_route_is_semantically_realized
      context diagnosisCertificate similaritySetup similarityCalculation
  have recursionCertificate :=
    counterterm_recursion_route_is_semantically_realized
      context diagnosisCertificate similarityCertificate recursionSetup
        recursionCalculation
  have modelCertificate :=
    solvable_model_route_is_semantically_realized
      context diagnosisCertificate similarityCertificate recursionCertificate
        modelSetup modelCalculation
  have scopeCertificate :=
    nonperturbative_scope_route_is_semantically_realized
      context diagnosisCertificate similarityCertificate scopeSetup
        scopeAssessment
  have completeCertificate :=
    complete_assessment_route_is_semantically_realized
      context diagnosisCertificate similarityCertificate recursionCertificate
        modelCertificate scopeCertificate
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.divergenceDiagnosis, .similarityConstruction, .countertermRecursion,
      .solvableModel, .nonperturbativeScope, .completeAssessment]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact diagnosisCertificate
  · exact similarityCertificate
  · exact recursionCertificate
  · exact modelCertificate
  · exact scopeCertificate
  · exact completeCertificate

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (diagnosisSetup : context.framework.DivergenceDiagnosisSetup)
    (diagnosisCalculation : context.framework.DivergenceDiagnosisCalculation)
    (similaritySetup : context.framework.SimilarityConstructionLocalSetup)
    (similarityCalculation :
      context.framework.SimilarityConstructionCalculation)
    (recursionSetup : context.framework.CountertermRecursionLocalSetup)
    (recursionCalculation : context.framework.CountertermRecursionCalculation)
    (modelSetup : context.framework.SolvableModelLocalSetup)
    (modelCalculation : context.framework.SolvableModelCalculation)
    (scopeSetup : context.framework.NonperturbativeScopeLocalSetup)
    (scopeAssessment : context.framework.NonperturbativeScopeAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds :=
  all_routes_are_semantically_realizable context diagnosisSetup
    diagnosisCalculation similaritySetup similarityCalculation
      recursionSetup recursionCalculation modelSetup modelCalculation
        scopeSetup scopeAssessment

end SemanticContext

end PhysicsLogic.Papers.GlazekWilson1993
