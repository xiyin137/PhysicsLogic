import PhysicsLogic.Papers.BognerFurnstahlPerry2007
import PhysicsLogic.Papers.BognerFurnstahlPerry2007.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Bogner-Furnstahl-Perry 2007

Every source-map atom is interpreted by a paper-local proposition, and every
declared route is certified through its substantive theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.BognerFurnstahlPerry2007

open PhysicsLogic.Logic

structure SemanticContext (T : BognerFurnstahlPerryTypes) where
  framework : PaperFramework T

namespace SemanticContext

variable {T : BognerFurnstahlPerryTypes}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .problemSetup => context.framework.NuclearProblemSetup
  | .problemAssessment => context.framework.NuclearProblemAssessment
  | .problemResult => context.framework.EstablishedNuclearProblem
  | .flowSetup => context.framework.UnitaryFlowSetup
  | .flowCalculation => context.framework.UnitaryFlowCalculation
  | .flowResult => context.framework.EstablishedUnitaryFlow
  | .suppressionSetup => context.framework.MomentumSuppressionSetup
  | .suppressionCalculation => context.framework.MomentumSuppressionCalculation
  | .suppressionResult => context.framework.EstablishedMomentumSuppression
  | .momentumSuppressionFormulaPackage =>
      context.framework.EquationSixMomentumSuppressionFormulaPackageAt
  | .observableSetup => context.framework.ObservablePreservationSetup
  | .observableCalculation => context.framework.ObservablePreservationCalculation
  | .observableResult => context.framework.EstablishedObservablePreservation
  | .convergenceSetup => context.framework.ConvergenceEvidenceSetup
  | .convergenceCalculation => context.framework.ConvergenceEvidenceCalculation
  | .convergenceResult => context.framework.EstablishedConvergenceEvidence
  | .scopeSetup => context.framework.ThreeBodyScopeSetup
  | .scopeAssessment => context.framework.ThreeBodyScopeAssessment
  | .scopeResult => context.framework.EstablishedThreeBodyScope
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

/-- The checked suppression result retains the source-visible equation-(6)
package before the source map projects it as a separate route output. -/
theorem suppression_result_atom_retains_equation_six_formula_package
    (context : SemanticContext T)
    (result : context.interpretAtom .suppressionResult) :
    context.framework.EquationSixMomentumSuppressionFormulaPackageAt := by
  change context.framework.EstablishedMomentumSuppression at result
  exact context.framework
    |>.established_momentum_suppression_retains_equation_six_formula_package
      result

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

theorem nuclear_problem_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.NuclearProblemSetup)
    (assessment : context.framework.NuclearProblemAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .nuclearProblem := by
  have setupClaim := atomClaim context .problemSetup .problemSetup
    (by rfl) setup
  have assessmentClaim := atomClaim context .problemAssessment
    .problemAssessment (by rfl) assessment
  have stepsSound :
      argument.StepsSound context.interpretAtom problemRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateProblemSetup, .assessNuclearProblem, .deriveProblemResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateProblemSetup
        .problemSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .assessNuclearProblem
        .problemAssessment (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context .deriveProblemResult
        [.problemSetup, .problemAssessment] .problemResult (by decide)
      intro premises
      have selectedSetup := atomOfPremise context
        [.problemSetup, .problemAssessment] premises
          .problemSetup .problemSetup (by simp) (by rfl)
      have selectedAssessment := atomOfPremise context
        [.problemSetup, .problemAssessment] premises
          .problemAssessment .problemAssessment (by simp) (by rfl)
      exact atomClaim context .problemResult .problemResult (by rfl)
        (context.framework
          |>.short_range_and_tensor_forces_make_the_unevolved_problem_nonperturbative
            selectedSetup selectedAssessment)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds problemRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .nuclearProblem problemRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem continuous_unitary_flow_route_is_semantically_realized
    (context : SemanticContext T)
    (problemCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .nuclearProblem)
    (setup : context.framework.UnitaryFlowSetup)
    (calculation : context.framework.UnitaryFlowCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .continuousUnitaryFlow := by
  have setupClaim := atomClaim context .flowSetup .flowSetup (by rfl) setup
  have calculationClaim := atomClaim context .flowCalculation .flowCalculation
    (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom flowRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFlowSetup, .calculateUnitaryFlow, .deriveFlowResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateFlowSetup
        .flowSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateUnitaryFlow
        .flowCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveFlowResult
        [.problemResult, .flowSetup, .flowCalculation]
          .flowResult (by decide)
      intro premises
      have selectedProblem := atomOfPremise context
        [.problemResult, .flowSetup, .flowCalculation] premises
          .problemResult .problemResult (by simp) (by rfl)
      have selectedSetup := atomOfPremise context
        [.problemResult, .flowSetup, .flowCalculation] premises
          .flowSetup .flowSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.problemResult, .flowSetup, .flowCalculation] premises
          .flowCalculation .flowCalculation (by simp) (by rfl)
      exact atomClaim context .flowResult .flowResult (by rfl)
        (context.framework
          |>.antihermitian_generator_establishes_continuous_unitary_flow
            selectedProblem selectedSetup selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds flowRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.nuclearProblem]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact problemCertificate
  exact certifyRoute context .continuousUnitaryFlow flowRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem momentum_suppression_route_is_semantically_realized
    (context : SemanticContext T)
    (problemCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .nuclearProblem)
    (flowCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .continuousUnitaryFlow)
    (setup : context.framework.MomentumSuppressionSetup)
    (calculation : context.framework.MomentumSuppressionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .momentumSuppression := by
  have setupClaim := atomClaim context .suppressionSetup .suppressionSetup
    (by rfl) setup
  have calculationClaim := atomClaim context .suppressionCalculation
    .suppressionCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom suppressionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSuppressionSetup, .calculateMomentumSuppression,
        .deriveSuppressionResult, .retainMomentumSuppressionFormula]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSuppressionSetup
        .suppressionSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateMomentumSuppression
        .suppressionCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveSuppressionResult
        [.flowResult, .suppressionSetup, .suppressionCalculation]
          .suppressionResult (by decide)
      intro premises
      have selectedFlow := atomOfPremise context
        [.flowResult, .suppressionSetup, .suppressionCalculation] premises
          .flowResult .flowResult (by simp) (by rfl)
      have selectedSetup := atomOfPremise context
        [.flowResult, .suppressionSetup, .suppressionCalculation] premises
          .suppressionSetup .suppressionSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.flowResult, .suppressionSetup, .suppressionCalculation] premises
          .suppressionCalculation .suppressionCalculation (by simp) (by rfl)
      exact atomClaim context .suppressionResult .suppressionResult
        (by rfl)
        (context.framework
          |>.momentum_flow_suppresses_far_off_diagonal_matrix_elements
            selectedFlow selectedSetup selectedCalculation)
    · apply certifyPremiseAwareStep context .retainMomentumSuppressionFormula
        [.suppressionResult] .suppressionFormula (by decide)
      intro premises
      have selectedSuppression := atomOfPremise context
        [.suppressionResult] premises
          .suppressionResult .suppressionResult (by simp) (by rfl)
      exact atomClaim context .suppressionFormula
        .momentumSuppressionFormulaPackage (by rfl)
        (suppression_result_atom_retains_equation_six_formula_package
          context selectedSuppression)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds suppressionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.continuousUnitaryFlow, .nuclearProblem]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact flowCertificate
    · exact problemCertificate
  exact certifyRoute context .momentumSuppression suppressionRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem observable_preservation_route_is_semantically_realized
    (context : SemanticContext T)
    (problemCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .nuclearProblem)
    (flowCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .continuousUnitaryFlow)
    (setup : context.framework.ObservablePreservationSetup)
    (calculation : context.framework.ObservablePreservationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .observablePreservation := by
  have setupClaim := atomClaim context .observableSetup .observableSetup
    (by rfl) setup
  have calculationClaim := atomClaim context .observableCalculation
    .observableCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom observableRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateObservableSetup, .calculateObservablePreservation,
        .deriveObservableResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateObservableSetup
        .observableSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateObservablePreservation
        .observableCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveObservableResult
        [.flowResult, .observableSetup, .observableCalculation]
          .observableResult (by decide)
      intro premises
      have selectedFlow := atomOfPremise context
        [.flowResult, .observableSetup, .observableCalculation] premises
          .flowResult .flowResult (by simp) (by rfl)
      have selectedSetup := atomOfPremise context
        [.flowResult, .observableSetup, .observableCalculation] premises
          .observableSetup .observableSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.flowResult, .observableSetup, .observableCalculation] premises
          .observableCalculation .observableCalculation (by simp) (by rfl)
      exact atomClaim context .observableResult .observableResult (by rfl)
        (context.framework
          |>.unitarity_preserves_two_body_observables_with_numerical_confirmation
            selectedFlow selectedSetup selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds observableRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.continuousUnitaryFlow, .nuclearProblem]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact flowCertificate
    · exact problemCertificate
  exact certifyRoute context .observablePreservation observableRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem convergence_evidence_route_is_semantically_realized
    (context : SemanticContext T)
    (problemCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .nuclearProblem)
    (flowCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .continuousUnitaryFlow)
    (setup : context.framework.ConvergenceEvidenceSetup)
    (calculation : context.framework.ConvergenceEvidenceCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .convergenceEvidence := by
  have setupClaim := atomClaim context .convergenceSetup .convergenceSetup
    (by rfl) setup
  have calculationClaim := atomClaim context .convergenceCalculation
    .convergenceCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom convergenceRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateConvergenceSetup, .calculateConvergenceEvidence,
        .deriveConvergenceResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateConvergenceSetup
        .convergenceSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateConvergenceEvidence
        .convergenceCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveConvergenceResult
        [.flowResult, .convergenceSetup, .convergenceCalculation]
          .convergenceResult (by decide)
      intro premises
      have selectedFlow := atomOfPremise context
        [.flowResult, .convergenceSetup, .convergenceCalculation] premises
          .flowResult .flowResult (by simp) (by rfl)
      have selectedSetup := atomOfPremise context
        [.flowResult, .convergenceSetup, .convergenceCalculation] premises
          .convergenceSetup .convergenceSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.flowResult, .convergenceSetup, .convergenceCalculation] premises
          .convergenceCalculation .convergenceCalculation (by simp) (by rfl)
      exact atomClaim context .convergenceResult .convergenceResult (by rfl)
        (context.framework
          |>.eigenvalue_and_finite_basis_tests_support_improved_convergence
            selectedFlow selectedSetup selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds convergenceRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.continuousUnitaryFlow, .nuclearProblem]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact flowCertificate
    · exact problemCertificate
  exact certifyRoute context .convergenceEvidence convergenceRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem three_body_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (problemCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .nuclearProblem)
    (flowCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .continuousUnitaryFlow)
    (setup : context.framework.ThreeBodyScopeSetup)
    (assessment : context.framework.ThreeBodyScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .threeBodyScope := by
  have setupClaim := atomClaim context .scopeSetup .scopeSetup (by rfl) setup
  have assessmentClaim := atomClaim context .scopeAssessment .scopeAssessment
    (by rfl) assessment
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateScopeSetup, .assessThreeBodyScope, .deriveScopeResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateScopeSetup
        .scopeSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .assessThreeBodyScope
        .scopeAssessment (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context .deriveScopeResult
        [.flowResult, .scopeSetup, .scopeAssessment]
          .scopeResult (by decide)
      intro premises
      have selectedFlow := atomOfPremise context
        [.flowResult, .scopeSetup, .scopeAssessment] premises
          .flowResult .flowResult (by simp) (by rfl)
      have selectedSetup := atomOfPremise context
        [.flowResult, .scopeSetup, .scopeAssessment] premises
          .scopeSetup .scopeSetup (by simp) (by rfl)
      have selectedAssessment := atomOfPremise context
        [.flowResult, .scopeSetup, .scopeAssessment] premises
          .scopeAssessment .scopeAssessment (by simp) (by rfl)
      exact atomClaim context .scopeResult .scopeResult (by rfl)
        (context.framework
          |>.triton_running_exposes_the_omitted_three_body_contribution
            selectedFlow selectedSetup selectedAssessment)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.continuousUnitaryFlow, .nuclearProblem]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact flowCertificate
    · exact problemCertificate
  exact certifyRoute context .threeBodyScope scopeRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem complete_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (problemCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .nuclearProblem)
    (flowCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .continuousUnitaryFlow)
    (suppressionCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .momentumSuppression)
    (observableCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .observablePreservation)
    (convergenceCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .convergenceEvidence)
    (scopeCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .threeBodyScope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom [.assembleCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareStep context .assembleCompleteResult
      [.problemResult, .flowResult, .suppressionResult,
        .observableResult, .convergenceResult, .scopeResult]
      .completeResult (by decide)
    intro premises
    have selectedProblem := atomOfPremise context
      [.problemResult, .flowResult, .suppressionResult,
        .observableResult, .convergenceResult, .scopeResult]
      premises .problemResult .problemResult (by simp) (by rfl)
    have selectedFlow := atomOfPremise context
      [.problemResult, .flowResult, .suppressionResult,
        .observableResult, .convergenceResult, .scopeResult]
      premises .flowResult .flowResult (by simp) (by rfl)
    have selectedSuppression := atomOfPremise context
      [.problemResult, .flowResult, .suppressionResult,
        .observableResult, .convergenceResult, .scopeResult]
      premises .suppressionResult .suppressionResult (by simp) (by rfl)
    have selectedObservables := atomOfPremise context
      [.problemResult, .flowResult, .suppressionResult,
        .observableResult, .convergenceResult, .scopeResult]
      premises .observableResult .observableResult (by simp) (by rfl)
    have selectedConvergence := atomOfPremise context
      [.problemResult, .flowResult, .suppressionResult,
        .observableResult, .convergenceResult, .scopeResult]
      premises .convergenceResult .convergenceResult (by simp) (by rfl)
    have selectedScope := atomOfPremise context
      [.problemResult, .flowResult, .suppressionResult,
        .observableResult, .convergenceResult, .scopeResult]
      premises .scopeResult .scopeResult (by simp) (by rfl)
    exact atomClaim context .completeResult .completeResult (by rfl)
      (context.framework.complete_bogner_furnstahl_perry_2007_logic
        selectedProblem selectedFlow selectedSuppression selectedObservables
          selectedConvergence selectedScope)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.nuclearProblem, .continuousUnitaryFlow, .momentumSuppression,
        .observablePreservation, .convergenceEvidence, .threeBodyScope]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact problemCertificate
    · exact flowCertificate
    · exact suppressionCertificate
    · exact observableCertificate
    · exact convergenceCertificate
    · exact scopeCertificate
  exact certifyRoute context .completeAssessment completeRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (problemSetup : context.framework.NuclearProblemSetup)
    (problemAssessment : context.framework.NuclearProblemAssessment)
    (flowSetup : context.framework.UnitaryFlowSetup)
    (flowCalculation : context.framework.UnitaryFlowCalculation)
    (suppressionSetup : context.framework.MomentumSuppressionSetup)
    (suppressionCalculation :
      context.framework.MomentumSuppressionCalculation)
    (observableSetup : context.framework.ObservablePreservationSetup)
    (observableCalculation :
      context.framework.ObservablePreservationCalculation)
    (convergenceSetup : context.framework.ConvergenceEvidenceSetup)
    (convergenceCalculation :
      context.framework.ConvergenceEvidenceCalculation)
    (scopeSetup : context.framework.ThreeBodyScopeSetup)
    (scopeAssessment : context.framework.ThreeBodyScopeAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have problemCertificate :=
    nuclear_problem_route_is_semantically_realized
      context problemSetup problemAssessment
  have flowCertificate :=
    continuous_unitary_flow_route_is_semantically_realized
      context problemCertificate flowSetup flowCalculation
  have suppressionCertificate :=
    momentum_suppression_route_is_semantically_realized
      context problemCertificate flowCertificate suppressionSetup
        suppressionCalculation
  have observableCertificate :=
    observable_preservation_route_is_semantically_realized
      context problemCertificate flowCertificate observableSetup
        observableCalculation
  have convergenceCertificate :=
    convergence_evidence_route_is_semantically_realized
      context problemCertificate flowCertificate convergenceSetup
        convergenceCalculation
  have scopeCertificate :=
    three_body_scope_route_is_semantically_realized
      context problemCertificate flowCertificate scopeSetup scopeAssessment
  have completeCertificate :=
    complete_assessment_route_is_semantically_realized
      context problemCertificate flowCertificate suppressionCertificate
        observableCertificate convergenceCertificate scopeCertificate
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.nuclearProblem, .continuousUnitaryFlow, .momentumSuppression,
      .observablePreservation, .convergenceEvidence, .threeBodyScope,
      .completeAssessment]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact problemCertificate
  · exact flowCertificate
  · exact suppressionCertificate
  · exact observableCertificate
  · exact convergenceCertificate
  · exact scopeCertificate
  · exact completeCertificate

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (problemSetup : context.framework.NuclearProblemSetup)
    (problemAssessment : context.framework.NuclearProblemAssessment)
    (flowSetup : context.framework.UnitaryFlowSetup)
    (flowCalculation : context.framework.UnitaryFlowCalculation)
    (suppressionSetup : context.framework.MomentumSuppressionSetup)
    (suppressionCalculation :
      context.framework.MomentumSuppressionCalculation)
    (observableSetup : context.framework.ObservablePreservationSetup)
    (observableCalculation :
      context.framework.ObservablePreservationCalculation)
    (convergenceSetup : context.framework.ConvergenceEvidenceSetup)
    (convergenceCalculation :
      context.framework.ConvergenceEvidenceCalculation)
    (scopeSetup : context.framework.ThreeBodyScopeSetup)
    (scopeAssessment : context.framework.ThreeBodyScopeAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds :=
  all_routes_are_semantically_realizable context problemSetup
    problemAssessment flowSetup flowCalculation suppressionSetup
      suppressionCalculation observableSetup observableCalculation
        convergenceSetup convergenceCalculation scopeSetup scopeAssessment

end SemanticContext

end PhysicsLogic.Papers.BognerFurnstahlPerry2007
