import PhysicsLogic.Papers.Zerilli1970
import PhysicsLogic.Papers.Zerilli1970.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Zerilli 1970

Every source-map atom is interpreted by a paper-local proposition and every
route is certified through its substantive paper theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Zerilli1970

open PhysicsLogic.Logic

structure SemanticContext (T : ZerilliTypes) where
  framework : Framework T

namespace SemanticContext

variable {T : ZerilliTypes}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .inheritedSetup => context.framework.InheritedParitySetup
  | .establishedInheritedSetup =>
      context.framework.EstablishedInheritedParitySetup
  | .correctedSetup => context.framework.CorrectedEvenSystemLocalSetup
  | .correctedCalculation => context.framework.CorrectedEvenSystemCalculation
  | .establishedCorrectedSystem =>
      context.framework.EstablishedCorrectedEvenSystem
  | .transformationSetup => context.framework.TransformationLocalSetup
  | .transformationCalculation => context.framework.TransformationCalculation
  | .establishedTransformation => context.framework.EstablishedTransformation
  | .masterSetup => context.framework.EvenMasterLocalSetup
  | .masterCalculation => context.framework.EvenMasterCalculation
  | .printedEvenMasterEquationsTwoThroughFive =>
      context.framework.PrintedEvenMasterEquationsTwoThroughFive
  | .establishedMasterReduction =>
      context.framework.EstablishedEvenMasterReduction
  | .applicationSetup => context.framework.ApplicationScopeLocalSetup
  | .applicationExpectation =>
      context.framework.ApplicationExpectationCalculation
  | .scopeLimitation => context.framework.ApplicationScopeLimitation
  | .establishedApplicationScope =>
      context.framework.EstablishedApplicationScope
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
    {premiseIds : List ClaimId}
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup : argument.claimFormula? id = some (.atom atom)) :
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

theorem inherited_parity_setup_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.InheritedParitySetup) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom
      .inheritedParitySetup := by
  have setupClaim := atomClaim context .inheritedSetup .inheritedSetup
    (by rfl) setup
  have stepsSound :
      argument.StepsSound context.interpretAtom inheritedRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateInheritedSetup, .establishInheritedSetup]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .stateInheritedSetup
        .inheritedSetup (by decide) setupClaim
    · apply certifyPremiseAwareStep context .establishInheritedSetup
        [.inheritedSetup] .inheritedResult (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremise context premises .inheritedSetup
          .inheritedSetup (by simp) (by rfl)
      exact atomClaim context .inheritedResult
        .establishedInheritedSetup (by rfl)
          (context.framework
            |>.inherited_decomposition_selects_the_even_canonical_system
              selectedSetup)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds inheritedRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .inheritedParitySetup inheritedRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem corrected_even_system_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds correctedRoute))
    (localSetup : context.framework.CorrectedEvenSystemLocalSetup)
    (calculation : context.framework.CorrectedEvenSystemCalculation) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom
      .correctedEvenSystem := by
  have setupClaim := atomClaim context .correctedSetup .correctedSetup
    (by rfl) localSetup
  have calculationClaim := atomClaim context .correctedCalculation
    .correctedCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom correctedRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCorrectedSetup, .calculateCorrectedSystem,
        .establishCorrectedSystem]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateCorrectedSetup
        .correctedSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateCorrectedSystem
        .correctedCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .establishCorrectedSystem
        [.inheritedResult, .correctedSetup, .correctedCalculation]
          .correctedResult (by decide)
      intro premises
      have selectedInherited :=
        atomOfPremise context premises .inheritedResult
          .establishedInheritedSetup (by simp) (by rfl)
      have selectedLocalSetup :=
        atomOfPremise context premises .correctedSetup
          .correctedSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context premises .correctedCalculation
          .correctedCalculation (by simp) (by rfl)
      have selectedSetup :=
        context.framework
          |>.corrected_even_system_setup_of_inherited_and_local
            selectedInherited selectedLocalSetup
      exact atomClaim context .correctedResult
        .establishedCorrectedSystem (by rfl)
          (context.framework
            |>.corrected_equations_yield_a_consistent_coupled_even_system
              selectedSetup selectedCalculation)
  exact
    certifyRoute context .correctedEvenSystem correctedRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem transformation_construction_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds transformationRoute))
    (localSetup : context.framework.TransformationLocalSetup)
    (calculation : context.framework.TransformationCalculation) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom
      .transformationConstruction := by
  have setupClaim := atomClaim context .transformationSetup
    .transformationSetup (by rfl) localSetup
  have calculationClaim := atomClaim context .transformationCalculation
    .transformationCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom transformationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateTransformationSetup, .solveTransformation,
        .establishTransformation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateTransformationSetup
        .transformationSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .solveTransformation
        .transformationCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .establishTransformation
        [.correctedResult, .transformationSetup,
          .transformationCalculation]
          .transformationResult (by decide)
      intro premises
      have selectedCorrected :=
        atomOfPremise context premises .correctedResult
          .establishedCorrectedSystem (by simp) (by rfl)
      have selectedLocalSetup :=
        atomOfPremise context premises .transformationSetup
          .transformationSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context premises .transformationCalculation
          .transformationCalculation (by simp) (by rfl)
      have selectedSetup :=
        context.framework
          |>.transformation_setup_of_corrected_system_and_local
            selectedCorrected selectedLocalSetup
      exact atomClaim context .transformationResult
        .establishedTransformation (by rfl)
          (context.framework
            |>.solved_transformation_converts_the_coupled_system_to_master_variables
              selectedSetup selectedCalculation)
  exact
    certifyRoute context .transformationConstruction transformationRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem even_master_reduction_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds masterRoute))
    (localSetup : context.framework.EvenMasterLocalSetup)
    (calculation : context.framework.EvenMasterCalculation) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom
      .evenMasterReduction := by
  have setupClaim := atomClaim context .masterSetup .masterSetup
    (by rfl) localSetup
  have calculationClaim := atomClaim context .masterCalculation
    .masterCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom masterRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMasterSetup, .calculateEvenMasterEquation,
        .retainPrintedEvenMasterEquations, .establishMasterReduction]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateMasterSetup
        .masterSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateEvenMasterEquation
        .masterCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .retainPrintedEvenMasterEquations
        [.transformationResult, .masterSetup, .masterCalculation]
          .masterFormula (by decide)
      intro premises
      have selectedTransformation :=
        atomOfPremise context premises .transformationResult
          .establishedTransformation (by simp) (by rfl)
      have selectedLocalSetup :=
        atomOfPremise context premises .masterSetup
          .masterSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context premises .masterCalculation
          .masterCalculation (by simp) (by rfl)
      have selectedSetup :=
        context.framework
          |>.even_master_setup_of_transformation_and_local
            selectedTransformation selectedLocalSetup
      exact atomClaim context .masterFormula
        .printedEvenMasterEquationsTwoThroughFive (by rfl)
          (context.framework
            |>.even_master_calculation_retains_printed_equations_two_through_five
              selectedSetup selectedCalculation)
    · apply certifyPremiseAwareStep context .establishMasterReduction
        [.transformationResult, .masterSetup, .masterCalculation,
          .masterFormula]
          .masterResult (by decide)
      intro premises
      have selectedTransformation :=
        atomOfPremise context premises .transformationResult
          .establishedTransformation (by simp) (by rfl)
      have selectedLocalSetup :=
        atomOfPremise context premises .masterSetup
          .masterSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context premises .masterCalculation
          .masterCalculation (by simp) (by rfl)
      have selectedFormula :=
        atomOfPremise context premises .masterFormula
          .printedEvenMasterEquationsTwoThroughFive
            (by simp) (by rfl)
      have selectedSetup :=
        context.framework
          |>.even_master_setup_of_transformation_and_local
            selectedTransformation selectedLocalSetup
      exact atomClaim context .masterResult
        .establishedMasterReduction (by rfl)
          (context.framework
            |>.transformed_even_equations_have_a_single_effective_potential_form
              selectedSetup selectedCalculation selectedFormula)
  exact
    certifyRoute context .evenMasterReduction masterRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem application_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds applicationRoute))
    (localSetup : context.framework.ApplicationScopeLocalSetup)
    (expectation : context.framework.ApplicationExpectationCalculation)
    (limitation : context.framework.ApplicationScopeLimitation) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom
      .applicationScope := by
  have setupClaim := atomClaim context .applicationSetup .applicationSetup
    (by rfl) localSetup
  have expectationClaim := atomClaim context .applicationExpectation
    .applicationExpectation (by rfl) expectation
  have limitationClaim := atomClaim context .scopeLimitation
    .scopeLimitation (by rfl) limitation
  have stepsSound :
      argument.StepsSound context.interpretAtom applicationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateApplicationSetup, .stateApplicationExpectation,
        .retainScopeLimitation, .establishApplicationScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateApplicationSetup
        .applicationSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateApplicationExpectation
        .applicationExpectation (by decide) expectationClaim
    · exact certifyPremiseFreeStep context .retainScopeLimitation
        .scopeLimitation (by decide) limitationClaim
    · apply certifyPremiseAwareStep context .establishApplicationScope
        [.masterResult, .applicationSetup, .applicationExpectation,
          .scopeLimitation]
          .applicationResult (by decide)
      intro premises
      have selectedMaster :=
        atomOfPremise context premises .masterResult
          .establishedMasterReduction (by simp) (by rfl)
      have selectedLocalSetup :=
        atomOfPremise context premises .applicationSetup
          .applicationSetup (by simp) (by rfl)
      have selectedExpectation :=
        atomOfPremise context premises .applicationExpectation
          .applicationExpectation (by simp) (by rfl)
      have selectedLimitation :=
        atomOfPremise context premises .scopeLimitation
          .scopeLimitation (by simp) (by rfl)
      have selectedSetup :=
        context.framework
          |>.application_scope_setup_of_master_and_local
            selectedMaster selectedLocalSetup
      have selectedAssessment :=
        context.framework
          |>.application_scope_assessment_of_expectation_and_limitation
            selectedExpectation selectedLimitation
      exact atomClaim context .applicationResult
        .establishedApplicationScope (by rfl)
          (context.framework
            |>.master_equation_retains_transformational_and_application_scope
              selectedSetup selectedAssessment)
  exact
    certifyRoute context .applicationScope applicationRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem complete_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute)) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom
      .completeAssessment := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom [.combineCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareStep context .combineCompleteResult
      [.inheritedResult, .correctedResult, .transformationResult,
        .masterResult, .applicationResult]
      .completeResult (by decide)
    intro premises
    have selectedInherited :=
      atomOfPremise context premises .inheritedResult
        .establishedInheritedSetup (by simp) (by rfl)
    have selectedCorrected :=
      atomOfPremise context premises .correctedResult
        .establishedCorrectedSystem (by simp) (by rfl)
    have selectedTransformation :=
      atomOfPremise context premises .transformationResult
        .establishedTransformation (by simp) (by rfl)
    have selectedMaster :=
      atomOfPremise context premises .masterResult
        .establishedMasterReduction (by simp) (by rfl)
    have selectedApplication :=
      atomOfPremise context premises .applicationResult
        .establishedApplicationScope (by simp) (by rfl)
    exact atomClaim context .completeResult .completeResult (by rfl)
      (context.framework.complete_zerilli_1970_logic
        selectedInherited selectedCorrected selectedTransformation
          selectedMaster selectedApplication)
  exact
    certifyRoute context .completeAssessment completeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (inheritedSetup : context.framework.InheritedParitySetup)
    (correctedLocalSetup :
      context.framework.CorrectedEvenSystemLocalSetup)
    (correctedCalculation :
      context.framework.CorrectedEvenSystemCalculation)
    (transformationLocalSetup :
      context.framework.TransformationLocalSetup)
    (transformationCalculation :
      context.framework.TransformationCalculation)
    (masterLocalSetup : context.framework.EvenMasterLocalSetup)
    (masterCalculation : context.framework.EvenMasterCalculation)
    (applicationLocalSetup :
      context.framework.ApplicationScopeLocalSetup)
    (applicationExpectation :
      context.framework.ApplicationExpectationCalculation)
    (scopeLimitation : context.framework.ApplicationScopeLimitation) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have inherited :=
    context.inherited_parity_setup_route_is_semantically_realized
      inheritedSetup
  have correctedDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds correctedRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.inheritedParitySetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact inherited
  have corrected :=
    context.corrected_even_system_route_is_semantically_realized
      correctedDependencies correctedLocalSetup correctedCalculation
  have transformationDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds transformationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.correctedEvenSystem, .inheritedParitySetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact corrected
    · exact inherited
  have transformation :=
    context.transformation_construction_route_is_semantically_realized
      transformationDependencies transformationLocalSetup
        transformationCalculation
  have masterDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds masterRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.transformationConstruction, .correctedEvenSystem,
        .inheritedParitySetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact transformation
    · exact corrected
    · exact inherited
  have master :=
    context.even_master_reduction_route_is_semantically_realized
      masterDependencies masterLocalSetup masterCalculation
  have applicationDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds applicationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.evenMasterReduction, .transformationConstruction,
        .correctedEvenSystem, .inheritedParitySetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact master
    · exact transformation
    · exact corrected
    · exact inherited
  have application :=
    context.application_scope_route_is_semantically_realized
      applicationDependencies applicationLocalSetup applicationExpectation
        scopeLimitation
  have completeDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.inheritedParitySetup, .correctedEvenSystem,
        .transformationConstruction, .evenMasterReduction,
        .applicationScope]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact inherited
    · exact corrected
    · exact transformation
    · exact master
    · exact application
  have complete :=
    context.complete_assessment_route_is_semantically_realized
      completeDependencies
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.inheritedParitySetup, .correctedEvenSystem,
      .transformationConstruction, .evenMasterReduction,
      .applicationScope, .completeAssessment]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact inherited
  · exact corrected
  · exact transformation
  · exact master
  · exact application
  · exact complete

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.Zerilli1970
