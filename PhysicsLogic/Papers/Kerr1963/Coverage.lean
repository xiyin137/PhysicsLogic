import PhysicsLogic.Papers.Kerr1963
import PhysicsLogic.Papers.Kerr1963.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Kerr 1963

Every source atom receives paper-local proposition-valued semantics. Every
declared route is certified through a substantive theorem in the primary
paper module.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Kerr1963

open PhysicsLogic.Logic

structure SemanticContext (T : KerrTypes) where
  framework : Framework T

namespace SemanticContext

variable {T : KerrTypes}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .algebraicallySpecialSetup =>
      context.framework.AlgebraicallySpecialSetup
  | .nullTetradAnsatzCalculation =>
      context.framework.NullTetradAnsatzCalculation
  | .divergingTwistingAnsatz =>
      context.framework.EstablishedDivergingTwistingAnsatz
  | .choiceAFieldEquationSetup =>
      context.framework.ChoiceAFieldEquationLocalSetup
  | .choiceAFieldEquationCalculation =>
      context.framework.ChoiceAFieldEquationCalculation
  | .choiceAAndMasslessBranch =>
      context.framework.EstablishedChoiceAAndMasslessBranch
  | .massiveIntegrabilitySetup =>
      context.framework.MassiveIntegrabilityLocalSetup
  | .massiveIntegrabilityCalculation =>
      context.framework.MassiveIntegrabilityCalculation
  | .massiveIntegrabilityReduction =>
      context.framework.EstablishedMassiveIntegrabilityReduction
  | .degenerateBranchSetup => context.framework.DegenerateBranchLocalSetup
  | .degenerateBranchCalculation =>
      context.framework.DegenerateBranchCalculation
  | .degenerateBranchReduction =>
      context.framework.EstablishedDegenerateBranchReduction
  | .stationaryAxisymmetricSetup =>
      context.framework.StationaryAxisymmetricLocalSetup
  | .stationaryAxisymmetricCalculation =>
      context.framework.StationaryAxisymmetricCalculation
  | .stationaryAxisymmetricVacuumMetric =>
      context.framework.EstablishedStationaryAxisymmetricVacuumMetric
  | .stationaryLineElementFormula =>
      context.framework.StationaryLineElementFormulaAt
  | .asymptoticAnalyticSetup =>
      context.framework.AsymptoticAnalyticLocalSetup
  | .asymptoticAnalyticCalculation =>
      context.framework.AsymptoticAnalyticCalculation
  | .asymptoticAndAnalyticScope =>
      context.framework.EstablishedAsymptoticAndAnalyticScope
  | .equationFiveSourceFormulaPackage =>
      context.framework.EquationFiveSourceFormulaPackageAt
  | .physicalIdentificationSetup =>
      context.framework.PhysicalIdentificationLocalSetup
  | .physicalIdentificationCalculation =>
      context.framework.PhysicalIdentificationCalculation
  | .qualifiedPhysicalIdentification =>
      context.framework.EstablishedQualifiedPhysicalIdentification
  | .completeScopedResult => context.framework.CompleteScopedResult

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

/--
The checked stationary-result atom retains the displayed line element before
the source map projects it as a distinct route output.
-/
theorem stationary_result_atom_retains_displayed_line_element_formula
    (context : SemanticContext T)
    (stationary :
      context.interpretAtom .stationaryAxisymmetricVacuumMetric) :
    context.framework.StationaryLineElementFormulaAt := by
  change
    context.framework.EstablishedStationaryAxisymmetricVacuumMetric
    at stationary
  exact context.framework
    |>.stationary_metric_retains_displayed_line_element_formula stationary

/--
The asymptotic-result atom retains Kerr's full equation-(5) Kerr-Schild
line-element and one-form formula beside the quartic radial relation.
-/
theorem asymptotic_result_atom_retains_equation_five_kerr_schild_formula
    (context : SemanticContext T)
    (asymptotic : context.interpretAtom .asymptoticAndAnalyticScope) :
    context.framework.EquationFiveAsymptoticKerrSchildFormulaAt := by
  change context.framework.EstablishedAsymptoticAndAnalyticScope at asymptotic
  exact
    context.framework
      |>.asymptotic_scope_retains_equation_five_kerr_schild_formula
        asymptotic

/--
The checked asymptotic-result atom retains the complete equation-(5) source
package before the source map projects it as a distinct route output.
-/
theorem asymptotic_result_atom_retains_equation_five_source_formula_package
    (context : SemanticContext T)
    (asymptotic : context.interpretAtom .asymptoticAndAnalyticScope) :
    context.framework.EquationFiveSourceFormulaPackageAt := by
  change context.framework.EstablishedAsymptoticAndAnalyticScope at asymptotic
  exact context.framework
    |>.asymptotic_scope_retains_equation_five_source_formula_package
      asymptotic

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

theorem diverging_twisting_ansatz_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.AlgebraicallySpecialSetup)
    (calculation : context.framework.NullTetradAnsatzCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .divergingTwistingAnsatz := by
  have setupClaim := atomClaim context .algebraicSetup
    .algebraicallySpecialSetup (by rfl) setup
  have calculationClaim := atomClaim context .tetradCalculation
    .nullTetradAnsatzCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom ansatzRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateAlgebraicSetup, .supplyTetradCalculation, .deriveAnsatzResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateAlgebraicSetup
        .algebraicSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyTetradCalculation
        .tetradCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveAnsatzResult
        [.algebraicSetup, .tetradCalculation]
          .ansatzResult (by decide)
      intro premises
      have selectedSetup := atomOfPremise context
        [.algebraicSetup, .tetradCalculation] premises
          .algebraicSetup .algebraicallySpecialSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.algebraicSetup, .tetradCalculation] premises
          .tetradCalculation .nullTetradAnsatzCalculation
            (by simp) (by rfl)
      exact atomClaim context .ansatzResult .divergingTwistingAnsatz
        (by rfl)
        (context.framework
          |>.null_tetrad_calculation_establishes_diverging_twisting_ansatz
            selectedSetup selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds ansatzRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .divergingTwistingAnsatz ansatzRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem choice_a_massless_route_is_semantically_realized
    (context : SemanticContext T)
    (ansatzCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .divergingTwistingAnsatz)
    (setup : context.framework.ChoiceAFieldEquationLocalSetup)
    (calculation : context.framework.ChoiceAFieldEquationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .choiceAAndMasslessBranch := by
  have setupClaim := atomClaim context .choiceASetup
    .choiceAFieldEquationSetup (by rfl) setup
  have calculationClaim := atomClaim context .choiceACalculation
    .choiceAFieldEquationCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom choiceARoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateChoiceASetup, .supplyChoiceACalculation, .deriveChoiceAResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateChoiceASetup
        .choiceASetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyChoiceACalculation
        .choiceACalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveChoiceAResult
        [.ansatzResult, .choiceASetup, .choiceACalculation]
          .choiceAResult (by decide)
      intro premises
      have selectedAnsatz := atomOfPremise context
        [.ansatzResult, .choiceASetup, .choiceACalculation] premises
          .ansatzResult .divergingTwistingAnsatz (by simp) (by rfl)
      have selectedLocalSetup := atomOfPremise context
        [.ansatzResult, .choiceASetup, .choiceACalculation] premises
          .choiceASetup .choiceAFieldEquationSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.ansatzResult, .choiceASetup, .choiceACalculation] premises
          .choiceACalculation .choiceAFieldEquationCalculation
            (by simp) (by rfl)
      have selectedSetup : context.framework.ChoiceAFieldEquationSetup :=
        ⟨selectedAnsatz, selectedLocalSetup⟩
      exact atomClaim context .choiceAResult .choiceAAndMasslessBranch
        (by rfl)
        (context.framework
          |>.choice_a_calculation_retains_conditional_massless_classification
            selectedSetup selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds choiceARoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.divergingTwistingAnsatz]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact ansatzCertificate
  exact certifyRoute context .choiceAAndMasslessBranch choiceARoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem massive_integrability_route_is_semantically_realized
    (context : SemanticContext T)
    (ansatzCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .divergingTwistingAnsatz)
    (choiceACertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .choiceAAndMasslessBranch)
    (setup : context.framework.MassiveIntegrabilityLocalSetup)
    (calculation : context.framework.MassiveIntegrabilityCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .massiveIntegrability := by
  have setupClaim := atomClaim context .massiveSetup
    .massiveIntegrabilitySetup (by rfl) setup
  have calculationClaim := atomClaim context .massiveCalculation
    .massiveIntegrabilityCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom massiveRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMassiveSetup, .supplyMassiveCalculation, .deriveMassiveResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateMassiveSetup
        .massiveSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyMassiveCalculation
        .massiveCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveMassiveResult
        [.choiceAResult, .massiveSetup, .massiveCalculation]
          .massiveResult (by decide)
      intro premises
      have selectedChoiceA := atomOfPremise context
        [.choiceAResult, .massiveSetup, .massiveCalculation] premises
          .choiceAResult .choiceAAndMasslessBranch (by simp) (by rfl)
      have selectedLocalSetup := atomOfPremise context
        [.choiceAResult, .massiveSetup, .massiveCalculation] premises
          .massiveSetup .massiveIntegrabilitySetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.choiceAResult, .massiveSetup, .massiveCalculation] premises
          .massiveCalculation .massiveIntegrabilityCalculation
            (by simp) (by rfl)
      have selectedSetup : context.framework.MassiveIntegrabilitySetup :=
        ⟨selectedChoiceA, selectedLocalSetup⟩
      exact atomClaim context .massiveResult .massiveIntegrabilityReduction
        (by rfl)
        (context.framework
          |>.nonzero_mass_conditions_establish_integrability_reduction
            selectedSetup selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds massiveRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.choiceAAndMasslessBranch, .divergingTwistingAnsatz]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact choiceACertificate
    · exact ansatzCertificate
  exact certifyRoute context .massiveIntegrability massiveRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem degenerate_branch_route_is_semantically_realized
    (context : SemanticContext T)
    (ansatzCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .divergingTwistingAnsatz)
    (choiceACertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .choiceAAndMasslessBranch)
    (setup : context.framework.DegenerateBranchLocalSetup)
    (calculation : context.framework.DegenerateBranchCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .degenerateBranch := by
  have setupClaim := atomClaim context .degenerateSetup
    .degenerateBranchSetup (by rfl) setup
  have calculationClaim := atomClaim context .degenerateCalculation
    .degenerateBranchCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom degenerateRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateDegenerateSetup, .supplyDegenerateCalculation,
        .deriveDegenerateResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateDegenerateSetup
        .degenerateSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyDegenerateCalculation
        .degenerateCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveDegenerateResult
        [.choiceAResult, .degenerateSetup, .degenerateCalculation]
          .degenerateResult (by decide)
      intro premises
      have selectedChoiceA := atomOfPremise context
        [.choiceAResult, .degenerateSetup, .degenerateCalculation]
        premises .choiceAResult .choiceAAndMasslessBranch
          (by simp) (by rfl)
      have selectedLocalSetup := atomOfPremise context
        [.choiceAResult, .degenerateSetup, .degenerateCalculation]
        premises .degenerateSetup .degenerateBranchSetup
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.choiceAResult, .degenerateSetup, .degenerateCalculation]
        premises .degenerateCalculation .degenerateBranchCalculation
          (by simp) (by rfl)
      have selectedSetup : context.framework.DegenerateBranchSetup :=
        ⟨selectedChoiceA, selectedLocalSetup⟩
      exact atomClaim context .degenerateResult .degenerateBranchReduction
        (by rfl)
        (context.framework
          |>.vanishing_branch_data_establishes_reduced_equations_and_killing_rule
            selectedSetup selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds degenerateRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.choiceAAndMasslessBranch, .divergingTwistingAnsatz]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact choiceACertificate
    · exact ansatzCertificate
  exact certifyRoute context .degenerateBranch degenerateRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem stationary_metric_route_is_semantically_realized
    (context : SemanticContext T)
    (ansatzCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .divergingTwistingAnsatz)
    (choiceACertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .choiceAAndMasslessBranch)
    (degenerateCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .degenerateBranch)
    (setup : context.framework.StationaryAxisymmetricLocalSetup)
    (calculation : context.framework.StationaryAxisymmetricCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .stationaryAxisymmetricMetric := by
  have setupClaim := atomClaim context .stationarySetup
    .stationaryAxisymmetricSetup (by rfl) setup
  have calculationClaim := atomClaim context .stationaryCalculation
    .stationaryAxisymmetricCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom stationaryRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateStationarySetup, .supplyStationaryCalculation,
        .deriveStationaryResult, .retainStationaryLineElementFormula]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateStationarySetup
        .stationarySetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyStationaryCalculation
        .stationaryCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveStationaryResult
        [.degenerateResult, .stationarySetup, .stationaryCalculation]
          .stationaryResult (by decide)
      intro premises
      have selectedDegenerate := atomOfPremise context
        [.degenerateResult, .stationarySetup, .stationaryCalculation]
        premises .degenerateResult .degenerateBranchReduction
          (by simp) (by rfl)
      have selectedLocalSetup := atomOfPremise context
        [.degenerateResult, .stationarySetup, .stationaryCalculation]
        premises .stationarySetup .stationaryAxisymmetricSetup
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.degenerateResult, .stationarySetup, .stationaryCalculation]
        premises .stationaryCalculation .stationaryAxisymmetricCalculation
          (by simp) (by rfl)
      have selectedSetup : context.framework.StationaryAxisymmetricSetup :=
        ⟨selectedDegenerate, selectedLocalSetup⟩
      exact atomClaim context .stationaryResult
        .stationaryAxisymmetricVacuumMetric (by rfl)
        (context.framework
          |>.stationary_axisymmetric_specialization_establishes_exact_vacuum_metric
            selectedSetup selectedCalculation)
    · apply certifyPremiseAwareStep context
        .retainStationaryLineElementFormula [.stationaryResult]
          .stationaryFormula (by decide)
      intro premises
      have stationary := atomOfPremise context [.stationaryResult]
        premises .stationaryResult .stationaryAxisymmetricVacuumMetric
          (by simp) (by rfl)
      exact atomClaim context .stationaryFormula
        .stationaryLineElementFormula (by rfl)
          (stationary_result_atom_retains_displayed_line_element_formula
            context stationary)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds stationaryRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.degenerateBranch, .choiceAAndMasslessBranch,
        .divergingTwistingAnsatz]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact degenerateCertificate
    · exact choiceACertificate
    · exact ansatzCertificate
  exact certifyRoute context .stationaryAxisymmetricMetric
    stationaryRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem asymptotic_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (ansatzCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .divergingTwistingAnsatz)
    (choiceACertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .choiceAAndMasslessBranch)
    (degenerateCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .degenerateBranch)
    (stationaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .stationaryAxisymmetricMetric)
    (setup : context.framework.AsymptoticAnalyticLocalSetup)
    (calculation : context.framework.AsymptoticAnalyticCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .asymptoticAnalyticScope := by
  have setupClaim := atomClaim context .asymptoticSetup
    .asymptoticAnalyticSetup (by rfl) setup
  have calculationClaim := atomClaim context .asymptoticCalculation
    .asymptoticAnalyticCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom asymptoticRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateAsymptoticSetup, .supplyAsymptoticCalculation,
        .deriveAsymptoticResult, .retainEquationFiveSourceFormulaPackage]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateAsymptoticSetup
        .asymptoticSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyAsymptoticCalculation
        .asymptoticCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveAsymptoticResult
        [.stationaryResult, .asymptoticSetup, .asymptoticCalculation]
          .asymptoticResult (by decide)
      intro premises
      have selectedStationary := atomOfPremise context
        [.stationaryResult, .asymptoticSetup, .asymptoticCalculation]
        premises .stationaryResult .stationaryAxisymmetricVacuumMetric
          (by simp) (by rfl)
      have selectedLocalSetup := atomOfPremise context
        [.stationaryResult, .asymptoticSetup, .asymptoticCalculation]
        premises .asymptoticSetup .asymptoticAnalyticSetup
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.stationaryResult, .asymptoticSetup, .asymptoticCalculation]
        premises .asymptoticCalculation .asymptoticAnalyticCalculation
          (by simp) (by rfl)
      have selectedSetup : context.framework.AsymptoticAnalyticSetup :=
        ⟨selectedStationary, selectedLocalSetup⟩
      exact atomClaim context .asymptoticResult .asymptoticAndAnalyticScope
        (by rfl)
        (context.framework
          |>.asymptotic_transformation_establishes_flatness_and_ring_scope
            selectedSetup selectedCalculation)
    · apply certifyPremiseAwareStep context
        .retainEquationFiveSourceFormulaPackage [.asymptoticResult]
          .asymptoticFormula (by decide)
      intro premises
      have asymptotic := atomOfPremise context [.asymptoticResult]
        premises .asymptoticResult .asymptoticAndAnalyticScope
          (by simp) (by rfl)
      exact atomClaim context .asymptoticFormula
        .equationFiveSourceFormulaPackage (by rfl)
          (asymptotic_result_atom_retains_equation_five_source_formula_package
            context asymptotic)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds asymptoticRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.stationaryAxisymmetricMetric, .degenerateBranch,
        .choiceAAndMasslessBranch, .divergingTwistingAnsatz]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact stationaryCertificate
    · exact degenerateCertificate
    · exact choiceACertificate
    · exact ansatzCertificate
  exact certifyRoute context .asymptoticAnalyticScope
    asymptoticRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem physical_identification_route_is_semantically_realized
    (context : SemanticContext T)
    (ansatzCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .divergingTwistingAnsatz)
    (choiceACertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .choiceAAndMasslessBranch)
    (degenerateCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .degenerateBranch)
    (stationaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .stationaryAxisymmetricMetric)
    (asymptoticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .asymptoticAnalyticScope)
    (setup : context.framework.PhysicalIdentificationLocalSetup)
    (calculation : context.framework.PhysicalIdentificationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .physicalIdentification := by
  have setupClaim := atomClaim context .identificationSetup
    .physicalIdentificationSetup (by rfl) setup
  have calculationClaim := atomClaim context .identificationCalculation
    .physicalIdentificationCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom identificationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateIdentificationSetup, .supplyIdentificationCalculation,
        .deriveIdentificationResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateIdentificationSetup
        .identificationSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyIdentificationCalculation
        .identificationCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveIdentificationResult
        [.asymptoticResult, .identificationSetup,
          .identificationCalculation]
          .identificationResult (by decide)
      intro premises
      have selectedAsymptotic := atomOfPremise context
        [.asymptoticResult, .identificationSetup,
          .identificationCalculation]
        premises .asymptoticResult .asymptoticAndAnalyticScope
          (by simp) (by rfl)
      have selectedLocalSetup := atomOfPremise context
        [.asymptoticResult, .identificationSetup,
          .identificationCalculation]
        premises .identificationSetup .physicalIdentificationSetup
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.asymptoticResult, .identificationSetup,
          .identificationCalculation]
        premises .identificationCalculation .physicalIdentificationCalculation
          (by simp) (by rfl)
      have selectedSetup : context.framework.PhysicalIdentificationSetup :=
        ⟨selectedAsymptotic, selectedLocalSetup⟩
      exact atomClaim context .identificationResult
        .qualifiedPhysicalIdentification (by rfl)
        (context.framework
          |>.eih_comparison_identifies_mass_and_spin_with_qualified_scope
            selectedSetup selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds identificationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.asymptoticAnalyticScope, .stationaryAxisymmetricMetric,
        .degenerateBranch, .choiceAAndMasslessBranch,
        .divergingTwistingAnsatz]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact asymptoticCertificate
    · exact stationaryCertificate
    · exact degenerateCertificate
    · exact choiceACertificate
    · exact ansatzCertificate
  exact certifyRoute context .physicalIdentification
    identificationRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem complete_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (ansatzCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .divergingTwistingAnsatz)
    (choiceACertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .choiceAAndMasslessBranch)
    (massiveCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .massiveIntegrability)
    (degenerateCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .degenerateBranch)
    (stationaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .stationaryAxisymmetricMetric)
    (asymptoticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .asymptoticAnalyticScope)
    (identificationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .physicalIdentification) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom [.combineCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareStep context .combineCompleteResult
      [.ansatzResult, .choiceAResult, .massiveResult, .degenerateResult,
        .stationaryResult, .asymptoticResult, .identificationResult]
      .completeResult (by decide)
    intro premises
    have selectedAnsatz := atomOfPremise context
      [.ansatzResult, .choiceAResult, .massiveResult, .degenerateResult,
        .stationaryResult, .asymptoticResult, .identificationResult]
      premises .ansatzResult .divergingTwistingAnsatz (by simp) (by rfl)
    have selectedChoiceA := atomOfPremise context
      [.ansatzResult, .choiceAResult, .massiveResult, .degenerateResult,
        .stationaryResult, .asymptoticResult, .identificationResult]
      premises .choiceAResult .choiceAAndMasslessBranch (by simp) (by rfl)
    have selectedMassive := atomOfPremise context
      [.ansatzResult, .choiceAResult, .massiveResult, .degenerateResult,
        .stationaryResult, .asymptoticResult, .identificationResult]
      premises .massiveResult .massiveIntegrabilityReduction
        (by simp) (by rfl)
    have selectedDegenerate := atomOfPremise context
      [.ansatzResult, .choiceAResult, .massiveResult, .degenerateResult,
        .stationaryResult, .asymptoticResult, .identificationResult]
      premises .degenerateResult .degenerateBranchReduction
        (by simp) (by rfl)
    have selectedStationary := atomOfPremise context
      [.ansatzResult, .choiceAResult, .massiveResult, .degenerateResult,
        .stationaryResult, .asymptoticResult, .identificationResult]
      premises .stationaryResult .stationaryAxisymmetricVacuumMetric
        (by simp) (by rfl)
    have selectedAsymptotic := atomOfPremise context
      [.ansatzResult, .choiceAResult, .massiveResult, .degenerateResult,
        .stationaryResult, .asymptoticResult, .identificationResult]
      premises .asymptoticResult .asymptoticAndAnalyticScope
        (by simp) (by rfl)
    have selectedIdentification := atomOfPremise context
      [.ansatzResult, .choiceAResult, .massiveResult, .degenerateResult,
        .stationaryResult, .asymptoticResult, .identificationResult]
      premises .identificationResult .qualifiedPhysicalIdentification
        (by simp) (by rfl)
    exact atomClaim context .completeResult .completeScopedResult (by rfl)
      (context.framework.independent_routes_establish_complete_scoped_result
        selectedAnsatz selectedChoiceA selectedMassive selectedDegenerate
          selectedStationary selectedAsymptotic selectedIdentification)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.divergingTwistingAnsatz, .choiceAAndMasslessBranch,
        .massiveIntegrability, .degenerateBranch,
        .stationaryAxisymmetricMetric, .asymptoticAnalyticScope,
        .physicalIdentification]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ansatzCertificate
    · exact choiceACertificate
    · exact massiveCertificate
    · exact degenerateCertificate
    · exact stationaryCertificate
    · exact asymptoticCertificate
    · exact identificationCertificate
  exact certifyRoute context .completeAssessment completeRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (algebraicSetup : context.framework.AlgebraicallySpecialSetup)
    (tetradCalculation : context.framework.NullTetradAnsatzCalculation)
    (choiceASetup : context.framework.ChoiceAFieldEquationLocalSetup)
    (choiceACalculation : context.framework.ChoiceAFieldEquationCalculation)
    (massiveSetup : context.framework.MassiveIntegrabilityLocalSetup)
    (massiveCalculation : context.framework.MassiveIntegrabilityCalculation)
    (degenerateSetup : context.framework.DegenerateBranchLocalSetup)
    (degenerateCalculation : context.framework.DegenerateBranchCalculation)
    (stationarySetup : context.framework.StationaryAxisymmetricLocalSetup)
    (stationaryCalculation :
      context.framework.StationaryAxisymmetricCalculation)
    (asymptoticSetup : context.framework.AsymptoticAnalyticLocalSetup)
    (asymptoticCalculation : context.framework.AsymptoticAnalyticCalculation)
    (identificationSetup : context.framework.PhysicalIdentificationLocalSetup)
    (identificationCalculation :
      context.framework.PhysicalIdentificationCalculation) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have ansatzCertificate :=
    diverging_twisting_ansatz_route_is_semantically_realized
      context algebraicSetup tetradCalculation
  have choiceACertificate :=
    choice_a_massless_route_is_semantically_realized
      context ansatzCertificate choiceASetup choiceACalculation
  have massiveCertificate :=
    massive_integrability_route_is_semantically_realized
      context ansatzCertificate choiceACertificate massiveSetup
        massiveCalculation
  have degenerateCertificate :=
    degenerate_branch_route_is_semantically_realized
      context ansatzCertificate choiceACertificate degenerateSetup
        degenerateCalculation
  have stationaryCertificate :=
    stationary_metric_route_is_semantically_realized
      context ansatzCertificate choiceACertificate degenerateCertificate
        stationarySetup stationaryCalculation
  have asymptoticCertificate :=
    asymptotic_scope_route_is_semantically_realized
      context ansatzCertificate choiceACertificate degenerateCertificate
        stationaryCertificate asymptoticSetup asymptoticCalculation
  have identificationCertificate :=
    physical_identification_route_is_semantically_realized
      context ansatzCertificate choiceACertificate degenerateCertificate
        stationaryCertificate asymptoticCertificate identificationSetup
          identificationCalculation
  have completeCertificate :=
    complete_assessment_route_is_semantically_realized
      context ansatzCertificate choiceACertificate massiveCertificate
        degenerateCertificate stationaryCertificate asymptoticCertificate
          identificationCertificate
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.divergingTwistingAnsatz, .choiceAAndMasslessBranch,
      .massiveIntegrability, .degenerateBranch,
      .stationaryAxisymmetricMetric, .asymptoticAnalyticScope,
      .physicalIdentification, .completeAssessment]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ansatzCertificate
  · exact choiceACertificate
  · exact massiveCertificate
  · exact degenerateCertificate
  · exact stationaryCertificate
  · exact asymptoticCertificate
  · exact identificationCertificate
  · exact completeCertificate

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (algebraicSetup : context.framework.AlgebraicallySpecialSetup)
    (tetradCalculation : context.framework.NullTetradAnsatzCalculation)
    (choiceASetup : context.framework.ChoiceAFieldEquationLocalSetup)
    (choiceACalculation : context.framework.ChoiceAFieldEquationCalculation)
    (massiveSetup : context.framework.MassiveIntegrabilityLocalSetup)
    (massiveCalculation : context.framework.MassiveIntegrabilityCalculation)
    (degenerateSetup : context.framework.DegenerateBranchLocalSetup)
    (degenerateCalculation : context.framework.DegenerateBranchCalculation)
    (stationarySetup : context.framework.StationaryAxisymmetricLocalSetup)
    (stationaryCalculation :
      context.framework.StationaryAxisymmetricCalculation)
    (asymptoticSetup : context.framework.AsymptoticAnalyticLocalSetup)
    (asymptoticCalculation : context.framework.AsymptoticAnalyticCalculation)
    (identificationSetup : context.framework.PhysicalIdentificationLocalSetup)
    (identificationCalculation :
      context.framework.PhysicalIdentificationCalculation) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds :=
  all_routes_are_semantically_realizable context algebraicSetup
    tetradCalculation choiceASetup choiceACalculation massiveSetup
      massiveCalculation degenerateSetup degenerateCalculation
        stationarySetup stationaryCalculation asymptoticSetup
          asymptoticCalculation identificationSetup identificationCalculation

end SemanticContext

end PhysicsLogic.Papers.Kerr1963
