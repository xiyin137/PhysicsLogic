import PhysicsLogic.Papers.Weinberg1987
import PhysicsLogic.Papers.Weinberg1987.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Weinberg 1987

Every source-map atom is interpreted by paper-local proposition-valued
semantics, and each of the seven declared routes has a checked realization
theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Weinberg1987

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : CosmologicalConstantTypes) where
  framework : AnthropicBoundFramework T

namespace SemanticContext

variable {T : CosmologicalConstantTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .modelAndSelectionSetup =>
      context.framework.ModelScope ∧
        context.framework.SelectedWorldConditioned
  | .conditioningInputs =>
      context.framework.CorrectConditioning ∧
        context.framework.SelectionBoundSound
  | .boundSystemCriterion =>
      context.framework.BoundSystemSelectionCriterion
  | .selectionConclusion =>
      context.framework.SelectionConclusion
  | .sphericalCollapseSetup =>
      context.framework.SphericalCollapseSetup
  | .nonlinearCollapseCalculation =>
      context.framework.NonlinearCollapseCalculation
  | .nonlinearCollapseBound =>
      context.framework.EstablishedNonlinearSphericalCollapse
  | .perturbationDistributionSetup =>
      context.framework.PerturbationDistributionSetup
  | .maximumStrengthBoundCalculation =>
      context.framework.MaximumStrengthAnthropicBoundCalculation
  | .maximumStrengthAnthropicCap =>
      context.framework.MaximumStrengthAnthropicCapConclusion
  | .linearAnalysisCalculation =>
      context.framework.LinearAnalysisCalculation
  | .linearThresholdMismatch =>
      context.framework.LinearComparisonConclusion
  | .highRedshiftSetup =>
      context.framework.HighRedshiftObservationSetup ∧
        context.framework.observedRedshift
          context.framework.selectedObservation = quasarRedshift
  | .collapseTimeRedshiftCalculation =>
      context.framework.CollapseTimeRedshiftCalculation
  | .quasarNumericalEvaluation =>
      context.framework.QuasarNumericalEvaluation
  | .quasarEmpiricalBound =>
      context.framework.QuasarEmpiricalBoundConclusion
  | .intrinsicVacuumDistributionAssumption =>
      context.framework.IntrinsicVacuumDistributionAssumption
  | .smoothDistributionSetup =>
      context.framework.SmoothDistributionSetup
  | .nearBoundExpectationBridge =>
      context.framework.NearBoundExpectationBridge
  | .nearBoundExpectation =>
      context.framework.NearBoundExpectationConclusion
  | .phenomenologicalBenefitCalculation =>
      context.framework.PhenomenologicalBenefitCalculation
  | .distributionAndBenefitConclusion =>
      context.framework.DistributionAndBenefitConclusion
  | .explanatoryFailureInputs =>
      context.framework.ExplanatoryFailureBridge ∧
        context.framework.GalaxyCountChallenge ∧
          context.framework.HigherRedshiftChallenge
  | .conditionalExplanatoryFailure =>
      context.framework.ConditionalExplanatoryFailure
  | .qualifiedScope =>
      context.framework.QualifiedScope
  | .qualifiedPaperConclusion =>
      context.framework.QualifiedPaperConclusion

def interpretFormula
    (context : SemanticContext T) (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context : SemanticContext T) : List (ClaimId × Prop) :=
  claims.map fun claim =>
    (claim.id, context.interpretFormula claim.formula)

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
    (id : StepId) (conclusionId : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusionId))
    (holds : argument.ClaimHolds context.interpretAtom conclusionId) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom id conclusionId
      (by decide) lookup holds

private theorem atomOfPremise
    (context : SemanticContext T)
    (premiseIds : List ClaimId)
    (premises :
      argument.ClaimsHold context.interpretAtom premiseIds)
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
    (id : StepId) (premises : List ClaimId) (conclusionId : ClaimId)
    (lookup : argument.stepRule? id = some (premises, conclusionId))
    (rule :
      argument.ClaimsHold context.interpretAtom premises ->
        argument.ClaimHolds context.interpretAtom conclusionId) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premises conclusionId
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

theorem observer_selection_route_is_semantically_realized
    (context : SemanticContext T)
    (scope : context.framework.ModelScope)
    (conditioned : context.framework.SelectedWorldConditioned)
    (correct : context.framework.CorrectConditioning)
    (bound : context.framework.SelectionBoundSound)
    (criterion : context.framework.BoundSystemSelectionCriterion) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .observerSelection := by
  have setupClaim :=
    atomClaim context .selectionSetup .modelAndSelectionSetup
      (by rfl) ⟨scope, conditioned⟩
  have conditioningClaim :=
    atomClaim context .conditioning .conditioningInputs
      (by rfl) ⟨correct, bound⟩
  have criterionClaim :=
    atomClaim context .systemCriterion .boundSystemCriterion
      (by rfl) criterion
  have stepsSound :
      argument.StepsSound context.interpretAtom
        observerSelectionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSelectionSetup, .stateConditioning,
        .stateSystemCriterion, .deriveSelectedBound]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSelectionSetup
        .selectionSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateConditioning
        .conditioning (by decide) conditioningClaim
    · exact certifyPremiseFreeStep context .stateSystemCriterion
        .systemCriterion (by decide) criterionClaim
    · apply certifyPremiseAwareStep context .deriveSelectedBound
        [.selectionSetup, .conditioning, .systemCriterion]
        .selectedBound (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.selectionSetup, .conditioning, .systemCriterion]
          premises .selectionSetup .modelAndSelectionSetup
            (by simp) (by rfl)
      have conditioningFromPremises :=
        atomOfPremise context
          [.selectionSetup, .conditioning, .systemCriterion]
          premises .conditioning .conditioningInputs
            (by simp) (by rfl)
      have criterionFromPremises :=
        atomOfPremise context
          [.selectionSetup, .conditioning, .systemCriterion]
          premises .systemCriterion .boundSystemCriterion
            (by simp) (by rfl)
      exact atomClaim context .selectedBound .selectionConclusion
        (by rfl)
          (context.framework
            |>.correct_conditioning_and_bound_system_criterion_establish_selection
              setupFromPremises.1 setupFromPremises.2
                conditioningFromPremises.1 conditioningFromPremises.2
                  criterionFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds observerSelectionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .observerSelection observerSelectionRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem nonlinear_spherical_collapse_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.SphericalCollapseSetup)
    (calculation : context.framework.NonlinearCollapseCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .nonlinearSphericalCollapse := by
  have setupClaim :=
    atomClaim context .collapseSetup .sphericalCollapseSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .nonlinearCalculation
      .nonlinearCollapseCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        nonlinearCollapseRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCollapseSetup, .supplyNonlinearCalculation,
        .deriveNonlinearBound]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateCollapseSetup
        .collapseSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyNonlinearCalculation
        .nonlinearCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveNonlinearBound
        [.collapseSetup, .nonlinearCalculation]
        .nonlinearBound (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.collapseSetup, .nonlinearCalculation]
          premises .collapseSetup .sphericalCollapseSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.collapseSetup, .nonlinearCalculation]
          premises .nonlinearCalculation .nonlinearCollapseCalculation
            (by simp) (by rfl)
      exact atomClaim context .nonlinearBound .nonlinearCollapseBound
        (by rfl)
          (context.framework
            |>.nonlinear_spherical_collapse_yields_anthropic_condensation_bound
              setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds nonlinearCollapseRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .nonlinearSphericalCollapse
      nonlinearCollapseRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem maximum_strength_anthropic_cap_route_is_semantically_realized
    (context : SemanticContext T)
    (nonlinearCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .nonlinearSphericalCollapse)
    (distribution : context.framework.PerturbationDistributionSetup)
    (calculation :
      context.framework.MaximumStrengthAnthropicBoundCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .maximumStrengthAnthropicCap := by
  have distributionClaim :=
    atomClaim context .perturbationDistribution
      .perturbationDistributionSetup (by rfl) distribution
  have calculationClaim :=
    atomClaim context .maximumCalculation
      .maximumStrengthBoundCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        maximumStrengthCapRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePerturbationDistribution, .supplyMaximumCalculation,
        .deriveAnthropicCap]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .statePerturbationDistribution
        .perturbationDistribution (by decide) distributionClaim
    · exact certifyPremiseFreeStep context .supplyMaximumCalculation
        .maximumCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveAnthropicCap
        [.nonlinearBound, .perturbationDistribution,
          .maximumCalculation]
        .anthropicCap (by decide)
      intro premises
      have nonlinearFromPremises :=
        atomOfPremise context
          [.nonlinearBound, .perturbationDistribution,
            .maximumCalculation]
          premises .nonlinearBound .nonlinearCollapseBound
            (by simp) (by rfl)
      have distributionFromPremises :=
        atomOfPremise context
          [.nonlinearBound, .perturbationDistribution,
            .maximumCalculation]
          premises .perturbationDistribution .perturbationDistributionSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.nonlinearBound, .perturbationDistribution,
            .maximumCalculation]
          premises .maximumCalculation .maximumStrengthBoundCalculation
            (by simp) (by rfl)
      exact atomClaim context .anthropicCap .maximumStrengthAnthropicCap
        (by rfl)
          (context.framework
            |>.nonlinear_threshold_and_maximum_strength_establish_anthropic_cap
              nonlinearFromPremises distributionFromPremises
                calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds maximumStrengthCapRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.nonlinearSphericalCollapse]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact nonlinearCertificate
  exact
    certifyRoute context .maximumStrengthAnthropicCap
      maximumStrengthCapRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem linear_comparison_route_is_semantically_realized
    (context : SemanticContext T)
    (nonlinearCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .nonlinearSphericalCollapse)
    (linearCalculation : context.framework.LinearAnalysisCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .linearComparison := by
  have linearClaim :=
    atomClaim context .linearCalculation .linearAnalysisCalculation
      (by rfl) linearCalculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        linearComparisonRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyLinearCalculation, .deriveLinearMismatch]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .supplyLinearCalculation
        .linearCalculation (by decide) linearClaim
    · apply certifyPremiseAwareStep context .deriveLinearMismatch
        [.nonlinearBound, .linearCalculation]
        .linearMismatch (by decide)
      intro premises
      have nonlinearFromPremises :=
        atomOfPremise context [.nonlinearBound, .linearCalculation]
          premises .nonlinearBound .nonlinearCollapseBound
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.nonlinearBound, .linearCalculation]
          premises .linearCalculation .linearAnalysisCalculation
            (by simp) (by rfl)
      exact atomClaim context .linearMismatch .linearThresholdMismatch
        (by rfl)
          (context.framework
            |>.linear_analysis_bound_does_not_recover_nonlinear_collapse_threshold
              nonlinearFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds linearComparisonRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.nonlinearSphericalCollapse]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact nonlinearCertificate
  exact
    certifyRoute context .linearComparison linearComparisonRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem quasar_empirical_bound_route_is_semantically_realized
    (context : SemanticContext T)
    (nonlinearCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .nonlinearSphericalCollapse)
    (capCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .maximumStrengthAnthropicCap)
    (setup : context.framework.HighRedshiftObservationSetup)
    (quasar :
      context.framework.observedRedshift
        context.framework.selectedObservation = quasarRedshift)
    (redshiftCalculation :
      context.framework.CollapseTimeRedshiftCalculation)
    (numericalEvaluation :
      context.framework.QuasarNumericalEvaluation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .quasarEmpiricalBound := by
  have setupClaim :=
    atomClaim context .redshiftSetup .highRedshiftSetup
      (by rfl) ⟨setup, quasar⟩
  have redshiftClaim :=
    atomClaim context .redshiftCalculation
      .collapseTimeRedshiftCalculation (by rfl) redshiftCalculation
  have numericalClaim :=
    atomClaim context .numericalEvaluation
      .quasarNumericalEvaluation (by rfl) numericalEvaluation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        quasarBoundRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateRedshiftSetup, .supplyRedshiftCalculation,
        .supplyNumericalEvaluation, .deriveEmpiricalBound]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateRedshiftSetup
        .redshiftSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyRedshiftCalculation
        .redshiftCalculation (by decide) redshiftClaim
    · exact certifyPremiseFreeStep context .supplyNumericalEvaluation
        .numericalEvaluation (by decide) numericalClaim
    · apply certifyPremiseAwareStep context .deriveEmpiricalBound
        [.redshiftSetup, .perturbationDistribution, .anthropicCap,
          .redshiftCalculation, .numericalEvaluation]
        .empiricalBound (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.redshiftSetup, .perturbationDistribution, .anthropicCap,
            .redshiftCalculation, .numericalEvaluation]
          premises .redshiftSetup .highRedshiftSetup
            (by simp) (by rfl)
      have distributionFromPremises :=
        atomOfPremise context
          [.redshiftSetup, .perturbationDistribution, .anthropicCap,
            .redshiftCalculation, .numericalEvaluation]
          premises .perturbationDistribution .perturbationDistributionSetup
            (by simp) (by rfl)
      have capFromPremises :=
        atomOfPremise context
          [.redshiftSetup, .perturbationDistribution, .anthropicCap,
            .redshiftCalculation, .numericalEvaluation]
          premises .anthropicCap .maximumStrengthAnthropicCap
            (by simp) (by rfl)
      have redshiftFromPremises :=
        atomOfPremise context
          [.redshiftSetup, .perturbationDistribution, .anthropicCap,
            .redshiftCalculation, .numericalEvaluation]
          premises .redshiftCalculation .collapseTimeRedshiftCalculation
            (by simp) (by rfl)
      have numericalFromPremises :=
        atomOfPremise context
          [.redshiftSetup, .perturbationDistribution, .anthropicCap,
            .redshiftCalculation, .numericalEvaluation]
          premises .numericalEvaluation .quasarNumericalEvaluation
            (by simp) (by rfl)
      exact atomClaim context .empiricalBound .quasarEmpiricalBound
        (by rfl)
          (context.framework
            |>.high_redshift_quasar_establishes_empirical_lower_bound_on_anthropic_cap
              setupFromPremises.1 setupFromPremises.2
                distributionFromPremises capFromPremises
                  redshiftFromPremises numericalFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds quasarBoundRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.maximumStrengthAnthropicCap, .nonlinearSphericalCollapse]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact capCertificate
    · exact nonlinearCertificate
  exact
    certifyRoute context .quasarEmpiricalBound quasarBoundRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem intrinsic_distribution_route_is_semantically_realized
    (context : SemanticContext T)
    (nonlinearCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .nonlinearSphericalCollapse)
    (capCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .maximumStrengthAnthropicCap)
    (intrinsic :
      context.framework.IntrinsicVacuumDistributionAssumption)
    (bridge : context.framework.NearBoundExpectationBridge)
    (benefitCalculation :
      context.framework.PhenomenologicalBenefitCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .intrinsicDistribution := by
  have intrinsicClaim :=
    atomClaim context .intrinsicAssumption
      .intrinsicVacuumDistributionAssumption (by rfl) intrinsic
  have bridgeClaim :=
    atomClaim context .expectationBridge .nearBoundExpectationBridge
      (by rfl) bridge
  have benefitClaim :=
    atomClaim context .benefitCalculation
      .phenomenologicalBenefitCalculation
        (by rfl) benefitCalculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        intrinsicDistributionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateIntrinsicAssumption, .deriveDistributionSetup,
        .stateExpectationBridge,
        .deriveExpectation, .supplyBenefitCalculation,
        .deriveDistributionConclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateIntrinsicAssumption
        .intrinsicAssumption (by decide) intrinsicClaim
    · apply certifyPremiseAwareStep context .deriveDistributionSetup
        [.perturbationDistribution, .anthropicCap, .intrinsicAssumption]
        .distributionSetup (by decide)
      intro premises
      have perturbationsFromPremises :=
        atomOfPremise context
          [.perturbationDistribution, .anthropicCap, .intrinsicAssumption]
          premises .perturbationDistribution .perturbationDistributionSetup
            (by simp) (by rfl)
      have capFromPremises :=
        atomOfPremise context
          [.perturbationDistribution, .anthropicCap, .intrinsicAssumption]
          premises .anthropicCap .maximumStrengthAnthropicCap
            (by simp) (by rfl)
      have intrinsicFromPremises :=
        atomOfPremise context
          [.perturbationDistribution, .anthropicCap, .intrinsicAssumption]
          premises .intrinsicAssumption
            .intrinsicVacuumDistributionAssumption
              (by simp) (by rfl)
      exact atomClaim context .distributionSetup .smoothDistributionSetup
        (by rfl)
          (context.framework
            |>.computed_cap_and_intrinsic_distribution_establish_smooth_distribution_setup
              perturbationsFromPremises capFromPremises
                intrinsicFromPremises)
    · exact certifyPremiseFreeStep context .stateExpectationBridge
        .expectationBridge (by decide) bridgeClaim
    · apply certifyPremiseAwareStep context .deriveExpectation
        [.distributionSetup, .expectationBridge]
        .expectation (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.distributionSetup, .expectationBridge]
          premises .distributionSetup .smoothDistributionSetup
            (by simp) (by rfl)
      have bridgeFromPremises :=
        atomOfPremise context [.distributionSetup, .expectationBridge]
          premises .expectationBridge .nearBoundExpectationBridge
            (by simp) (by rfl)
      exact atomClaim context .expectation .nearBoundExpectation
        (by rfl)
          (context.framework
            |>.smooth_intrinsic_distribution_supports_near_bound_expectation
              setupFromPremises bridgeFromPremises)
    · exact certifyPremiseFreeStep context .supplyBenefitCalculation
        .benefitCalculation (by decide) benefitClaim
    · apply certifyPremiseAwareStep context .deriveDistributionConclusion
        [.expectation, .benefitCalculation]
        .distributionConclusion (by decide)
      intro premises
      have expectationFromPremises :=
        atomOfPremise context [.expectation, .benefitCalculation]
          premises .expectation .nearBoundExpectation
            (by simp) (by rfl)
      have benefitFromPremises :=
        atomOfPremise context [.expectation, .benefitCalculation]
          premises .benefitCalculation .phenomenologicalBenefitCalculation
            (by simp) (by rfl)
      exact atomClaim context .distributionConclusion
        .distributionAndBenefitConclusion (by rfl)
          (context.framework
            |>.near_bound_value_can_address_missing_mass_and_age_assessments
              expectationFromPremises benefitFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds intrinsicDistributionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.maximumStrengthAnthropicCap, .nonlinearSphericalCollapse]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact capCertificate
    · exact nonlinearCertificate
  exact
    certifyRoute context .intrinsicDistribution intrinsicDistributionRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem explanatory_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (selectionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .observerSelection)
    (nonlinearCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .nonlinearSphericalCollapse)
    (capCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .maximumStrengthAnthropicCap)
    (linearCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .linearComparison)
    (quasarCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .quasarEmpiricalBound)
    (distributionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .intrinsicDistribution)
    (failureBridge : context.framework.ExplanatoryFailureBridge)
    (galaxyChallenge : context.framework.GalaxyCountChallenge)
    (redshiftChallenge : context.framework.HigherRedshiftChallenge)
    (scope : context.framework.QualifiedScope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .explanatoryAssessment := by
  have inputsClaim :=
    atomClaim context .failureInputs .explanatoryFailureInputs
      (by rfl) ⟨failureBridge, galaxyChallenge, redshiftChallenge⟩
  have scopeClaim :=
    atomClaim context .scope .qualifiedScope (by rfl) scope
  have stepsSound :
      argument.StepsSound context.interpretAtom
        explanatoryAssessmentRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFailureInputs, .deriveExplanatoryFailure,
        .stateScope, .assembleQualifiedConclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateFailureInputs
        .failureInputs (by decide) inputsClaim
    · apply certifyPremiseAwareStep context .deriveExplanatoryFailure
        [.distributionConclusion, .failureInputs]
        .explanatoryFailure (by decide)
      intro premises
      have distributionFromPremises :=
        atomOfPremise context
          [.distributionConclusion, .failureInputs]
          premises .distributionConclusion .distributionAndBenefitConclusion
            (by simp) (by rfl)
      have inputsFromPremises :=
        atomOfPremise context
          [.distributionConclusion, .failureInputs]
          premises .failureInputs .explanatoryFailureInputs
            (by simp) (by rfl)
      exact atomClaim context .explanatoryFailure
        .conditionalExplanatoryFailure (by rfl)
          (context.framework
            |>.observations_far_below_the_bound_conditionally_defeat_selection_explanation
              distributionFromPremises.1 inputsFromPremises.1
                inputsFromPremises.2.1 inputsFromPremises.2.2)
    · exact certifyPremiseFreeStep context .stateScope
        .scope (by decide) scopeClaim
    · apply certifyPremiseAwareStep context .assembleQualifiedConclusion
        [.selectedBound, .nonlinearBound, .linearMismatch,
          .empiricalBound, .distributionConclusion,
          .explanatoryFailure, .scope]
        .finalConclusion (by decide)
      intro premises
      have selectionFromPremises :=
        atomOfPremise context
          [.selectedBound, .nonlinearBound, .linearMismatch,
            .empiricalBound, .distributionConclusion,
            .explanatoryFailure, .scope]
          premises .selectedBound .selectionConclusion
            (by simp) (by rfl)
      have nonlinearFromPremises :=
        atomOfPremise context
          [.selectedBound, .nonlinearBound, .linearMismatch,
            .empiricalBound, .distributionConclusion,
            .explanatoryFailure, .scope]
          premises .nonlinearBound .nonlinearCollapseBound
            (by simp) (by rfl)
      have linearFromPremises :=
        atomOfPremise context
          [.selectedBound, .nonlinearBound, .linearMismatch,
            .empiricalBound, .distributionConclusion,
            .explanatoryFailure, .scope]
          premises .linearMismatch .linearThresholdMismatch
            (by simp) (by rfl)
      have empiricalFromPremises :=
        atomOfPremise context
          [.selectedBound, .nonlinearBound, .linearMismatch,
            .empiricalBound, .distributionConclusion,
            .explanatoryFailure, .scope]
          premises .empiricalBound .quasarEmpiricalBound
            (by simp) (by rfl)
      have distributionFromPremises :=
        atomOfPremise context
          [.selectedBound, .nonlinearBound, .linearMismatch,
            .empiricalBound, .distributionConclusion,
            .explanatoryFailure, .scope]
          premises .distributionConclusion .distributionAndBenefitConclusion
            (by simp) (by rfl)
      have failureFromPremises :=
        atomOfPremise context
          [.selectedBound, .nonlinearBound, .linearMismatch,
            .empiricalBound, .distributionConclusion,
            .explanatoryFailure, .scope]
          premises .explanatoryFailure .conditionalExplanatoryFailure
            (by simp) (by rfl)
      have scopeFromPremises :=
        atomOfPremise context
          [.selectedBound, .nonlinearBound, .linearMismatch,
            .empiricalBound, .distributionConclusion,
            .explanatoryFailure, .scope]
          premises .scope .qualifiedScope
            (by simp) (by rfl)
      exact atomClaim context .finalConclusion .qualifiedPaperConclusion
        (by rfl)
          (context.framework
            |>.complete_qualified_anthropic_bound_argument
              selectionFromPremises nonlinearFromPremises
                linearFromPremises empiricalFromPremises
                  distributionFromPremises failureFromPremises
                    scopeFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds
          explanatoryAssessmentRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.observerSelection, .nonlinearSphericalCollapse,
        .linearComparison, .quasarEmpiricalBound,
        .intrinsicDistribution, .maximumStrengthAnthropicCap]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact selectionCertificate
    · exact nonlinearCertificate
    · exact linearCertificate
    · exact quasarCertificate
    · exact distributionCertificate
    · exact capCertificate
  exact
    certifyRoute context .explanatoryAssessment
      explanatoryAssessmentRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

/-- Raw paper-local inputs construct every declared route certificate. -/
theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (modelScope : context.framework.ModelScope)
    (conditioned : context.framework.SelectedWorldConditioned)
    (correct : context.framework.CorrectConditioning)
    (bound : context.framework.SelectionBoundSound)
    (criterion : context.framework.BoundSystemSelectionCriterion)
    (collapseSetup : context.framework.SphericalCollapseSetup)
    (nonlinearCalculation : context.framework.NonlinearCollapseCalculation)
    (perturbationDistribution :
      context.framework.PerturbationDistributionSetup)
    (maximumCalculation :
      context.framework.MaximumStrengthAnthropicBoundCalculation)
    (linearCalculation : context.framework.LinearAnalysisCalculation)
    (highRedshiftSetup : context.framework.HighRedshiftObservationSetup)
    (quasar :
      context.framework.observedRedshift
        context.framework.selectedObservation = quasarRedshift)
    (redshiftCalculation :
      context.framework.CollapseTimeRedshiftCalculation)
    (numericalEvaluation :
      context.framework.QuasarNumericalEvaluation)
    (intrinsic :
      context.framework.IntrinsicVacuumDistributionAssumption)
    (bridge : context.framework.NearBoundExpectationBridge)
    (benefitCalculation :
      context.framework.PhenomenologicalBenefitCalculation)
    (failureBridge : context.framework.ExplanatoryFailureBridge)
    (galaxyChallenge : context.framework.GalaxyCountChallenge)
    (redshiftChallenge : context.framework.HigherRedshiftChallenge)
    (qualifiedScope : context.framework.QualifiedScope) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have selection :=
    observer_selection_route_is_semantically_realized
      context modelScope conditioned correct bound criterion
  have nonlinear :=
    nonlinear_spherical_collapse_route_is_semantically_realized
      context collapseSetup nonlinearCalculation
  have cap :=
    maximum_strength_anthropic_cap_route_is_semantically_realized
      context nonlinear perturbationDistribution maximumCalculation
  have linear :=
    linear_comparison_route_is_semantically_realized
      context nonlinear linearCalculation
  have quasarBound :=
    quasar_empirical_bound_route_is_semantically_realized
      context nonlinear cap highRedshiftSetup quasar
        redshiftCalculation numericalEvaluation
  have distribution :=
    intrinsic_distribution_route_is_semantically_realized
      context nonlinear cap intrinsic bridge benefitCalculation
  have assessment :=
    explanatory_assessment_route_is_semantically_realized
      context selection nonlinear cap linear quasarBound distribution
        failureBridge galaxyChallenge redshiftChallenge qualifiedScope
  change
    routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.observerSelection, .nonlinearSphericalCollapse,
        .maximumStrengthAnthropicCap, .linearComparison,
        .quasarEmpiricalBound, .intrinsicDistribution,
        .explanatoryAssessment]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact selection
  · exact nonlinear
  · exact cap
  · exact linear
  · exact quasarBound
  · exact distribution
  · exact assessment

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.Weinberg1987
