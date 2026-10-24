import PhysicsLogic.Papers.Hannay1985
import PhysicsLogic.Papers.Hannay1985.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Hannay 1985

Every source-map atom is interpreted by paper-local proposition-valued
semantics, and every declared route has a checked semantic realization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Hannay1985

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : HannayTypes) where
  framework : AngleHolonomyFramework T

namespace SemanticContext

variable {T : HannayTypes}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .actionSetup => context.framework.ActionInvarianceSetup
  | .actionPrinciples => context.framework.ActionInvariancePrinciples
  | .actionCalculation => context.framework.ActionInvarianceCalculation
  | .actionResult => context.framework.ActionInvarianceResult
  | .holonomySetup => context.framework.AngleHolonomySetup
  | .angleEvolutionCalculation =>
      context.framework.AngleEvolutionCalculation
  | .conventionCurvatureCalculation =>
      context.framework.ConventionAndCurvatureCalculation
  | .holonomyResult => context.framework.AngleHolonomyResult
  | .oscillatorSetup => context.framework.QuadraticOscillatorSetup
  | .oscillatorCalculation =>
      context.framework.QuadraticOscillatorCalculation
  | .oscillatorResult => context.framework.QuadraticOscillatorResult
  | .hoopSetup => context.framework.RotatingHoopSetup
  | .hoopCalculation => context.framework.RotatingHoopCalculation
  | .hoopResult => context.framework.RotatingHoopResult
  | .topSetup => context.framework.DrivenTopSetup
  | .topCalculation => context.framework.DrivenTopCalculation
  | .topResult => context.framework.DrivenTopResult
  | .manyFreedomSetup => context.framework.IntegrableGeneralizationSetup
  | .manyFreedomCalculation =>
      context.framework.IntegrableGeneralizationCalculation
  | .manyFreedomResult =>
      context.framework.IntegrableGeneralizationResult
  | .scopeAssessment => context.framework.ScopeAssessment
  | .scopedConclusion => context.framework.ScopedPaperConclusion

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
    (stepId : StepId) (claimId : ClaimId)
    (stepLookup : argument.stepRule? stepId = some ([], claimId))
    (holds : argument.ClaimHolds context.interpretAtom claimId) :
    argument.StepSound context.interpretAtom stepId :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom stepId claimId
      (by decide) stepLookup holds

private theorem certifyPremiseFreeAtomStep
    (context : SemanticContext T)
    (stepId : StepId) (claimId : ClaimId) (atom : Atom)
    (stepLookup : argument.stepRule? stepId = some ([], claimId))
    (formulaLookup : argument.claimFormula? claimId = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.StepSound context.interpretAtom stepId :=
  certifyPremiseFreeStep context stepId claimId stepLookup
    (atomClaim context claimId atom formulaLookup holds)

private theorem atomOfPremise
    (context : SemanticContext T)
    (premiseIds : List ClaimId)
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup : argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  PaperArgument.formula_eval_of_claimHolds
    argument context.interpretAtom id (.atom atom)
      formulaLookup (premises id membership)

private theorem atomOfPremiseIn
    (context : SemanticContext T)
    {premiseIds : List ClaimId}
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup : argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  atomOfPremise context premiseIds premises id atom membership formulaLookup

private theorem certifyPremiseAwareAtomStep
    (context : SemanticContext T)
    (stepId : StepId) (premiseIds : List ClaimId)
    (claimId : ClaimId) (atom : Atom)
    (stepLookup :
      argument.stepRule? stepId = some (premiseIds, claimId))
    (formulaLookup : argument.claimFormula? claimId = some (.atom atom))
    (derive :
      argument.ClaimsHold context.interpretAtom premiseIds ->
        context.interpretAtom atom) :
    argument.StepSound context.interpretAtom stepId :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom stepId premiseIds claimId
      (by decide) stepLookup (fun premises =>
        atomClaim context claimId atom formulaLookup (derive premises))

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

theorem action_invariance_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.ActionInvarianceSetup)
    (principles : context.framework.ActionInvariancePrinciples)
    (calculation : context.framework.ActionInvarianceCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .actionInvariance := by
  have stepsSound :
      argument.StepsSound context.interpretAtom actionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateActionSetup, .stateActionPrinciples,
        .supplyActionCalculation, .deriveActionResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateActionSetup
        .actionSetup .actionSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .stateActionPrinciples
        .actionPrinciples .actionPrinciples (by decide) (by rfl) principles
    · exact certifyPremiseFreeAtomStep context .supplyActionCalculation
        .actionCalculation .actionCalculation
          (by decide) (by rfl) calculation
    · apply certifyPremiseAwareAtomStep context .deriveActionResult
        [.actionSetup, .actionPrinciples, .actionCalculation]
          .actionResult .actionResult (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .actionSetup .actionSetup (by simp) (by rfl)
      have selectedPrinciples := atomOfPremiseIn context premises
        .actionPrinciples .actionPrinciples (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .actionCalculation .actionCalculation (by simp) (by rfl)
      exact context.framework
        |>.angle_averaging_and_liouville_yield_qualified_action_invariance
          selectedSetup selectedPrinciples selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds actionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .actionInvariance actionRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem angle_holonomy_route_is_semantically_realized
    (context : SemanticContext T)
    (actionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .actionInvariance)
    (setup : context.framework.AngleHolonomySetup)
    (evolution : context.framework.AngleEvolutionCalculation)
    (curvature : context.framework.ConventionAndCurvatureCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .angleHolonomy := by
  have stepsSound :
      argument.StepsSound context.interpretAtom holonomyRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateHolonomySetup, .supplyAngleEvolutionCalculation,
        .supplyConventionCurvatureCalculation, .deriveHolonomyResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateHolonomySetup
        .holonomySetup .holonomySetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .supplyAngleEvolutionCalculation .angleEvolutionCalculation
          .angleEvolutionCalculation (by decide) (by rfl) evolution
    · exact certifyPremiseFreeAtomStep context
        .supplyConventionCurvatureCalculation .conventionCurvatureCalculation
          .conventionCurvatureCalculation (by decide) (by rfl) curvature
    · apply certifyPremiseAwareAtomStep context .deriveHolonomyResult
        [.actionResult, .holonomySetup, .angleEvolutionCalculation,
          .conventionCurvatureCalculation] .holonomyResult .holonomyResult
          (by decide) (by rfl)
      intro premises
      have actionResult := atomOfPremiseIn context premises
        .actionResult .actionResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .holonomySetup .holonomySetup (by simp) (by rfl)
      have selectedEvolution := atomOfPremiseIn context premises
        .angleEvolutionCalculation .angleEvolutionCalculation
          (by simp) (by rfl)
      have selectedCurvature := atomOfPremiseIn context premises
        .conventionCurvatureCalculation .conventionCurvatureCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.closed_adiabatic_excursion_yields_angle_holonomy
          actionResult selectedSetup selectedEvolution selectedCurvature
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds holonomyRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.actionInvariance]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact actionCertificate
  exact
    certifyRoute context .angleHolonomy holonomyRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem quadratic_oscillator_route_is_semantically_realized
    (context : SemanticContext T)
    (actionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .actionInvariance)
    (holonomyCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .angleHolonomy)
    (setup : context.framework.QuadraticOscillatorSetup)
    (calculation : context.framework.QuadraticOscillatorCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .quadraticOscillator := by
  have stepsSound :
      argument.StepsSound context.interpretAtom oscillatorRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateOscillatorSetup, .supplyOscillatorCalculation,
        .deriveOscillatorResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateOscillatorSetup
        .oscillatorSetup .oscillatorSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .supplyOscillatorCalculation .oscillatorCalculation
          .oscillatorCalculation (by decide) (by rfl) calculation
    · apply certifyPremiseAwareAtomStep context .deriveOscillatorResult
        [.holonomyResult, .oscillatorSetup, .oscillatorCalculation]
          .oscillatorResult .oscillatorResult (by decide) (by rfl)
      intro premises
      have holonomyResult := atomOfPremiseIn context premises
        .holonomyResult .holonomyResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .oscillatorSetup .oscillatorSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .oscillatorCalculation .oscillatorCalculation (by simp) (by rfl)
      exact context.framework
        |>.quadratic_oscillator_calculation_yields_directional_holonomy
          holonomyResult selectedSetup selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds oscillatorRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.angleHolonomy, .actionInvariance]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact holonomyCertificate
    · exact actionCertificate
  exact
    certifyRoute context .quadraticOscillator oscillatorRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem rotating_hoop_route_is_semantically_realized
    (context : SemanticContext T)
    (actionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .actionInvariance)
    (holonomyCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .angleHolonomy)
    (setup : context.framework.RotatingHoopSetup)
    (calculation : context.framework.RotatingHoopCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .rotatingHoop := by
  have stepsSound :
      argument.StepsSound context.interpretAtom hoopRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateHoopSetup, .supplyHoopCalculation, .deriveHoopResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateHoopSetup
        .hoopSetup .hoopSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplyHoopCalculation
        .hoopCalculation .hoopCalculation (by decide) (by rfl) calculation
    · apply certifyPremiseAwareAtomStep context .deriveHoopResult
        [.holonomyResult, .hoopSetup, .hoopCalculation] .hoopResult
          .hoopResult (by decide) (by rfl)
      intro premises
      have holonomyResult := atomOfPremiseIn context premises
        .holonomyResult .holonomyResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .hoopSetup .hoopSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .hoopCalculation .hoopCalculation (by simp) (by rfl)
      exact context.framework
        |>.rotating_hoop_action_calculation_yields_shape_dependent_angle
          holonomyResult selectedSetup selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds hoopRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.angleHolonomy, .actionInvariance]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact holonomyCertificate
    · exact actionCertificate
  exact
    certifyRoute context .rotatingHoop hoopRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem driven_top_route_is_semantically_realized
    (context : SemanticContext T)
    (actionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .actionInvariance)
    (holonomyCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .angleHolonomy)
    (setup : context.framework.DrivenTopSetup)
    (calculation : context.framework.DrivenTopCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .drivenTop := by
  have stepsSound :
      argument.StepsSound context.interpretAtom topRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateTopSetup, .supplyTopCalculation, .deriveTopResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateTopSetup
        .topSetup .topSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplyTopCalculation
        .topCalculation .topCalculation (by decide) (by rfl) calculation
    · apply certifyPremiseAwareAtomStep context .deriveTopResult
        [.holonomyResult, .topSetup, .topCalculation] .topResult
          .topResult (by decide) (by rfl)
      intro premises
      have holonomyResult := atomOfPremiseIn context premises
        .holonomyResult .holonomyResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .topSetup .topSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .topCalculation .topCalculation (by simp) (by rfl)
      exact context.framework
        |>.driven_top_parallel_transport_yields_solid_angle_holonomy
          holonomyResult selectedSetup selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds topRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.angleHolonomy, .actionInvariance]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact holonomyCertificate
    · exact actionCertificate
  exact
    certifyRoute context .drivenTop topRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem integrable_generalization_route_is_semantically_realized
    (context : SemanticContext T)
    (actionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .actionInvariance)
    (holonomyCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .angleHolonomy)
    (setup : context.framework.IntegrableGeneralizationSetup)
    (calculation : context.framework.IntegrableGeneralizationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .integrableGeneralization := by
  have stepsSound :
      argument.StepsSound context.interpretAtom manyFreedomRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateManyFreedomSetup, .supplyManyFreedomCalculation,
        .deriveManyFreedomResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateManyFreedomSetup
        .manyFreedomSetup .manyFreedomSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .supplyManyFreedomCalculation .manyFreedomCalculation
          .manyFreedomCalculation (by decide) (by rfl) calculation
    · apply certifyPremiseAwareAtomStep context .deriveManyFreedomResult
        [.holonomyResult, .manyFreedomSetup, .manyFreedomCalculation]
          .manyFreedomResult .manyFreedomResult (by decide) (by rfl)
      intro premises
      have holonomyResult := atomOfPremiseIn context premises
        .holonomyResult .holonomyResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .manyFreedomSetup .manyFreedomSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .manyFreedomCalculation .manyFreedomCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.integrability_extends_action_and_angle_holonomy_to_many_freedoms
          holonomyResult selectedSetup selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds manyFreedomRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.angleHolonomy, .actionInvariance]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact holonomyCertificate
    · exact actionCertificate
  exact
    certifyRoute context .integrableGeneralization manyFreedomRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem scope_route_is_semantically_realized
    (context : SemanticContext T)
    (actionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .actionInvariance)
    (holonomyCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .angleHolonomy)
    (oscillatorCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .quadraticOscillator)
    (hoopCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .rotatingHoop)
    (topCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .drivenTop)
    (manyFreedomCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .integrableGeneralization)
    (assessment : context.framework.ScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scope := by
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateScopeAssessment, .deriveScopedConclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateScopeAssessment
        .scopeAssessment .scopeAssessment (by decide) (by rfl) assessment
    · apply certifyPremiseAwareAtomStep context .deriveScopedConclusion
        [.actionResult, .holonomyResult, .oscillatorResult, .hoopResult,
          .topResult, .manyFreedomResult, .scopeAssessment]
          .scopedConclusion .scopedConclusion (by decide) (by rfl)
      intro premises
      have action := atomOfPremiseIn context premises
        .actionResult .actionResult (by simp) (by rfl)
      have holonomy := atomOfPremiseIn context premises
        .holonomyResult .holonomyResult (by simp) (by rfl)
      have oscillator := atomOfPremiseIn context premises
        .oscillatorResult .oscillatorResult (by simp) (by rfl)
      have hoop := atomOfPremiseIn context premises
        .hoopResult .hoopResult (by simp) (by rfl)
      have top := atomOfPremiseIn context premises
        .topResult .topResult (by simp) (by rfl)
      have manyFreedom := atomOfPremiseIn context premises
        .manyFreedomResult .manyFreedomResult (by simp) (by rfl)
      have selectedAssessment := atomOfPremiseIn context premises
        .scopeAssessment .scopeAssessment (by simp) (by rfl)
      exact context.framework
        |>.paper_routes_and_scope_yield_scoped_angle_holonomy_conclusion
          action holonomy oscillator hoop top manyFreedom
            selectedAssessment
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.quadraticOscillator, .rotatingHoop, .drivenTop,
          .integrableGeneralization, .angleHolonomy, .actionInvariance]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact oscillatorCertificate
    · exact hoopCertificate
    · exact topCertificate
    · exact manyFreedomCertificate
    · exact holonomyCertificate
    · exact actionCertificate
  exact
    certifyRoute context .scope scopeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (actionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .actionInvariance)
    (holonomyCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .angleHolonomy)
    (oscillatorCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .quadraticOscillator)
    (hoopCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .rotatingHoop)
    (topCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .drivenTop)
    (manyFreedomCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .integrableGeneralization)
    (scopeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .scope) :
    forall routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  intro routeId
  cases routeId with
  | actionInvariance => exact actionCertificate
  | angleHolonomy => exact holonomyCertificate
  | quadraticOscillator => exact oscillatorCertificate
  | rotatingHoop => exact hoopCertificate
  | drivenTop => exact topCertificate
  | integrableGeneralization => exact manyFreedomCertificate
  | scope => exact scopeCertificate

end SemanticContext

end PhysicsLogic.Papers.Hannay1985
