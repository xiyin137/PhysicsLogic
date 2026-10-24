import PhysicsLogic.Papers.Kubo1957
import PhysicsLogic.Papers.Kubo1957.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Kubo 1957

Every source-map atom receives proposition-valued paper-local semantics and
every declared route has a checked realization from explicit physical and
calculation hypotheses.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Kubo1957

open PhysicsLogic.Logic

structure SemanticContext (T : KuboTypes) where
  framework : ResponseFramework T

namespace SemanticContext

variable {T : KuboTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .linearResponseSetup =>
      context.framework.LinearResponseSetup
  | .densityResponseCalculation =>
      context.framework.DensityResponseCalculationAt
  | .firstOrderEnsembleResponse =>
      context.framework.LinearResponseSetup ∧ context.framework.FirstOrderEnsembleResponseAt
  | .linearResponseCalculation =>
      context.framework.LinearResponseCalculation
  | .afterEffectFormula =>
      context.framework.EquationsTwoEightThroughTenFormulaAt
  | .establishedLinearResponse =>
      context.framework.EstablishedLinearResponse
  | .operationalAssessment =>
      context.framework.OperationalInterpretationAssessment
  | .operationalScopeConclusion =>
      context.framework.OperationalScopeConclusion
  | .relaxationSetup =>
      context.framework.RelaxationSetup
  | .relaxationCalculation =>
      context.framework.RelaxationCalculation
  | .canonicalRelaxationConclusion =>
      context.framework.CanonicalRelaxationConclusion
  | .staticResponseCalculation =>
      context.framework.StaticResponseCalculation
  | .staticEqualityBridge =>
      context.framework.StaticEqualityBridge
  | .staticResponseConclusion =>
      context.framework.StaticResponseConclusion
  | .correlationSetup =>
      context.framework.CorrelationSetup
  | .correlationCalculation =>
      context.framework.CorrelationCalculation
  | .classicalCorrelationLimitBridge =>
      context.framework.ClassicalCorrelationLimitBridge
  | .correlationResponseConclusion =>
      context.framework.CorrelationResponseConclusion
  | .applicationSetup =>
      context.framework.ApplicationSetup
  | .applicationCalculation =>
      context.framework.ApplicationCalculation
  | .exactApplicationConclusion =>
      context.framework.ExactApplicationConclusion
  | .reciprocitySetup =>
      context.framework.ReciprocitySetup
  | .reciprocityCalculation =>
      context.framework.ReciprocityCalculation
  | .reciprocityConclusion =>
      context.framework.ReciprocityConclusion
  | .conductivityFDTSetup =>
      context.framework.ConductivityFDTSetup
  | .conductivityFDTCalculation =>
      context.framework.ConductivityFDTCalculation
  | .conductivityFDTConclusion =>
      context.framework.ConductivityFDTConclusion
  | .sharedNoiseDissipation =>
      context.framework.toEquilibriumNoiseDissipationContext
        |>.EstablishedEquilibriumNoiseDissipationAt
          context.framework.equilibriumNoiseDissipationModel
  | .sumRuleCalculation =>
      context.framework.SumRuleCalculation
  | .sumRuleConclusion =>
      context.framework.SumRuleConclusion
  | .einsteinSetup =>
      context.framework.EinsteinSetup
  | .einsteinCalculation =>
      context.framework.EinsteinCalculation
  | .einsteinConclusion =>
      context.framework.EinsteinRelationConclusion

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

theorem first_order_time_domain_route_is_semantically_realized
    (context : SemanticContext T) (setup : context.framework.LinearResponseSetup)
    (calculation : context.framework.DensityResponseCalculationAt) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom .firstOrderTimeDomain := by
  have setupClaim := atomClaim context .responseSetup .linearResponseSetup (by rfl) setup
  have calculationClaim := atomClaim context .densityResponseCalculation .densityResponseCalculation (by rfl) calculation
  have stepsSound : argument.StepsSound context.interpretAtom firstOrderTimeDomainRoute.steps := by
    intro stepId member
    change stepId ∈ [.stateResponseSetup, .supplyDensityResponseCalculation,
      .deriveFirstOrderResponse, .retainAfterEffectFormula] at member
    simp at member
    rcases member with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateResponseSetup .responseSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyDensityResponseCalculation .densityResponseCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveFirstOrderResponse
        [.responseSetup, .densityResponseCalculation] .firstOrderResponseResult (by decide)
      intro premises
      have selected := atomOfPremise context [.responseSetup, .densityResponseCalculation]
        premises .responseSetup .linearResponseSetup (by simp) (by rfl)
      have density := atomOfPremise context [.responseSetup, .densityResponseCalculation]
        premises .densityResponseCalculation .densityResponseCalculation (by simp) (by rfl)
      exact atomClaim context .firstOrderResponseResult .firstOrderEnsembleResponse (by rfl)
        ⟨selected, context.framework.first_order_density_inputs_derive_the_ensemble_response density⟩
    · apply certifyPremiseAwareStep context .retainAfterEffectFormula
        [.firstOrderResponseResult] .afterEffectFormula (by decide)
      intro premises
      have response := atomOfPremise context [.firstOrderResponseResult]
        premises .firstOrderResponseResult .firstOrderEnsembleResponse (by simp) (by rfl)
      exact atomClaim context .afterEffectFormula .afterEffectFormula (by rfl) response.2.2.2.2
  exact certifyRoute context .firstOrderTimeDomain firstOrderTimeDomainRoute (by rfl)
    (by
      change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
      intro routeId member
      simp at member)
    stepsSound (by decide) (by decide) (by decide)

theorem linear_response_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.LinearResponseSetup)
    (calculation : context.framework.LinearResponseCalculation) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom .linearResponse := by
  have firstOrderCertificate := first_order_time_domain_route_is_semantically_realized context setup (calculation setup).1
  have dependencies : routedArgument.RoutesSemanticallyCertified context.interpretAtom
      (routedArgument.routeDependencyIds linearResponseRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom [.firstOrderTimeDomain]
    intro routeId member
    simp at member
    subst routeId
    exact firstOrderCertificate
  have calculationClaim := atomClaim context .responseCalculation .linearResponseCalculation (by rfl) calculation
  have stepsSound : argument.StepsSound context.interpretAtom linearResponseRoute.steps := by
    change argument.StepsSound context.interpretAtom [.supplyResponseCalculation, .deriveResponseResult]
    intro stepId member
    simp at member
    rcases member with rfl | rfl
    · exact certifyPremiseFreeStep context .supplyResponseCalculation .responseCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveResponseResult
        [.responseCalculation, .firstOrderResponseResult] .responseResult (by decide)
      intro premises
      have calculationFromPremises := atomOfPremise context [.responseCalculation, .firstOrderResponseResult]
        premises .responseCalculation .linearResponseCalculation (by simp) (by rfl)
      have firstOrderFromPremises := atomOfPremise context [.responseCalculation, .firstOrderResponseResult]
        premises .firstOrderResponseResult .firstOrderEnsembleResponse (by simp) (by rfl)
      obtain ⟨_density, readout, periodic, active⟩ := calculationFromPremises firstOrderFromPremises.1
      exact atomClaim context .responseResult .establishedLinearResponse (by rfl)
        (context.framework.first_order_response_and_steady_readouts_establish_finite_linear_response
          firstOrderFromPremises.1 firstOrderFromPremises.2 readout periodic active)
  exact certifyRoute context .linearResponse linearResponseRoute (by rfl)
    dependencies stepsSound (by decide) (by decide) (by decide)

/-- Raw Kubo response inputs expose the value-level equations (2.8)-(2.10)
without requiring an already certified route or established response result. -/
theorem source_inputs_expose_equations_two_eight_through_ten
    (context : SemanticContext T)
    (setup : context.framework.LinearResponseSetup)
    (calculation : context.framework.LinearResponseCalculation) :
    context.interpretAtom .afterEffectFormula :=
  context.framework
    |>.linear_response_calculation_retains_equations_two_eight_through_ten
      setup calculation

theorem operational_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (firstOrderCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .firstOrderTimeDomain)
    (responseCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .linearResponse)
    (assessment :
      context.framework.OperationalInterpretationAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .operationalScope := by
  have dependencies : routedArgument.RoutesSemanticallyCertified context.interpretAtom
      (routedArgument.routeDependencyIds operationalScopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.linearResponse, .firstOrderTimeDomain]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact responseCertificate
    · exact firstOrderCertificate
  have assessmentClaim :=
    atomClaim context .operationalAssessment .operationalAssessment
      (by rfl) assessment
  have stepsSound :
      argument.StepsSound context.interpretAtom
        operationalScopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateOperationalAssessment, .deriveOperationalResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .stateOperationalAssessment
        .operationalAssessment (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context .deriveOperationalResult
        [.responseResult, .operationalAssessment] .operationalResult
          (by decide)
      intro premises
      have responseFromPremises := atomOfPremise context
        [.responseResult, .operationalAssessment] premises
          .responseResult .establishedLinearResponse (by simp) (by rfl)
      have assessmentFromPremises := atomOfPremise context
        [.responseResult, .operationalAssessment] premises
          .operationalAssessment .operationalAssessment
            (by simp) (by rfl)
      exact atomClaim context .operationalResult
        .operationalScopeConclusion (by rfl)
        (context.framework
          |>.ensemble_formula_and_operational_bridge_remain_distinct
            responseFromPremises assessmentFromPremises)
  exact
    certifyRoute context .operationalScope operationalScopeRoute
      (by rfl) dependencies stepsSound
        (by decide) (by decide) (by decide)

theorem canonical_relaxation_route_is_semantically_realized
    (context : SemanticContext T)
    (firstOrderCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .firstOrderTimeDomain)
    (responseCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .linearResponse)
    (canonical :
      context.framework.canonicalDensityDescriptionAt
        context.framework.selectedSystem context.framework.selectedTemperature)
    (removed :
      context.framework.perturbationRemovedAt
        context.framework.selectedPerturbation context.framework.selectedSystem)
    (calculation : context.framework.RelaxationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .canonicalRelaxation := by
  have dependencies : routedArgument.RoutesSemanticallyCertified context.interpretAtom
      (routedArgument.routeDependencyIds canonicalRelaxationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.linearResponse, .firstOrderTimeDomain]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact responseCertificate
    · exact firstOrderCertificate
  have setup : context.framework.RelaxationSetup :=
    ⟨canonical, removed⟩
  have setupClaim :=
    atomClaim context .relaxationSetup .relaxationSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .relaxationCalculation .relaxationCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        canonicalRelaxationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateRelaxationSetup, .supplyRelaxationCalculation,
        .deriveRelaxationResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateRelaxationSetup
        .relaxationSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyRelaxationCalculation
        .relaxationCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveRelaxationResult
        [.responseResult, .relaxationSetup, .relaxationCalculation]
          .relaxationResult (by decide)
      intro premises
      have responseFromPremises := atomOfPremise context
        [.responseResult, .relaxationSetup, .relaxationCalculation]
          premises .responseResult .establishedLinearResponse
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.responseResult, .relaxationSetup, .relaxationCalculation]
          premises .relaxationSetup .relaxationSetup
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.responseResult, .relaxationSetup, .relaxationCalculation]
          premises .relaxationCalculation .relaxationCalculation
            (by simp) (by rfl)
      exact atomClaim context .relaxationResult
        .canonicalRelaxationConclusion (by rfl)
        (context.framework
          |>.canonical_relaxation_establishes_relaxation_function
            responseFromPremises setupFromPremises calculationFromPremises)
  exact
    certifyRoute context .canonicalRelaxation
      canonicalRelaxationRoute (by rfl) dependencies stepsSound
        (by decide) (by decide) (by decide)

theorem relaxation_and_static_limits_route_is_semantically_realized
    (context : SemanticContext T)
    (firstOrderCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .firstOrderTimeDomain)
    (relaxationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .canonicalRelaxation)
    (responseCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .linearResponse)
    (calculation : context.framework.StaticResponseCalculation)
    (equalityBridge : context.framework.StaticEqualityBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .relaxationAndStaticLimits := by
  have dependencies : routedArgument.RoutesSemanticallyCertified context.interpretAtom
      (routedArgument.routeDependencyIds staticLimitsRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.canonicalRelaxation, .linearResponse, .firstOrderTimeDomain]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact relaxationCertificate
    · exact responseCertificate
    · exact firstOrderCertificate
  have calculationClaim :=
    atomClaim context .staticCalculation .staticResponseCalculation
      (by rfl) calculation
  have equalityBridgeClaim :=
    atomClaim context .staticEqualityBridge .staticEqualityBridge
      (by rfl) equalityBridge
  have stepsSound :
      argument.StepsSound context.interpretAtom staticLimitsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyStaticCalculation, .supplyStaticEqualityBridge,
        .deriveStaticResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyStaticCalculation
        .staticCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .supplyStaticEqualityBridge
        .staticEqualityBridge (by decide) equalityBridgeClaim
    · apply certifyPremiseAwareStep context .deriveStaticResult
        [.relaxationResult, .staticCalculation, .staticEqualityBridge]
          .staticResult (by decide)
      intro premises
      have relaxationFromPremises := atomOfPremise context
        [.relaxationResult, .staticCalculation, .staticEqualityBridge]
          premises .relaxationResult .canonicalRelaxationConclusion
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.relaxationResult, .staticCalculation, .staticEqualityBridge]
          premises .staticCalculation .staticResponseCalculation
            (by simp) (by rfl)
      have equalityBridgeFromPremises := atomOfPremise context
        [.relaxationResult, .staticCalculation, .staticEqualityBridge]
          premises .staticEqualityBridge .staticEqualityBridge
            (by simp) (by rfl)
      exact atomClaim context .staticResult .staticResponseConclusion
        (by rfl)
        (context.framework
          |>.static_limit_calculation_separates_static_and_isothermal_response
            relaxationFromPremises calculationFromPremises
              equalityBridgeFromPremises)
  exact
    certifyRoute context .relaxationAndStaticLimits
      staticLimitsRoute (by rfl) dependencies stepsSound
        (by decide) (by decide) (by decide)

theorem correlation_response_route_is_semantically_realized
    (context : SemanticContext T)
    (firstOrderCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .firstOrderTimeDomain)
    (relaxationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .canonicalRelaxation)
    (responseCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .linearResponse)
    (centeredConjugate :
      context.framework.centeredObservableAt
        context.framework.conjugateObservable context.framework.selectedSystem)
    (centeredResponse :
      context.framework.centeredObservableAt
        context.framework.selectedObservable context.framework.selectedSystem)
    (calculation : context.framework.CorrelationCalculation)
    (classicalLimitBridge :
      context.framework.ClassicalCorrelationLimitBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .correlationResponse := by
  have dependencies : routedArgument.RoutesSemanticallyCertified context.interpretAtom
      (routedArgument.routeDependencyIds correlationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.canonicalRelaxation, .linearResponse, .firstOrderTimeDomain]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact relaxationCertificate
    · exact responseCertificate
    · exact firstOrderCertificate
  have setup : context.framework.CorrelationSetup :=
    ⟨centeredConjugate, centeredResponse⟩
  have setupClaim :=
    atomClaim context .correlationSetup .correlationSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .correlationCalculation .correlationCalculation
      (by rfl) calculation
  have bridgeClaim :=
    atomClaim context .classicalLimitBridge
      .classicalCorrelationLimitBridge (by rfl) classicalLimitBridge
  have stepsSound :
      argument.StepsSound context.interpretAtom correlationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCorrelationSetup, .supplyCorrelationCalculation,
        .supplyClassicalLimitBridge, .deriveCorrelationResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateCorrelationSetup
        .correlationSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyCorrelationCalculation
        .correlationCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .supplyClassicalLimitBridge
        .classicalLimitBridge (by decide) bridgeClaim
    · apply certifyPremiseAwareStep context .deriveCorrelationResult
        [.relaxationResult, .correlationSetup, .correlationCalculation,
          .classicalLimitBridge]
          .correlationResult (by decide)
      intro premises
      have relaxationFromPremises := atomOfPremise context
        [.relaxationResult, .correlationSetup, .correlationCalculation,
          .classicalLimitBridge]
          premises .relaxationResult .canonicalRelaxationConclusion
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.relaxationResult, .correlationSetup, .correlationCalculation,
          .classicalLimitBridge]
          premises .correlationSetup .correlationSetup
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.relaxationResult, .correlationSetup, .correlationCalculation,
          .classicalLimitBridge]
          premises .correlationCalculation .correlationCalculation
            (by simp) (by rfl)
      have bridgeFromPremises := atomOfPremise context
        [.relaxationResult, .correlationSetup, .correlationCalculation,
          .classicalLimitBridge]
          premises .classicalLimitBridge .classicalCorrelationLimitBridge
            (by simp) (by rfl)
      exact atomClaim context .correlationResult
        .correlationResponseConclusion (by rfl)
        (context.framework
          |>.equilibrium_correlation_calculation_yields_response_relation
            relaxationFromPremises setupFromPremises
              calculationFromPremises bridgeFromPremises)
  exact
    certifyRoute context .correlationResponse correlationRoute
      (by rfl) dependencies stepsSound
        (by decide) (by decide) (by decide)

theorem magnetic_and_conduction_route_is_semantically_realized
    (context : SemanticContext T)
    (firstOrderCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .firstOrderTimeDomain)
    (correlationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .correlationResponse)
    (relaxationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .canonicalRelaxation)
    (responseCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .linearResponse)
    (magneticPerturbation :
      context.framework.magneticFieldPerturbsMomentAt
        context.framework.selectedField context.framework.magneticMoment
          context.framework.magneticSystem)
    (electricPerturbation :
      context.framework.electricFieldPerturbsChargePositionAt
        context.framework.electricForce context.framework.conductionSystem)
    (magneticResponse :
      context.framework.observableSelectedForResponseAt
        context.framework.magneticMoment context.framework.magneticSystem)
    (electricResponse :
      context.framework.observableSelectedForResponseAt
        context.framework.electricCurrent context.framework.conductionSystem)
    (calculation : context.framework.ApplicationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .magneticAndConduction := by
  have dependencies : routedArgument.RoutesSemanticallyCertified context.interpretAtom
      (routedArgument.routeDependencyIds applicationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.correlationResponse, .canonicalRelaxation, .linearResponse, .firstOrderTimeDomain]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact correlationCertificate
    · exact relaxationCertificate
    · exact responseCertificate
    · exact firstOrderCertificate
  have setup : context.framework.ApplicationSetup :=
    ⟨magneticPerturbation, electricPerturbation,
      magneticResponse, electricResponse⟩
  have setupClaim :=
    atomClaim context .applicationSetup .applicationSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .applicationCalculation .applicationCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom applicationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateApplicationSetup, .supplyApplicationCalculation,
        .deriveApplicationResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateApplicationSetup
        .applicationSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyApplicationCalculation
        .applicationCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveApplicationResult
        [.correlationResult, .applicationSetup, .applicationCalculation]
          .applicationResult (by decide)
      intro premises
      have correlationFromPremises := atomOfPremise context
        [.correlationResult, .applicationSetup, .applicationCalculation]
          premises .correlationResult .correlationResponseConclusion
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.correlationResult, .applicationSetup, .applicationCalculation]
          premises .applicationSetup .applicationSetup
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.correlationResult, .applicationSetup, .applicationCalculation]
          premises .applicationCalculation .applicationCalculation
            (by simp) (by rfl)
      exact atomClaim context .applicationResult .exactApplicationConclusion
        (by rfl)
        (context.framework
          |>.magnetic_and_conduction_applications_retain_exact_abstract_formulas
            correlationFromPremises setupFromPremises
              calculationFromPremises)
  exact
    certifyRoute context .magneticAndConduction applicationRoute
      (by rfl) dependencies stepsSound
        (by decide) (by decide) (by decide)

theorem field_reversed_reciprocity_route_is_semantically_realized
    (context : SemanticContext T)
    (firstOrderCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .firstOrderTimeDomain)
    (applicationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .magneticAndConduction)
    (correlationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .correlationResponse)
    (relaxationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .canonicalRelaxation)
    (responseCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .linearResponse)
    (timeReversal :
      context.framework.timeReversalAdmissibleAt
        context.framework.conductionSystem context.framework.selectedField)
    (fieldReversal :
      context.framework.fieldReversalCalculatedAt
        context.framework.selectedField context.framework.reversedField)
    (formulaFieldReversal :
      context.framework.reciprocityFormulaData.reverseField
        context.framework.selectedField = context.framework.reversedField)
    (physicalSigns :
      context.framework.reciprocityFormulaData.HasPhysicalTimeReversalSignsAt
        context.framework.leftComponent context.framework.rightComponent)
    (frequencyReversalInvolutive :
      context.framework.reciprocityFormulaData.FrequencyReversalIsInvolutive)
    (fieldReversalInvolutive :
      context.framework.reciprocityFormulaData.FieldReversalIsInvolutive)
    (calculation : context.framework.ReciprocityCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .fieldReversedReciprocity := by
  have dependencies : routedArgument.RoutesSemanticallyCertified context.interpretAtom
      (routedArgument.routeDependencyIds reciprocityRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.magneticAndConduction, .correlationResponse, .canonicalRelaxation, .linearResponse, .firstOrderTimeDomain]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact applicationCertificate
    · exact correlationCertificate
    · exact relaxationCertificate
    · exact responseCertificate
    · exact firstOrderCertificate
  have setup : context.framework.ReciprocitySetup :=
    ⟨timeReversal, fieldReversal, formulaFieldReversal, physicalSigns,
      frequencyReversalInvolutive, fieldReversalInvolutive⟩
  have setupClaim :=
    atomClaim context .reciprocitySetup .reciprocitySetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .reciprocityCalculation .reciprocityCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom reciprocityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateReciprocitySetup, .supplyReciprocityCalculation,
        .deriveReciprocityResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateReciprocitySetup
        .reciprocitySetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyReciprocityCalculation
        .reciprocityCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveReciprocityResult
        [.applicationResult, .reciprocitySetup, .reciprocityCalculation]
          .reciprocityResult (by decide)
      intro premises
      have applicationFromPremises := atomOfPremise context
        [.applicationResult, .reciprocitySetup, .reciprocityCalculation]
          premises .applicationResult .exactApplicationConclusion
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.applicationResult, .reciprocitySetup, .reciprocityCalculation]
          premises .reciprocitySetup .reciprocitySetup
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.applicationResult, .reciprocitySetup, .reciprocityCalculation]
          premises .reciprocityCalculation .reciprocityCalculation
            (by simp) (by rfl)
      exact atomClaim context .reciprocityResult .reciprocityConclusion
        (by rfl)
        (context.framework
          |>.time_reversal_calculation_yields_field_reversed_reciprocity
            applicationFromPremises setupFromPremises
              calculationFromPremises)
  exact
    certifyRoute context .fieldReversedReciprocity
      reciprocityRoute (by rfl) dependencies stepsSound
        (by decide) (by decide) (by decide)

theorem fluctuation_dissipation_route_is_semantically_realized
    (context : SemanticContext T)
    (firstOrderCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .firstOrderTimeDomain)
    (applicationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .magneticAndConduction)
    (correlationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .correlationResponse)
    (relaxationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .canonicalRelaxation)
    (responseCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .linearResponse)
    (valid :
      context.framework.validity.validAt
        context.framework.conductionSystem
          context.framework.nearEquilibriumRegime)
    (equilibrium :
      context.framework.equilibriumAt
        context.framework.conductionSystem
          context.framework.selectedTemperature
            context.framework.nearEquilibriumRegime)
    (positiveInverseTemperature :
      0 <
        context.framework.inverseTemperatureValue
          context.framework.selectedTemperature)
    (linear :
      context.framework.linearDissipativeAt
        context.framework.conductionSystem
          context.framework.nearEquilibriumRegime)
    (force :
      context.framework.generalizedElectricForceFor
        context.framework.electricForce context.framework.conductionSystem)
    (fluctuation :
      context.framework.spontaneousCurrentFluctuationAt
        context.framework.conductionSystem context.framework.electricForce
          context.framework.nearEquilibriumRegime)
    (frequencyInSector :
      context.framework.selectedFrequencySector
        context.framework.selectedFrequency)
    (calculation : context.framework.ConductivityFDTCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .fluctuationDissipation := by
  have dependencies : routedArgument.RoutesSemanticallyCertified context.interpretAtom
      (routedArgument.routeDependencyIds fdtRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.magneticAndConduction, .correlationResponse, .canonicalRelaxation, .linearResponse, .firstOrderTimeDomain]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact applicationCertificate
    · exact correlationCertificate
    · exact relaxationCertificate
    · exact responseCertificate
    · exact firstOrderCertificate
  have setup : context.framework.ConductivityFDTSetup :=
    ⟨valid, equilibrium, positiveInverseTemperature, linear, force,
      fluctuation, frequencyInSector⟩
  have setupClaim :=
    atomClaim context .fdtSetup .conductivityFDTSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .fdtCalculation .conductivityFDTCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom fdtRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFDTSetup, .supplyFDTCalculation, .deriveFDTResult,
        .realizeSharedFDT]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateFDTSetup
        .fdtSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyFDTCalculation
        .fdtCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveFDTResult
        [.applicationResult, .fdtSetup, .fdtCalculation] .fdtResult
          (by decide)
      intro premises
      have applicationFromPremises := atomOfPremise context
        [.applicationResult, .fdtSetup, .fdtCalculation] premises
          .applicationResult .exactApplicationConclusion
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.applicationResult, .fdtSetup, .fdtCalculation] premises
          .fdtSetup .conductivityFDTSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.applicationResult, .fdtSetup, .fdtCalculation] premises
          .fdtCalculation .conductivityFDTCalculation
            (by simp) (by rfl)
      exact atomClaim context .fdtResult .conductivityFDTConclusion
        (by rfl)
        (context.framework
          |>.conductivity_correlation_calculation_establishes_kubo_fdt
            applicationFromPremises setupFromPremises
              calculationFromPremises)
    · apply certifyPremiseAwareStep context .realizeSharedFDT
        [.fdtResult] .sharedFDTResult (by decide)
      intro premises
      have fdtFromPremises := atomOfPremise context
        [.fdtResult] premises .fdtResult .conductivityFDTConclusion
          (by simp) (by rfl)
      exact atomClaim context .sharedFDTResult .sharedNoiseDissipation
        (by rfl)
        (context.framework
          |>.conductivity_fdt_conclusion_realizes_shared_noise_dissipation
            fdtFromPremises)
  exact
    certifyRoute context .fluctuationDissipation fdtRoute
      (by rfl) dependencies stepsSound
        (by decide) (by decide) (by decide)

theorem sum_rules_route_is_semantically_realized
    (context : SemanticContext T)
    (firstOrderCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .firstOrderTimeDomain)
    (applicationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .magneticAndConduction)
    (fdtCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .fluctuationDissipation)
    (correlationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .correlationResponse)
    (relaxationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .canonicalRelaxation)
    (responseCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .linearResponse)
    (calculation : context.framework.SumRuleCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .sumRules := by
  have dependencies : routedArgument.RoutesSemanticallyCertified context.interpretAtom
      (routedArgument.routeDependencyIds sumRuleRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.magneticAndConduction, .fluctuationDissipation, .correlationResponse, .canonicalRelaxation, .linearResponse, .firstOrderTimeDomain]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact applicationCertificate
    · exact fdtCertificate
    · exact correlationCertificate
    · exact relaxationCertificate
    · exact responseCertificate
    · exact firstOrderCertificate
  have calculationClaim :=
    atomClaim context .sumRuleCalculation .sumRuleCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom sumRuleRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplySumRuleCalculation, .deriveSumRuleResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .supplySumRuleCalculation
        .sumRuleCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveSumRuleResult
        [.applicationResult, .fdtResult, .sumRuleCalculation]
          .sumRuleResult (by decide)
      intro premises
      have applicationFromPremises := atomOfPremise context
        [.applicationResult, .fdtResult, .sumRuleCalculation]
          premises .applicationResult .exactApplicationConclusion
            (by simp) (by rfl)
      have fdtFromPremises := atomOfPremise context
        [.applicationResult, .fdtResult, .sumRuleCalculation]
          premises .fdtResult .conductivityFDTConclusion
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.applicationResult, .fdtResult, .sumRuleCalculation]
          premises .sumRuleCalculation .sumRuleCalculation
            (by simp) (by rfl)
      exact atomClaim context .sumRuleResult .sumRuleConclusion
        (by rfl)
        (context.framework
          |>.exact_admittance_formulas_yield_scoped_sum_rules
            applicationFromPremises fdtFromPremises
              calculationFromPremises)
  exact
    certifyRoute context .sumRules sumRuleRoute
      (by rfl) dependencies stepsSound
        (by decide) (by decide) (by decide)

theorem einstein_relations_route_is_semantically_realized
    (context : SemanticContext T)
    (firstOrderCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .firstOrderTimeDomain)
    (fdtCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .fluctuationDissipation)
    (applicationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .magneticAndConduction)
    (correlationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .correlationResponse)
    (relaxationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .canonicalRelaxation)
    (responseCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .linearResponse)
    (classical :
      context.framework.independentParticleClassicalLimitAt
        context.framework.conductionSystem)
    (decay :
      context.framework.velocityCorrelationDecaysAt
        context.framework.conductionSystem)
    (calculation : context.framework.EinsteinCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .einsteinRelations := by
  have dependencies : routedArgument.RoutesSemanticallyCertified context.interpretAtom
      (routedArgument.routeDependencyIds einsteinRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.fluctuationDissipation, .magneticAndConduction, .correlationResponse, .canonicalRelaxation, .linearResponse, .firstOrderTimeDomain]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact fdtCertificate
    · exact applicationCertificate
    · exact correlationCertificate
    · exact relaxationCertificate
    · exact responseCertificate
    · exact firstOrderCertificate
  have setup : context.framework.EinsteinSetup :=
    ⟨classical, decay⟩
  have setupClaim :=
    atomClaim context .einsteinSetup .einsteinSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .einsteinCalculation .einsteinCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom einsteinRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateEinsteinSetup, .supplyEinsteinCalculation,
        .deriveEinsteinResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateEinsteinSetup
        .einsteinSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyEinsteinCalculation
        .einsteinCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveEinsteinResult
        [.fdtResult, .einsteinSetup, .einsteinCalculation]
          .einsteinResult (by decide)
      intro premises
      have fdtFromPremises := atomOfPremise context
        [.fdtResult, .einsteinSetup, .einsteinCalculation]
          premises .fdtResult .conductivityFDTConclusion
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.fdtResult, .einsteinSetup, .einsteinCalculation]
          premises .einsteinSetup .einsteinSetup
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.fdtResult, .einsteinSetup, .einsteinCalculation]
          premises .einsteinCalculation .einsteinCalculation
            (by simp) (by rfl)
      exact atomClaim context .einsteinResult .einsteinConclusion
        (by rfl)
        (context.framework
          |>.conductivity_correlation_yields_einstein_relations
            fdtFromPremises setupFromPremises calculationFromPremises)
  exact
    certifyRoute context .einsteinRelations einsteinRoute
      (by rfl) dependencies stepsSound
        (by decide) (by decide) (by decide)

/-- Raw paper-local inputs construct every Kubo route in source order. -/
theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (setup : context.framework.LinearResponseSetup)
    (responseCalculation : context.framework.LinearResponseCalculation)
    (assessment :
      context.framework.OperationalInterpretationAssessment)
    (canonical :
      context.framework.canonicalDensityDescriptionAt
        context.framework.selectedSystem context.framework.selectedTemperature)
    (removed :
      context.framework.perturbationRemovedAt
        context.framework.selectedPerturbation context.framework.selectedSystem)
    (relaxationCalculation : context.framework.RelaxationCalculation)
    (staticCalculation : context.framework.StaticResponseCalculation)
    (staticEqualityBridge : context.framework.StaticEqualityBridge)
    (centeredConjugate :
      context.framework.centeredObservableAt
        context.framework.conjugateObservable context.framework.selectedSystem)
    (centeredResponse :
      context.framework.centeredObservableAt
        context.framework.selectedObservable context.framework.selectedSystem)
    (correlationCalculation : context.framework.CorrelationCalculation)
    (classicalLimitBridge :
      context.framework.ClassicalCorrelationLimitBridge)
    (magneticPerturbation :
      context.framework.magneticFieldPerturbsMomentAt
        context.framework.selectedField context.framework.magneticMoment
          context.framework.magneticSystem)
    (electricPerturbation :
      context.framework.electricFieldPerturbsChargePositionAt
        context.framework.electricForce context.framework.conductionSystem)
    (magneticResponse :
      context.framework.observableSelectedForResponseAt
        context.framework.magneticMoment context.framework.magneticSystem)
    (electricResponse :
      context.framework.observableSelectedForResponseAt
        context.framework.electricCurrent context.framework.conductionSystem)
    (applicationCalculation : context.framework.ApplicationCalculation)
    (timeReversal :
      context.framework.timeReversalAdmissibleAt
        context.framework.conductionSystem context.framework.selectedField)
    (fieldReversal :
      context.framework.fieldReversalCalculatedAt
        context.framework.selectedField context.framework.reversedField)
    (formulaFieldReversal :
      context.framework.reciprocityFormulaData.reverseField
        context.framework.selectedField = context.framework.reversedField)
    (physicalSigns :
      context.framework.reciprocityFormulaData.HasPhysicalTimeReversalSignsAt
        context.framework.leftComponent context.framework.rightComponent)
    (frequencyReversalInvolutive :
      context.framework.reciprocityFormulaData.FrequencyReversalIsInvolutive)
    (fieldReversalInvolutive :
      context.framework.reciprocityFormulaData.FieldReversalIsInvolutive)
    (reciprocityCalculation : context.framework.ReciprocityCalculation)
    (valid :
      context.framework.validity.validAt
        context.framework.conductionSystem
          context.framework.nearEquilibriumRegime)
    (equilibrium :
      context.framework.equilibriumAt
        context.framework.conductionSystem
          context.framework.selectedTemperature
            context.framework.nearEquilibriumRegime)
    (positiveInverseTemperature :
      0 <
        context.framework.inverseTemperatureValue
          context.framework.selectedTemperature)
    (linear :
      context.framework.linearDissipativeAt
        context.framework.conductionSystem
          context.framework.nearEquilibriumRegime)
    (force :
      context.framework.generalizedElectricForceFor
        context.framework.electricForce context.framework.conductionSystem)
    (fluctuation :
      context.framework.spontaneousCurrentFluctuationAt
        context.framework.conductionSystem context.framework.electricForce
          context.framework.nearEquilibriumRegime)
    (frequencyInSector :
      context.framework.selectedFrequencySector
        context.framework.selectedFrequency)
    (fdtCalculation : context.framework.ConductivityFDTCalculation)
    (sumRuleCalculation : context.framework.SumRuleCalculation)
    (classical :
      context.framework.independentParticleClassicalLimitAt
        context.framework.conductionSystem)
    (decay :
      context.framework.velocityCorrelationDecaysAt
        context.framework.conductionSystem)
    (einsteinCalculation : context.framework.EinsteinCalculation) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have firstOrderCertificate := first_order_time_domain_route_is_semantically_realized
    context setup (responseCalculation setup).1
  have linearResponseCertificate :=
    linear_response_route_is_semantically_realized
      context setup responseCalculation
  have operationalScopeCertificate :=
    operational_scope_route_is_semantically_realized
      context firstOrderCertificate linearResponseCertificate assessment
  have canonicalRelaxationCertificate :=
    canonical_relaxation_route_is_semantically_realized
      context firstOrderCertificate linearResponseCertificate canonical removed
        relaxationCalculation
  have staticLimitsCertificate :=
    relaxation_and_static_limits_route_is_semantically_realized
      context firstOrderCertificate canonicalRelaxationCertificate linearResponseCertificate
        staticCalculation
        staticEqualityBridge
  have correlationCertificate :=
    correlation_response_route_is_semantically_realized
      context firstOrderCertificate canonicalRelaxationCertificate linearResponseCertificate
        centeredConjugate
        centeredResponse correlationCalculation classicalLimitBridge
  have applicationsCertificate :=
    magnetic_and_conduction_route_is_semantically_realized
      context firstOrderCertificate correlationCertificate canonicalRelaxationCertificate
        linearResponseCertificate magneticPerturbation
        electricPerturbation magneticResponse electricResponse
          applicationCalculation
  have reciprocityCertificate :=
    field_reversed_reciprocity_route_is_semantically_realized
      context firstOrderCertificate applicationsCertificate correlationCertificate
        canonicalRelaxationCertificate linearResponseCertificate
          timeReversal fieldReversal formulaFieldReversal physicalSigns
            frequencyReversalInvolutive fieldReversalInvolutive
          reciprocityCalculation
  have fdtCertificate :=
    fluctuation_dissipation_route_is_semantically_realized
      context firstOrderCertificate applicationsCertificate correlationCertificate
        canonicalRelaxationCertificate linearResponseCertificate
          valid equilibrium positiveInverseTemperature linear force
        fluctuation frequencyInSector fdtCalculation
  have sumRulesCertificate :=
    sum_rules_route_is_semantically_realized
      context firstOrderCertificate applicationsCertificate fdtCertificate correlationCertificate
        canonicalRelaxationCertificate linearResponseCertificate
          sumRuleCalculation
  have einsteinCertificate :=
    einstein_relations_route_is_semantically_realized
      context firstOrderCertificate fdtCertificate applicationsCertificate correlationCertificate
        canonicalRelaxationCertificate linearResponseCertificate
          classical decay einsteinCalculation
  intro routeId _
  cases routeId with
  | firstOrderTimeDomain =>
      exact first_order_time_domain_route_is_semantically_realized context setup (responseCalculation setup).1
  | linearResponse => exact linearResponseCertificate
  | operationalScope => exact operationalScopeCertificate
  | canonicalRelaxation => exact canonicalRelaxationCertificate
  | relaxationAndStaticLimits => exact staticLimitsCertificate
  | correlationResponse => exact correlationCertificate
  | magneticAndConduction => exact applicationsCertificate
  | fieldReversedReciprocity => exact reciprocityCertificate
  | fluctuationDissipation => exact fdtCertificate
  | sumRules => exact sumRulesCertificate
  | einsteinRelations => exact einsteinCertificate

/-- No completed route certificate is needed to cover a route identifier. -/
theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (setup : context.framework.LinearResponseSetup)
    (responseCalculation : context.framework.LinearResponseCalculation)
    (assessment :
      context.framework.OperationalInterpretationAssessment)
    (canonical :
      context.framework.canonicalDensityDescriptionAt
        context.framework.selectedSystem context.framework.selectedTemperature)
    (removed :
      context.framework.perturbationRemovedAt
        context.framework.selectedPerturbation context.framework.selectedSystem)
    (relaxationCalculation : context.framework.RelaxationCalculation)
    (staticCalculation : context.framework.StaticResponseCalculation)
    (staticEqualityBridge : context.framework.StaticEqualityBridge)
    (centeredConjugate :
      context.framework.centeredObservableAt
        context.framework.conjugateObservable context.framework.selectedSystem)
    (centeredResponse :
      context.framework.centeredObservableAt
        context.framework.selectedObservable context.framework.selectedSystem)
    (correlationCalculation : context.framework.CorrelationCalculation)
    (classicalLimitBridge :
      context.framework.ClassicalCorrelationLimitBridge)
    (magneticPerturbation :
      context.framework.magneticFieldPerturbsMomentAt
        context.framework.selectedField context.framework.magneticMoment
          context.framework.magneticSystem)
    (electricPerturbation :
      context.framework.electricFieldPerturbsChargePositionAt
        context.framework.electricForce context.framework.conductionSystem)
    (magneticResponse :
      context.framework.observableSelectedForResponseAt
        context.framework.magneticMoment context.framework.magneticSystem)
    (electricResponse :
      context.framework.observableSelectedForResponseAt
        context.framework.electricCurrent context.framework.conductionSystem)
    (applicationCalculation : context.framework.ApplicationCalculation)
    (timeReversal :
      context.framework.timeReversalAdmissibleAt
        context.framework.conductionSystem context.framework.selectedField)
    (fieldReversal :
      context.framework.fieldReversalCalculatedAt
        context.framework.selectedField context.framework.reversedField)
    (formulaFieldReversal :
      context.framework.reciprocityFormulaData.reverseField
        context.framework.selectedField = context.framework.reversedField)
    (physicalSigns :
      context.framework.reciprocityFormulaData.HasPhysicalTimeReversalSignsAt
        context.framework.leftComponent context.framework.rightComponent)
    (frequencyReversalInvolutive :
      context.framework.reciprocityFormulaData.FrequencyReversalIsInvolutive)
    (fieldReversalInvolutive :
      context.framework.reciprocityFormulaData.FieldReversalIsInvolutive)
    (reciprocityCalculation : context.framework.ReciprocityCalculation)
    (valid :
      context.framework.validity.validAt
        context.framework.conductionSystem
          context.framework.nearEquilibriumRegime)
    (equilibrium :
      context.framework.equilibriumAt
        context.framework.conductionSystem
          context.framework.selectedTemperature
            context.framework.nearEquilibriumRegime)
    (positiveInverseTemperature :
      0 <
        context.framework.inverseTemperatureValue
          context.framework.selectedTemperature)
    (linear :
      context.framework.linearDissipativeAt
        context.framework.conductionSystem
          context.framework.nearEquilibriumRegime)
    (force :
      context.framework.generalizedElectricForceFor
        context.framework.electricForce context.framework.conductionSystem)
    (fluctuation :
      context.framework.spontaneousCurrentFluctuationAt
        context.framework.conductionSystem context.framework.electricForce
          context.framework.nearEquilibriumRegime)
    (frequencyInSector :
      context.framework.selectedFrequencySector
        context.framework.selectedFrequency)
    (fdtCalculation : context.framework.ConductivityFDTCalculation)
    (sumRuleCalculation : context.framework.SumRuleCalculation)
    (classical :
      context.framework.independentParticleClassicalLimitAt
        context.framework.conductionSystem)
    (decay :
      context.framework.velocityCorrelationDecaysAt
        context.framework.conductionSystem)
    (einsteinCalculation : context.framework.EinsteinCalculation) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have routesCertified :=
    all_routes_are_semantically_realizable context setup
      responseCalculation assessment canonical removed relaxationCalculation
        staticCalculation staticEqualityBridge centeredConjugate
          centeredResponse correlationCalculation classicalLimitBridge
            magneticPerturbation electricPerturbation magneticResponse
              electricResponse applicationCalculation timeReversal
                fieldReversal formulaFieldReversal physicalSigns
                  frequencyReversalInvolutive fieldReversalInvolutive
                    reciprocityCalculation valid equilibrium
                      positiveInverseTemperature linear force
                      fluctuation frequencyInSector fdtCalculation
                        sumRuleCalculation classical decay einsteinCalculation
  intro routeId
  exact routesCertified routeId (by cases routeId <;> native_decide)

end SemanticContext

end PhysicsLogic.Papers.Kubo1957
