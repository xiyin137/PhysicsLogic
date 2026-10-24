import PhysicsLogic.Papers.Zamolodchikov1986
import PhysicsLogic.Papers.Zamolodchikov1986.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Zamolodchikov 1986

Every source-map atom is interpreted using paper-local RG-flow,
stress-tensor, coupling-metric, and fixed-point semantics.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Zamolodchikov1986

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : ZamolodchikovTypes) where
  framework : CTheoremFramework T

namespace SemanticContext

variable {T : ZamolodchikovTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .selectedFlowSetup =>
      context.framework.SelectedFlowSetup
  | .correlatorCFunctionConstruction =>
      context.framework.CorrelatorCFunctionConstruction
  | .runningCTracksCorrelatorCFunction =>
      context.framework.RunningCTracksCorrelatorCFunction
  | .stressTensorCorrelationCalculation =>
      context.framework.StressTensorCorrelationCalculation
  | .couplingMetricPositivityCalculation =>
      context.framework.CouplingMetricPositivityCalculation
  | .cFunctionPositivityCalculation =>
      context.framework.CFunctionPositivityCalculation
  | .positiveRunningC =>
      context.framework.PositiveRunningC
  | .pointwiseCNonincreasing =>
      context.framework.PointwiseCNonincreasing
  | .pointwiseCStrictAwayFromFixedPoints =>
      context.framework.PointwiseCStrictlyDecreasingAwayFromFixedPoints
  | .rgIntegrationCalculation =>
      context.framework.RGIntegrationCalculation
  | .runningCNonincreasing =>
      context.framework.RunningCNonincreasing
  | .strictRunningEndpointOrder =>
      context.framework.runningC context.framework.infraredScale <
        context.framework.runningC context.framework.ultravioletScale
  | .vanishingBetaContractionCalculation =>
      context.framework.VanishingBetaContractionCalculation
  | .fixedPointPerturbativeExpansionCalculation =>
      context.framework.FixedPointPerturbativeExpansionCalculation
  | .fixedPointCStationarity =>
      context.framework.FixedPointCStationarity
  | .fixedPointStressTensorCoefficientCalculation =>
      context.framework.FixedPointStressTensorCoefficientCalculation
  | .fixedPointCentralChargeCalculation =>
      context.framework.FixedPointCentralChargeCalculation
  | .endpointCentralChargeIdentification =>
      context.framework.runningC context.framework.ultravioletScale =
          context.framework.centralCharge
            context.framework.ultravioletFixedPoint ∧
        context.framework.runningC context.framework.infraredScale =
          context.framework.centralCharge context.framework.infraredFixedPoint
  | .strictCentralChargeOrder =>
      context.framework.centralCharge context.framework.infraredFixedPoint <
        context.framework.centralCharge context.framework.ultravioletFixedPoint
  | .establishedSharedRGEndpointMonotonicity =>
      context.framework.toSharedContext.EstablishedRGEndpointMonotonicityAt
        context.framework.sharedModel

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

private theorem certifyPremiseFreeAtomStep
    (context : SemanticContext T)
    (id : StepId) (conclusion : ClaimId) (atom : Atom)
    (stepLookup : argument.stepRule? id = some ([], conclusion))
    (formulaLookup :
      argument.claimFormula? conclusion = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.StepSound context.interpretAtom id :=
  certifyPremiseFreeStep context id conclusion stepLookup
    (atomClaim context conclusion atom formulaLookup holds)

private theorem atomOfPremise
    (context : SemanticContext T)
    {premiseIds : List ClaimId}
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
    (id : StepId) (premiseIds : List ClaimId)
    (conclusion : ClaimId) (atom : Atom)
    (stepLookup :
      argument.stepRule? id = some (premiseIds, conclusion))
    (formulaLookup :
      argument.claimFormula? conclusion = some (.atom atom))
    (derive :
      argument.ClaimsHold context.interpretAtom premiseIds ->
        context.interpretAtom atom) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premiseIds conclusion
      (by decide) stepLookup (fun premises =>
        atomClaim context conclusion atom formulaLookup (derive premises))

private theorem certifyIndependentRoute
    (context : SemanticContext T)
    (id : RouteId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routedArgument.route? id = some route)
    (noDependencies : route.dependsOn = [])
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
    routedArgument.RouteSemanticallyCertified context.interpretAtom id := by
  apply
    RoutedArgument.routeSemanticallyCertified_of_sound_nonreductio_steps
      routedArgument context.interpretAtom id route lookup
  · rw [
      routedArgument.routeDependencyClaims_eq_nil_of_dependsOn_eq_nil
        route noDependencies]
    intro claim claimMem
    simp at claimMem
  · exact stepsSound
  · exact derivable
  · exact noReductio
  · exact outputs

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

theorem differential_decrease_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.SelectedFlowSetup)
    (cFunction : context.framework.CorrelatorCFunctionConstruction)
    (runningTracksC :
      context.framework.RunningCTracksCorrelatorCFunction)
    (stressTensor :
      context.framework.StressTensorCorrelationCalculation)
    (positivity :
      context.framework.CouplingMetricPositivityCalculation)
    (cFunctionPositivity :
      context.framework.CFunctionPositivityCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .differentialDecrease := by
  have stepsSound :
      argument.StepsSound context.interpretAtom differentialRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFlowSetup, .constructCorrelatorCFunction,
        .linkRunningCToCorrelatorCFunction, .supplyStressTensorCalculation,
        .supplyMetricPositivity, .supplyCFunctionPositivity,
        .derivePositiveRunningC, .derivePointwiseNonincrease,
        .deriveStrictDecreaseAwayFromFixedPoints]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateFlowSetup
        .setup .selectedFlowSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .constructCorrelatorCFunction
        .correlatorCFunction .correlatorCFunctionConstruction
          (by decide) (by rfl) cFunction
    · exact certifyPremiseFreeAtomStep
        context .linkRunningCToCorrelatorCFunction
        .runningCTracks .runningCTracksCorrelatorCFunction
          (by decide) (by rfl) runningTracksC
    · exact certifyPremiseFreeAtomStep
        context .supplyStressTensorCalculation
        .stressTensorCalculation .stressTensorCorrelationCalculation
          (by decide) (by rfl) stressTensor
    · exact certifyPremiseFreeAtomStep context .supplyMetricPositivity
        .metricPositivity .couplingMetricPositivityCalculation
          (by decide) (by rfl) positivity
    · exact certifyPremiseFreeAtomStep context .supplyCFunctionPositivity
        .cFunctionPositivity .cFunctionPositivityCalculation
          (by decide) (by rfl) cFunctionPositivity
    · exact certifyPremiseAwareStep context .derivePositiveRunningC
        [.setup, .correlatorCFunction, .runningCTracks, .cFunctionPositivity]
        .positiveRunningC .positiveRunningC
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.c_function_positivity_and_running_identification_give_positive_running_c
                (atomOfPremise context premises .setup .selectedFlowSetup
                  (by simp) (by rfl))
                (atomOfPremise context premises .correlatorCFunction
                  .correlatorCFunctionConstruction (by simp) (by rfl))
                (atomOfPremise context premises .runningCTracks
                  .runningCTracksCorrelatorCFunction (by simp) (by rfl))
                (atomOfPremise context premises .cFunctionPositivity
                  .cFunctionPositivityCalculation (by simp) (by rfl))
    · exact certifyPremiseAwareStep context .derivePointwiseNonincrease
        [.setup, .correlatorCFunction, .stressTensorCalculation,
          .metricPositivity]
        .pointwiseNonincrease .pointwiseCNonincreasing
          (by decide) (by rfl) fun premises =>
            (context.framework
              |>.stress_tensor_identity_and_positivity_give_pointwise_decrease
                (atomOfPremise context premises .setup .selectedFlowSetup
                  (by simp) (by rfl))
                (atomOfPremise context premises .correlatorCFunction
                  .correlatorCFunctionConstruction (by simp) (by rfl))
                (atomOfPremise context premises .stressTensorCalculation
                  .stressTensorCorrelationCalculation (by simp) (by rfl))
                (atomOfPremise context premises .metricPositivity
                  .couplingMetricPositivityCalculation (by simp) (by rfl))).1
    · exact certifyPremiseAwareStep
        context .deriveStrictDecreaseAwayFromFixedPoints
        [.setup, .correlatorCFunction, .stressTensorCalculation,
          .metricPositivity]
        .strictAway .pointwiseCStrictAwayFromFixedPoints
          (by decide) (by rfl) fun premises =>
            (context.framework
              |>.stress_tensor_identity_and_positivity_give_pointwise_decrease
                (atomOfPremise context premises .setup .selectedFlowSetup
                  (by simp) (by rfl))
                (atomOfPremise context premises .correlatorCFunction
                  .correlatorCFunctionConstruction (by simp) (by rfl))
                (atomOfPremise context premises .stressTensorCalculation
                  .stressTensorCorrelationCalculation (by simp) (by rfl))
                (atomOfPremise context premises .metricPositivity
                  .couplingMetricPositivityCalculation (by simp) (by rfl))).2
  exact
    certifyIndependentRoute context .differentialDecrease differentialRoute
      (by rfl) (by rfl) stepsSound (by rfl) (by rfl) (by rfl)

theorem integrated_flow_route_is_semantically_realized
    (context : SemanticContext T)
    (differentialCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .differentialDecrease)
    (integration : context.framework.RGIntegrationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .integratedFlow := by
  have stepsSound :
      argument.StepsSound context.interpretAtom integratedRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyIntegrationCalculation, .deriveRunningNonincrease,
        .deriveStrictRunningOrder]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .supplyIntegrationCalculation
        .integrationCalculation .rgIntegrationCalculation
          (by decide) (by rfl) integration
    · exact certifyPremiseAwareStep context .deriveRunningNonincrease
        [.runningCTracks, .pointwiseNonincrease, .strictAway,
          .integrationCalculation]
        .runningNonincrease .runningCNonincreasing
          (by decide) (by rfl) fun premises =>
            (atomOfPremise context premises .integrationCalculation
              .rgIntegrationCalculation (by simp) (by rfl))
              (atomOfPremise context premises .runningCTracks
                .runningCTracksCorrelatorCFunction (by simp) (by rfl))
              (atomOfPremise context premises .pointwiseNonincrease
                .pointwiseCNonincreasing (by simp) (by rfl))
              (atomOfPremise context premises .strictAway
                .pointwiseCStrictAwayFromFixedPoints (by simp) (by rfl))
              |>.1
    · exact certifyPremiseAwareStep context .deriveStrictRunningOrder
        [.runningCTracks, .pointwiseNonincrease, .strictAway,
          .integrationCalculation]
        .strictRunningOrder .strictRunningEndpointOrder
          (by decide) (by rfl) fun premises =>
            (atomOfPremise context premises .integrationCalculation
              .rgIntegrationCalculation (by simp) (by rfl))
              (atomOfPremise context premises .runningCTracks
                .runningCTracksCorrelatorCFunction (by simp) (by rfl))
              (atomOfPremise context premises .pointwiseNonincrease
                .pointwiseCNonincreasing (by simp) (by rfl))
              (atomOfPremise context premises .strictAway
                .pointwiseCStrictAwayFromFixedPoints (by simp) (by rfl))
              |>.2
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds integratedRoute) := by
    intro routeId routeMem
    change routeId ∈ [.differentialDecrease] at routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact differentialCertificate
  exact
    certifyRoute context .integratedFlow integratedRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem endpoint_identification_route_is_semantically_realized
    (context : SemanticContext T)
    (differentialCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .differentialDecrease)
    (vanishingContractions :
      context.framework.VanishingBetaContractionCalculation)
    (fixedPointExpansion :
      context.framework.FixedPointPerturbativeExpansionCalculation)
    (fixedPointCoefficient :
      context.framework.FixedPointStressTensorCoefficientCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .endpointIdentification := by
  have stepsSound :
      argument.StepsSound context.interpretAtom endpointRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyVanishingBetaContractionCalculation,
        .supplyFixedPointPerturbativeExpansion,
        .deriveFixedPointStationarity,
        .supplyFixedPointStressTensorCoefficientCalculation,
        .deriveFixedPointCentralChargeCalculation,
        .identifyEndpointCentralCharges]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep
        context .supplyVanishingBetaContractionCalculation
        .vanishingBetaContractions .vanishingBetaContractionCalculation
          (by decide) (by rfl) vanishingContractions
    · exact certifyPremiseFreeAtomStep
        context .supplyFixedPointPerturbativeExpansion
        .fixedPointExpansion .fixedPointPerturbativeExpansionCalculation
          (by decide) (by rfl) fixedPointExpansion
    · exact certifyPremiseAwareStep context .deriveFixedPointStationarity
        [.setup, .fixedPointExpansion]
        .fixedPointStationarity .fixedPointCStationarity
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.fixed_point_perturbative_expansion_proves_c_stationarity
                (atomOfPremise context premises .setup .selectedFlowSetup
                  (by simp) (by rfl))
                (atomOfPremise context premises .fixedPointExpansion
                  .fixedPointPerturbativeExpansionCalculation
                    (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep
        context .supplyFixedPointStressTensorCoefficientCalculation
        .fixedPointCoefficient .fixedPointStressTensorCoefficientCalculation
          (by decide) (by rfl) fixedPointCoefficient
    · exact certifyPremiseAwareStep
        context .deriveFixedPointCentralChargeCalculation
        [.setup, .correlatorCFunction, .runningCTracks,
          .vanishingBetaContractions, .fixedPointCoefficient]
        .fixedPointCalculation .fixedPointCentralChargeCalculation
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.correlator_c_function_and_fixed_point_data_supply_fixed_point_calculation
                (atomOfPremise context premises .correlatorCFunction
                  .correlatorCFunctionConstruction (by simp) (by rfl))
                (atomOfPremise context premises .runningCTracks
                  .runningCTracksCorrelatorCFunction (by simp) (by rfl))
                (atomOfPremise context premises .vanishingBetaContractions
                  .vanishingBetaContractionCalculation (by simp) (by rfl))
                (atomOfPremise context premises .fixedPointCoefficient
                  .fixedPointStressTensorCoefficientCalculation
                    (by simp) (by rfl))
    · exact certifyPremiseAwareStep
        context .identifyEndpointCentralCharges
        [.setup, .fixedPointCalculation] .endpointIdentification
        .endpointCentralChargeIdentification
          (by decide) (by rfl) fun premises =>
            (atomOfPremise context premises .fixedPointCalculation
              .fixedPointCentralChargeCalculation (by simp) (by rfl))
              (atomOfPremise context premises .setup .selectedFlowSetup
                (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds endpointRoute) := by
    intro routeId routeMem
    change routeId ∈ [.differentialDecrease] at routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact differentialCertificate
  exact
    certifyRoute context .endpointIdentification endpointRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem complete_c_theorem_route_is_semantically_realized
    (context : SemanticContext T)
    (differentialCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .differentialDecrease)
    (integratedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .integratedFlow)
    (endpointCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .endpointIdentification) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeCTheorem := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.deriveStrictCentralChargeOrder,
        .realizeSharedEndpointMonotonicity]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseAwareStep context .deriveStrictCentralChargeOrder
        [.strictRunningOrder, .endpointIdentification]
        .centralChargeOrder .strictCentralChargeOrder
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.strict_running_order_and_endpoint_identification_establish_central_charge_order
                (atomOfPremise context premises .strictRunningOrder
                  .strictRunningEndpointOrder (by simp) (by rfl))
                (atomOfPremise context premises .endpointIdentification
                  .endpointCentralChargeIdentification (by simp) (by rfl))
    · exact certifyPremiseAwareStep
        context .realizeSharedEndpointMonotonicity
        [.setup, .runningNonincrease, .endpointIdentification,
          .centralChargeOrder]
        .sharedMonotonicity .establishedSharedRGEndpointMonotonicity
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.selected_flow_and_checked_outputs_establish_shared_rg_endpoint_monotonicity
                (atomOfPremise context premises .setup .selectedFlowSetup
                  (by simp) (by rfl))
                (atomOfPremise context premises .runningNonincrease
                  .runningCNonincreasing (by simp) (by rfl))
                (atomOfPremise context premises .endpointIdentification
                  .endpointCentralChargeIdentification (by simp) (by rfl))
                (atomOfPremise context premises .centralChargeOrder
                  .strictCentralChargeOrder (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    intro routeId routeMem
    change routeId ∈
      [.integratedFlow, .endpointIdentification, .differentialDecrease]
        at routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact integratedCertificate
    · exact endpointCertificate
    · exact differentialCertificate
  exact
    certifyRoute context .completeCTheorem completeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (setup : context.framework.SelectedFlowSetup)
    (cFunction : context.framework.CorrelatorCFunctionConstruction)
    (runningTracksC :
      context.framework.RunningCTracksCorrelatorCFunction)
    (stressTensor :
      context.framework.StressTensorCorrelationCalculation)
    (positivity :
      context.framework.CouplingMetricPositivityCalculation)
    (cFunctionPositivity :
      context.framework.CFunctionPositivityCalculation)
    (integration : context.framework.RGIntegrationCalculation)
    (vanishingContractions :
      context.framework.VanishingBetaContractionCalculation)
    (fixedPointExpansion :
      context.framework.FixedPointPerturbativeExpansionCalculation)
    (fixedPointCoefficient :
      context.framework.FixedPointStressTensorCoefficientCalculation) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have differentialCertificate :=
    differential_decrease_route_is_semantically_realized
      context setup cFunction runningTracksC stressTensor positivity
        cFunctionPositivity
  have integratedCertificate :=
    integrated_flow_route_is_semantically_realized
      context differentialCertificate integration
  have endpointCertificate :=
    endpoint_identification_route_is_semantically_realized
      context differentialCertificate vanishingContractions
        fixedPointExpansion fixedPointCoefficient
  have completeCertificate :=
    complete_c_theorem_route_is_semantically_realized
      context differentialCertificate integratedCertificate endpointCertificate
  intro routeId
  cases routeId with
  | differentialDecrease => exact differentialCertificate
  | integratedFlow => exact integratedCertificate
  | endpointIdentification => exact endpointCertificate
  | completeCTheorem => exact completeCertificate

end SemanticContext

end PhysicsLogic.Papers.Zamolodchikov1986
