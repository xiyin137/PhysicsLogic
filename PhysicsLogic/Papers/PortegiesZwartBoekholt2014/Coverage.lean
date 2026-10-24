import PhysicsLogic.Papers.PortegiesZwartBoekholt2014
import PhysicsLogic.Papers.PortegiesZwartBoekholt2014.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Portegies Zwart and Boekholt 2014

Every source-map atom is interpreted through the paper's convergence,
individual-trajectory, ensemble-distribution, and scope semantics. Every
named route has a checked semantic realization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.PortegiesZwartBoekholt2014

open PhysicsLogic.Logic

structure SemanticContext (T : PZBTypes) where
  framework : PZBFramework T

namespace SemanticContext

variable {T : PZBTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .convergenceCriterionSetup =>
      context.framework.ConvergenceCriterionSetup
  | .arbitraryPrecisionValidationCalculation =>
      context.framework.ArbitraryPrecisionValidationCalculation
  | .convergedReferenceMethod =>
      context.framework.EstablishedConvergedReferenceMethod
  | .individualComparisonConditions =>
      context.framework.IndividualComparisonConditions
  | .individualComparisonSetup =>
      context.framework.IndividualComparisonSetup
  | .trajectoryDeterminismRealization =>
      context.framework.ThreeBodyDynamicsDeterminismRealization
  | .individualDivergenceCalculation =>
      context.framework.IndividualDivergenceCalculation
  | .individualTrajectoryDisagreement =>
      context.framework.EstablishedIndividualTrajectoryDisagreement
  | .pointPredictionReliabilityBridge =>
      context.framework.PointPredictionReliabilityBridge
  | .individualPointPredictionUnreliable =>
      context.framework.IndividualPointPredictionUnreliable
  | .sharedFinitePrecisionPredictabilityLimit =>
      context.framework.toSharedTrajectoryContext
        |>.EstablishedFinitePrecisionPredictabilityLimitAt
          context.framework.selectedFinitePrecisionTrajectoryModel
  | .ensembleComparisonConditions =>
      context.framework.EnsembleComparisonConditions
  | .ensembleComparisonSetup =>
      context.framework.EnsembleComparisonSetup
  | .ensembleDistributionCalculation =>
      context.framework.EnsembleDistributionCalculation
  | .statisticalIndistinguishability =>
      context.framework.distributionsStatisticallyIndistinguishableAt
        context.framework.convergedDistribution
          context.framework.approximateDistribution
            context.framework.resonantThreeBodyRegime
  | .ensembleReliabilityBridge =>
      context.framework.EnsembleReliabilityInterpretationBridge
  | .ensembleStatisticalRecovery =>
      context.framework.EstablishedEnsembleStatisticalRecovery
  | .extrapolationScopeQualification =>
      context.framework.ExtrapolationScopeQualification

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

/-- Existing ensemble atoms retain the original escape and four-class physics. -/
theorem ensemble_conditions_atom_retains_escape_and_four_class_protocol
    (context : SemanticContext T)
    (conditions : context.interpretAtom .ensembleComparisonConditions) :
    context.framework.SelectedDissolutionCriterionAt ∧
      context.framework.SelectedEnsembleProtocolAt := by
  exact
    context.framework
      |>.ensemble_conditions_retain_original_escape_and_four_class_protocol
        conditions

theorem ensemble_recovery_atom_retains_escape_and_four_class_protocol
    (context : SemanticContext T)
    (result : context.interpretAtom .ensembleStatisticalRecovery) :
    context.framework.SelectedDissolutionCriterionAt ∧
      context.framework.SelectedEnsembleProtocolAt := by
  exact
    context.framework
      |>.ensemble_recovery_retains_original_dissolution_and_protocol result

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
      argument.ClaimsHold context.interpretAtom premiseIds →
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
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom id := by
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

private theorem certifyDependentRoute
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

theorem arbitrary_precision_convergence_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.ConvergenceCriterionSetup)
    (calculation :
      context.framework.ArbitraryPrecisionValidationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .arbitraryPrecisionConvergence := by
  apply certifyIndependentRoute context .arbitraryPrecisionConvergence
    convergenceRoute (by rfl) (by rfl)
  · intro stepId stepMem
    simp [convergenceRoute] at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateConvergenceSetup
        .convergenceSetup .convergenceCriterionSetup
        (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .supplyValidationCalculation .validationCalculation
        .arbitraryPrecisionValidationCalculation (by decide) (by rfl)
          calculation
    · apply certifyPremiseAwareStep context .deriveConvergedReference
        [.convergenceSetup, .validationCalculation]
        .convergedReference .convergedReferenceMethod
          (by decide) (by rfl)
      intro premises
      have selectedSetup :=
        atomOfPremise context premises .convergenceSetup
          .convergenceCriterionSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context premises .validationCalculation
          .arbitraryPrecisionValidationCalculation (by simp) (by rfl)
      exact
        context.framework
          |>.arbitrary_precision_checks_establish_converged_reference
            selectedSetup selectedCalculation
  · rfl
  · rfl
  · rfl

theorem individual_trajectory_comparison_route_is_semantically_realized
    (context : SemanticContext T)
    (convergenceCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .arbitraryPrecisionConvergence)
    (conditions : context.framework.IndividualComparisonConditions)
    (determinism :
      context.framework.ThreeBodyDynamicsDeterminismRealization)
    (calculation : context.framework.IndividualDivergenceCalculation)
    (bridge : context.framework.PointPredictionReliabilityBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .individualTrajectoryComparison := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds individualRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom [.arbitraryPrecisionConvergence]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact convergenceCertificate
  apply certifyDependentRoute context .individualTrajectoryComparison
    individualRoute (by rfl) dependencies
  · intro stepId stepMem
    simp [individualRoute] at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .stateIndividualConditions .individualConditions
        .individualComparisonConditions (by decide) (by rfl) conditions
    · apply certifyPremiseAwareStep context .deriveIndividualSetup
        [.convergedReference, .individualConditions]
        .individualSetup .individualComparisonSetup (by decide) (by rfl)
      intro premises
      have selectedReference :=
        atomOfPremise context premises .convergedReference
          .convergedReferenceMethod (by simp) (by rfl)
      have selectedConditions :=
        atomOfPremise context premises .individualConditions
          .individualComparisonConditions (by simp) (by rfl)
      exact
        context.framework
          |>.converged_reference_and_conditions_establish_individual_comparison_setup
            selectedReference selectedConditions
    · exact certifyPremiseFreeAtomStep context
        .supplyTrajectoryDeterminism .trajectoryDeterminism
        .trajectoryDeterminismRealization (by decide) (by rfl)
          determinism
    · exact certifyPremiseFreeAtomStep context
        .supplyDivergenceCalculation .divergenceCalculation
        .individualDivergenceCalculation (by decide) (by rfl)
          calculation
    · apply certifyPremiseAwareStep context
        .deriveIndividualDisagreement
        [.individualSetup, .divergenceCalculation]
        .individualDisagreement .individualTrajectoryDisagreement
          (by decide) (by rfl)
      intro premises
      have selectedSetup :=
        atomOfPremise context premises .individualSetup
          .individualComparisonSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context premises .divergenceCalculation
          .individualDivergenceCalculation (by simp) (by rfl)
      exact
        context.framework
          |>.comparison_with_converged_solution_establishes_individual_disagreement
            selectedSetup selectedCalculation
    · exact certifyPremiseFreeAtomStep context .supplyPredictionBridge
        .predictionBridge .pointPredictionReliabilityBridge
        (by decide) (by rfl) bridge
    · apply certifyPremiseAwareStep context
        .derivePointPredictionFailure
        [.individualDisagreement, .predictionBridge]
        .pointPredictionFailure .individualPointPredictionUnreliable
          (by decide) (by rfl)
      intro premises
      have selectedDisagreement :=
        atomOfPremise context premises .individualDisagreement
          .individualTrajectoryDisagreement (by simp) (by rfl)
      have selectedBridge :=
        atomOfPremise context premises .predictionBridge
          .pointPredictionReliabilityBridge (by simp) (by rfl)
      exact
        context.framework
          |>.individual_divergence_limits_point_prediction
            selectedDisagreement selectedBridge
    · apply certifyPremiseAwareStep context
        .realizeSharedPredictabilityLimit
        [.individualSetup, .trajectoryDeterminism,
          .divergenceCalculation, .predictionBridge]
        .sharedLimit .sharedFinitePrecisionPredictabilityLimit
          (by decide) (by rfl)
      intro premises
      have selectedSetup :=
        atomOfPremise context premises .individualSetup
          .individualComparisonSetup (by simp) (by rfl)
      have selectedDeterminism :=
        atomOfPremise context premises .trajectoryDeterminism
          .trajectoryDeterminismRealization (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context premises .divergenceCalculation
          .individualDivergenceCalculation (by simp) (by rfl)
      have selectedBridge :=
        atomOfPremise context premises .predictionBridge
          .pointPredictionReliabilityBridge (by simp) (by rfl)
      exact
        context.framework
          |>.individual_comparison_realizes_shared_predictability_limit
            selectedSetup selectedDeterminism selectedCalculation
              selectedBridge
  · rfl
  · rfl
  · rfl

theorem ensemble_statistical_recovery_route_is_semantically_realized
    (context : SemanticContext T)
    (convergenceCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .arbitraryPrecisionConvergence)
    (conditions : context.framework.EnsembleComparisonConditions)
    (calculation : context.framework.EnsembleDistributionCalculation)
    (bridge : context.framework.EnsembleReliabilityInterpretationBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .ensembleStatisticalRecovery := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds ensembleRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom [.arbitraryPrecisionConvergence]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact convergenceCertificate
  apply certifyDependentRoute context .ensembleStatisticalRecovery
    ensembleRoute (by rfl) dependencies
  · intro stepId stepMem
    simp [ensembleRoute] at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .stateEnsembleConditions .ensembleConditions
        .ensembleComparisonConditions (by decide) (by rfl) conditions
    · apply certifyPremiseAwareStep context .deriveEnsembleSetup
        [.convergedReference, .ensembleConditions]
        .ensembleSetup .ensembleComparisonSetup (by decide) (by rfl)
      intro premises
      have selectedReference :=
        atomOfPremise context premises .convergedReference
          .convergedReferenceMethod (by simp) (by rfl)
      have selectedConditions :=
        atomOfPremise context premises .ensembleConditions
          .ensembleComparisonConditions (by simp) (by rfl)
      exact
        context.framework
          |>.converged_reference_and_conditions_establish_ensemble_comparison_setup
            selectedReference selectedConditions
    · exact certifyPremiseFreeAtomStep context
        .supplyDistributionCalculation .distributionCalculation
        .ensembleDistributionCalculation (by decide) (by rfl) calculation
    · apply certifyPremiseAwareStep context
        .deriveStatisticalAgreement
        [.ensembleSetup, .distributionCalculation]
        .statisticalAgreement .statisticalIndistinguishability
          (by decide) (by rfl)
      intro premises
      have selectedSetup :=
        atomOfPremise context premises .ensembleSetup
          .ensembleComparisonSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context premises .distributionCalculation
          .ensembleDistributionCalculation (by simp) (by rfl)
      exact (selectedCalculation selectedSetup).2.2
    · exact certifyPremiseFreeAtomStep context .supplyEnsembleBridge
        .ensembleBridge .ensembleReliabilityBridge
        (by decide) (by rfl) bridge
    · apply certifyPremiseAwareStep context .deriveEnsembleRecovery
        [.ensembleSetup, .distributionCalculation, .statisticalAgreement,
          .ensembleBridge]
        .ensembleRecovery .ensembleStatisticalRecovery
          (by decide) (by rfl)
      intro premises
      have selectedSetup :=
        atomOfPremise context premises .ensembleSetup
          .ensembleComparisonSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context premises .distributionCalculation
          .ensembleDistributionCalculation (by simp) (by rfl)
      have selectedAgreement :=
        atomOfPremise context premises .statisticalAgreement
          .statisticalIndistinguishability (by simp) (by rfl)
      have selectedBridge :=
        atomOfPremise context premises .ensembleBridge
          .ensembleReliabilityBridge (by simp) (by rfl)
      exact
        context.framework
          |>.checked_distribution_outputs_and_bridge_establish_ensemble_recovery
            selectedSetup selectedCalculation selectedAgreement
              selectedBridge
  · rfl
  · rfl
  · rfl

theorem extrapolation_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (qualification : context.framework.ExtrapolationScopeQualification) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .extrapolationScope := by
  apply certifyIndependentRoute context .extrapolationScope
    scopeRoute (by rfl) (by rfl)
  · intro stepId stepMem
    simp [scopeRoute] at stepMem
    rcases stepMem with rfl
    exact certifyPremiseFreeAtomStep context .stateScopeQualification
      .scopeQualification .extrapolationScopeQualification
      (by decide) (by rfl) qualification
  · rfl
  · rfl
  · rfl

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (convergence :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .arbitraryPrecisionConvergence)
    (individual :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .individualTrajectoryComparison)
    (ensemble :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .ensembleStatisticalRecovery)
    (scope :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .extrapolationScope) :
    ∀ routeId ∈ routes.map (fun route => route.id),
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  intro routeId routeMem
  simp [routes, convergenceRoute, individualRoute,
    ensembleRoute, scopeRoute] at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl
  · exact convergence
  · exact individual
  · exact ensemble
  · exact scope

end SemanticContext

end PhysicsLogic.Papers.PortegiesZwartBoekholt2014
