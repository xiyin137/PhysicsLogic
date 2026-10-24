import PhysicsLogic.Papers.Metropolis1953
import PhysicsLogic.Papers.Metropolis1953.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Metropolis et al. 1953

Every source-map atom receives proposition-valued paper-local semantics and
every declared route has a checked semantic realization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Metropolis1953

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : MetropolisTypes) where
  framework : ModifiedMonteCarloFramework T

namespace SemanticContext

variable {T : MetropolisTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .finitePeriodicSetup => context.framework.FinitePeriodicSetup
  | .finitePeriodicCalculation =>
      context.framework.FinitePeriodicModelCalculation
  | .finitePeriodicResult => context.framework.FinitePeriodicModelResult
  | .canonicalTargetSetup => context.framework.CanonicalTargetSetup
  | .canonicalReductionCalculation =>
      context.framework.CanonicalReductionCalculation
  | .canonicalTargetResult => context.framework.CanonicalTargetResult
  | .naiveSamplingSetup => context.framework.NaiveSamplingSetup
  | .naiveSamplingCalculation =>
      context.framework.NaiveSamplingCalculation
  | .naiveSamplingAssessment => context.framework.NaiveSamplingAssessment
  | .updateSetup => context.framework.MetropolisUpdateSetup
  | .acceptanceCalculation => context.framework.AcceptanceRuleCalculation
  | .updateResult => context.framework.MetropolisUpdateResult
  | .balanceCalculation => context.framework.PairwiseBalanceCalculation
  | .accessibilityCalculation =>
      context.framework.AccessibilityCalculation
  | .balanceResult => context.framework.PairwiseBalanceResult
  | .equilibrationCalculation =>
      context.framework.CanonicalEquilibrationCalculation
  | .ensembleInterpretation =>
      context.framework.CanonicalEnsembleInterpretation
  | .canonicalSamplingResult => context.framework.CanonicalSamplingResult
  | .rigidSphereSetup => context.framework.RigidSphereSetup
  | .rigidSphereCalculation =>
      context.framework.RigidSphereSpecializationCalculation
  | .rigidSphereResult => context.framework.RigidSphereUpdateResult
  | .virialSetup => context.framework.VirialPressureSetup
  | .virialCalculation => context.framework.VirialPressureCalculation
  | .virialSourceFormula => context.framework.RigidSphereVirialSourceFormulaAt
  | .virialResult => context.framework.VirialPressureResult
  | .numericalSetup => context.framework.NumericalRunSetup
  | .numericalCalculation => context.framework.NumericalRunCalculation
  | .finiteEquationOfStateEvidence =>
      context.framework.FiniteEquationOfStateEvidence
  | .scopeAssessment => context.framework.ScopeAssessment
  | .qualifiedConclusion => context.framework.QualifiedConclusion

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

theorem finite_periodic_model_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.FinitePeriodicSetup)
    (calculation : context.framework.FinitePeriodicModelCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finitePeriodicModel := by
  have setupClaim :=
    atomClaim context .finiteSetup .finitePeriodicSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .finiteCalculation .finitePeriodicCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom finiteRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFiniteSetup, .supplyFiniteCalculation,
        .deriveFiniteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateFiniteSetup
        .finiteSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyFiniteCalculation
        .finiteCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveFiniteResult
        [.finiteSetup, .finiteCalculation]
          .finiteResult .finitePeriodicResult (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .finiteSetup .finitePeriodicSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .finiteCalculation .finitePeriodicCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.finite_periodic_cell_represents_the_selected_one_phase_system
          selectedSetup selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds finiteRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .finitePeriodicModel finiteRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem canonical_configuration_target_route_is_semantically_realized
    (context : SemanticContext T)
    (finiteCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .finitePeriodicModel)
    (setup : context.framework.CanonicalTargetSetup)
    (calculation : context.framework.CanonicalReductionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .canonicalConfigurationTarget := by
  have setupClaim :=
    atomClaim context .targetSetup .canonicalTargetSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .targetCalculation .canonicalReductionCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom targetRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateTargetSetup, .supplyTargetCalculation,
        .deriveTargetResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateTargetSetup
        .targetSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyTargetCalculation
        .targetCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveTargetResult
        [.finiteResult, .targetSetup, .targetCalculation]
          .targetResult .canonicalTargetResult (by decide) (by rfl)
      intro premises
      have selectedFinite := atomOfPremiseIn context premises
        .finiteResult .finitePeriodicResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .targetSetup .canonicalTargetSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .targetCalculation .canonicalReductionCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.velocity_independence_reduces_the_canonical_average_to_configuration_space
          selectedFinite selectedSetup selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds targetRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.finitePeriodicModel]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact finiteCertificate
  exact
    certifyRoute context .canonicalConfigurationTarget targetRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem modified_importance_update_route_is_semantically_realized
    (context : SemanticContext T)
    (finiteCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .finitePeriodicModel)
    (targetCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .canonicalConfigurationTarget)
    (naiveSetup : context.framework.NaiveSamplingSetup)
    (naiveCalculation : context.framework.NaiveSamplingCalculation)
    (updateSetup : context.framework.MetropolisUpdateSetup)
    (acceptanceCalculation :
      context.framework.AcceptanceRuleCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .modifiedImportanceUpdate := by
  have naiveSetupClaim :=
    atomClaim context .naiveSetup .naiveSamplingSetup
      (by rfl) naiveSetup
  have naiveCalculationClaim :=
    atomClaim context .naiveCalculation .naiveSamplingCalculation
      (by rfl) naiveCalculation
  have updateSetupClaim :=
    atomClaim context .updateSetup .updateSetup
      (by rfl) updateSetup
  have acceptanceClaim :=
    atomClaim context .acceptanceCalculation .acceptanceCalculation
      (by rfl) acceptanceCalculation
  have stepsSound :
      argument.StepsSound context.interpretAtom updateRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateNaiveSetup, .supplyNaiveCalculation, .assessNaiveMethod,
        .stateUpdateSetup, .supplyAcceptanceCalculation,
        .deriveUpdateResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateNaiveSetup
        .naiveSetup (by decide) naiveSetupClaim
    · exact certifyPremiseFreeStep context .supplyNaiveCalculation
        .naiveCalculation (by decide) naiveCalculationClaim
    · apply certifyPremiseAwareAtomStep context .assessNaiveMethod
        [.targetResult, .naiveSetup, .naiveCalculation]
          .naiveAssessment .naiveSamplingAssessment (by decide) (by rfl)
      intro premises
      have selectedTarget := atomOfPremiseIn context premises
        .targetResult .canonicalTargetResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .naiveSetup .naiveSamplingSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .naiveCalculation .naiveSamplingCalculation (by simp) (by rfl)
      exact context.framework
        |>.dense_configuration_weight_concentration_rejects_naive_sampling
          selectedTarget selectedSetup selectedCalculation
    · exact certifyPremiseFreeStep context .stateUpdateSetup
        .updateSetup (by decide) updateSetupClaim
    · exact certifyPremiseFreeStep context .supplyAcceptanceCalculation
        .acceptanceCalculation (by decide) acceptanceClaim
    · apply certifyPremiseAwareAtomStep context .deriveUpdateResult
        [.targetResult, .updateSetup, .acceptanceCalculation]
          .updateResult .updateResult (by decide) (by rfl)
      intro premises
      have selectedTarget := atomOfPremiseIn context premises
        .targetResult .canonicalTargetResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .updateSetup .updateSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .acceptanceCalculation .acceptanceCalculation (by simp) (by rfl)
      exact context.framework
        |>.symmetric_proposal_and_acceptance_rule_define_the_modified_update
          selectedTarget selectedSetup selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds updateRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.canonicalConfigurationTarget, .finitePeriodicModel]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact targetCertificate
    · exact finiteCertificate
  exact
    certifyRoute context .modifiedImportanceUpdate updateRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem canonical_equilibration_route_is_semantically_realized
    (context : SemanticContext T)
    (finiteCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .finitePeriodicModel)
    (targetCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .canonicalConfigurationTarget)
    (updateCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .modifiedImportanceUpdate)
    (balanceCalculation : context.framework.PairwiseBalanceCalculation)
    (accessibilityCalculation :
      context.framework.AccessibilityCalculation)
    (equilibrationCalculation :
      context.framework.CanonicalEquilibrationCalculation)
    (interpretation :
      context.framework.CanonicalEnsembleInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .canonicalEquilibration := by
  have balanceCalculationClaim :=
    atomClaim context .balanceCalculation .balanceCalculation
      (by rfl) balanceCalculation
  have accessibilityClaim :=
    atomClaim context .accessibilityCalculation
      .accessibilityCalculation (by rfl) accessibilityCalculation
  have equilibrationClaim :=
    atomClaim context .equilibrationCalculation
      .equilibrationCalculation (by rfl) equilibrationCalculation
  have interpretationClaim :=
    atomClaim context .ensembleInterpretation
      .ensembleInterpretation (by rfl) interpretation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        equilibriumRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyBalanceCalculation, .supplyAccessibilityCalculation,
        .deriveBalanceResult, .supplyEquilibrationCalculation,
        .supplyEnsembleInterpretation, .deriveSamplingResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyBalanceCalculation
        .balanceCalculation (by decide) balanceCalculationClaim
    · exact certifyPremiseFreeStep context .supplyAccessibilityCalculation
        .accessibilityCalculation (by decide) accessibilityClaim
    · apply certifyPremiseAwareAtomStep context .deriveBalanceResult
        [.finiteResult, .updateResult, .balanceCalculation,
          .accessibilityCalculation]
          .balanceResult .balanceResult (by decide) (by rfl)
      intro premises
      have selectedFinite := atomOfPremiseIn context premises
        .finiteResult .finitePeriodicResult (by simp) (by rfl)
      have selectedUpdate := atomOfPremiseIn context premises
        .updateResult .updateResult (by simp) (by rfl)
      have selectedBalance := atomOfPremiseIn context premises
        .balanceCalculation .balanceCalculation (by simp) (by rfl)
      have selectedAccessibility := atomOfPremiseIn context premises
        .accessibilityCalculation .accessibilityCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.acceptance_ratio_and_reachability_supply_balance_and_accessibility
          selectedFinite selectedUpdate selectedBalance selectedAccessibility
    · exact certifyPremiseFreeStep context .supplyEquilibrationCalculation
        .equilibrationCalculation (by decide) equilibrationClaim
    · exact certifyPremiseFreeStep context .supplyEnsembleInterpretation
        .ensembleInterpretation (by decide) interpretationClaim
    · apply certifyPremiseAwareAtomStep context .deriveSamplingResult
        [.targetResult, .balanceResult, .equilibrationCalculation,
          .ensembleInterpretation]
          .samplingResult .canonicalSamplingResult (by decide) (by rfl)
      intro premises
      have selectedTarget := atomOfPremiseIn context premises
        .targetResult .canonicalTargetResult (by simp) (by rfl)
      have selectedBalance := atomOfPremiseIn context premises
        .balanceResult .balanceResult (by simp) (by rfl)
      have selectedEquilibration := atomOfPremiseIn context premises
        .equilibrationCalculation .equilibrationCalculation
          (by simp) (by rfl)
      have selectedInterpretation := atomOfPremiseIn context premises
        .ensembleInterpretation .ensembleInterpretation
          (by simp) (by rfl)
      exact context.framework
        |>.balance_accessibility_and_iteration_yield_canonical_sampling
          selectedTarget selectedBalance selectedEquilibration
            selectedInterpretation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds equilibriumRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.modifiedImportanceUpdate, .canonicalConfigurationTarget,
          .finitePeriodicModel]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact updateCertificate
    · exact targetCertificate
    · exact finiteCertificate
  exact
    certifyRoute context .canonicalEquilibration equilibriumRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem rigid_sphere_specialization_route_is_semantically_realized
    (context : SemanticContext T)
    (finiteCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .finitePeriodicModel)
    (targetCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .canonicalConfigurationTarget)
    (updateCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .modifiedImportanceUpdate)
    (setup : context.framework.RigidSphereSetup)
    (calculation :
      context.framework.RigidSphereSpecializationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .rigidSphereSpecialization := by
  have setupClaim :=
    atomClaim context .rigidSetup .rigidSphereSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .rigidCalculation .rigidSphereCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom rigidRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateRigidSetup, .supplyRigidCalculation, .deriveRigidResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateRigidSetup
        .rigidSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyRigidCalculation
        .rigidCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveRigidResult
        [.updateResult, .rigidSetup, .rigidCalculation]
          .rigidResult .rigidSphereResult (by decide) (by rfl)
      intro premises
      have selectedUpdate := atomOfPremiseIn context premises
        .updateResult .updateResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .rigidSetup .rigidSphereSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .rigidCalculation .rigidSphereCalculation (by simp) (by rfl)
      exact context.framework
        |>.hard_core_energy_specializes_the_update_to_overlap_rejection
          selectedUpdate selectedSetup selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds rigidRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.modifiedImportanceUpdate, .canonicalConfigurationTarget,
          .finitePeriodicModel]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact updateCertificate
    · exact targetCertificate
    · exact finiteCertificate
  exact
    certifyRoute context .rigidSphereSpecialization rigidRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem virial_pressure_route_is_semantically_realized
    (context : SemanticContext T)
    (finiteCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .finitePeriodicModel)
    (targetCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .canonicalConfigurationTarget)
    (updateCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .modifiedImportanceUpdate)
    (rigidCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .rigidSphereSpecialization)
    (setup : context.framework.VirialPressureSetup)
    (calculation : context.framework.VirialPressureCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .virialPressure := by
  have setupClaim :=
    atomClaim context .virialSetup .virialSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .virialCalculation .virialCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom virialRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateVirialSetup, .supplyVirialCalculation,
        .retainVirialSourceFormula, .deriveVirialResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateVirialSetup
        .virialSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyVirialCalculation
        .virialCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .retainVirialSourceFormula
        [.rigidResult, .virialSetup, .virialCalculation]
          .virialFormula .virialSourceFormula (by decide) (by rfl)
      intro premises
      have selectedRigid := atomOfPremiseIn context premises
        .rigidResult .rigidSphereResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .virialSetup .virialSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .virialCalculation .virialCalculation (by simp) (by rfl)
      exact context.framework
        |>.virial_pressure_calculation_retains_source_formula
          selectedRigid selectedSetup selectedCalculation
    · apply certifyPremiseAwareAtomStep context .deriveVirialResult
        [.rigidResult, .virialSetup, .virialCalculation]
          .virialResult .virialResult (by decide) (by rfl)
      intro premises
      have selectedRigid := atomOfPremiseIn context premises
        .rigidResult .rigidSphereResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .virialSetup .virialSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .virialCalculation .virialCalculation (by simp) (by rfl)
      exact context.framework
        |>.contact_density_and_virial_bridge_determine_the_pressure_curve
          selectedRigid selectedSetup selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds virialRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.rigidSphereSpecialization, .modifiedImportanceUpdate,
          .canonicalConfigurationTarget, .finitePeriodicModel]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact rigidCertificate
    · exact updateCertificate
    · exact targetCertificate
    · exact finiteCertificate
  exact
    certifyRoute context .virialPressure virialRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem virial_pressure_route_recovers_source_formula
    (context : SemanticContext T)
    (rigid : context.framework.RigidSphereUpdateResult)
    (setup : context.framework.VirialPressureSetup)
    (calculation : context.framework.VirialPressureCalculation) :
    context.interpretAtom .virialSourceFormula := by
  exact context.framework
    |>.virial_pressure_calculation_retains_source_formula
      rigid setup calculation

theorem numerical_equation_of_state_route_is_semantically_realized
    (context : SemanticContext T)
    (finiteCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .finitePeriodicModel)
    (targetCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .canonicalConfigurationTarget)
    (updateCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .modifiedImportanceUpdate)
    (equilibriumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .canonicalEquilibration)
    (rigidCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .rigidSphereSpecialization)
    (virialCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .virialPressure)
    (setup : context.framework.NumericalRunSetup)
    (calculation : context.framework.NumericalRunCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .numericalEquationOfState := by
  have setupClaim :=
    atomClaim context .numericalSetup .numericalSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .numericalCalculation .numericalCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        numericalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateNumericalSetup, .supplyNumericalCalculation,
        .deriveNumericalEvidence]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateNumericalSetup
        .numericalSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyNumericalCalculation
        .numericalCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context
        .deriveNumericalEvidence
        [.samplingResult, .virialResult, .numericalSetup,
          .numericalCalculation]
          .numericalEvidence .finiteEquationOfStateEvidence
          (by decide) (by rfl)
      intro premises
      have selectedSampling := atomOfPremiseIn context premises
        .samplingResult .canonicalSamplingResult (by simp) (by rfl)
      have selectedVirial := atomOfPremiseIn context premises
        .virialResult .virialResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .numericalSetup .numericalSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .numericalCalculation .numericalCalculation (by simp) (by rfl)
      exact context.framework
        |>.finite_cycles_supply_qualified_equation_of_state_evidence
          selectedSampling selectedVirial selectedSetup selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds numericalRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.canonicalEquilibration, .virialPressure,
          .modifiedImportanceUpdate, .rigidSphereSpecialization,
          .canonicalConfigurationTarget, .finitePeriodicModel]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact equilibriumCertificate
    · exact virialCertificate
    · exact updateCertificate
    · exact rigidCertificate
    · exact targetCertificate
    · exact finiteCertificate
  exact
    certifyRoute context .numericalEquationOfState numericalRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem scope_route_is_semantically_realized
    (context : SemanticContext T)
    (finiteCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .finitePeriodicModel)
    (targetCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .canonicalConfigurationTarget)
    (updateCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .modifiedImportanceUpdate)
    (equilibriumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .canonicalEquilibration)
    (rigidCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .rigidSphereSpecialization)
    (virialCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .virialPressure)
    (numericalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .numericalEquationOfState)
    (scope : context.framework.ScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scope := by
  have scopeClaim :=
    atomClaim context .scopeAssessment .scopeAssessment
      (by rfl) scope
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateScopeAssessment, .retainQualifiedConclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .stateScopeAssessment
        .scopeAssessment (by decide) scopeClaim
    · apply certifyPremiseAwareAtomStep context
        .retainQualifiedConclusion
        [.samplingResult, .numericalEvidence, .scopeAssessment]
          .qualifiedConclusion .qualifiedConclusion (by decide) (by rfl)
      intro premises
      have selectedSampling := atomOfPremiseIn context premises
        .samplingResult .canonicalSamplingResult (by simp) (by rfl)
      have selectedEvidence := atomOfPremiseIn context premises
        .numericalEvidence .finiteEquationOfStateEvidence
          (by simp) (by rfl)
      have selectedScope := atomOfPremiseIn context premises
        .scopeAssessment .scopeAssessment (by simp) (by rfl)
      exact context.framework
        |>.algorithmic_and_numerical_conclusions_retain_paper_scope
          selectedSampling selectedEvidence selectedScope
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.numericalEquationOfState, .canonicalEquilibration,
          .virialPressure, .modifiedImportanceUpdate,
          .rigidSphereSpecialization, .canonicalConfigurationTarget,
          .finitePeriodicModel]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact numericalCertificate
    · exact equilibriumCertificate
    · exact virialCertificate
    · exact updateCertificate
    · exact rigidCertificate
    · exact targetCertificate
    · exact finiteCertificate
  exact
    certifyRoute context .scope scopeRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

/-- Raw paper-local inputs construct every Metropolis route in source order. -/
theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (finiteSetup : context.framework.FinitePeriodicSetup)
    (finiteCalculation :
      context.framework.FinitePeriodicModelCalculation)
    (targetSetup : context.framework.CanonicalTargetSetup)
    (targetCalculation :
      context.framework.CanonicalReductionCalculation)
    (naiveSetup : context.framework.NaiveSamplingSetup)
    (naiveCalculation : context.framework.NaiveSamplingCalculation)
    (updateSetup : context.framework.MetropolisUpdateSetup)
    (acceptanceCalculation :
      context.framework.AcceptanceRuleCalculation)
    (balanceCalculation : context.framework.PairwiseBalanceCalculation)
    (accessibilityCalculation :
      context.framework.AccessibilityCalculation)
    (equilibrationCalculation :
      context.framework.CanonicalEquilibrationCalculation)
    (interpretation :
      context.framework.CanonicalEnsembleInterpretation)
    (rigidSetup : context.framework.RigidSphereSetup)
    (rigidCalculation :
      context.framework.RigidSphereSpecializationCalculation)
    (virialSetup : context.framework.VirialPressureSetup)
    (virialCalculation : context.framework.VirialPressureCalculation)
    (numericalSetup : context.framework.NumericalRunSetup)
    (numericalCalculation : context.framework.NumericalRunCalculation)
    (scopeAssessment : context.framework.ScopeAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have finite :=
    finite_periodic_model_route_is_semantically_realized
      context finiteSetup finiteCalculation
  have target :=
    canonical_configuration_target_route_is_semantically_realized
      context finite targetSetup targetCalculation
  have update :=
    modified_importance_update_route_is_semantically_realized
      context finite target naiveSetup naiveCalculation updateSetup
        acceptanceCalculation
  have equilibrium :=
    canonical_equilibration_route_is_semantically_realized
      context finite target update balanceCalculation accessibilityCalculation
        equilibrationCalculation interpretation
  have rigid :=
    rigid_sphere_specialization_route_is_semantically_realized
      context finite target update rigidSetup rigidCalculation
  have virial :=
    virial_pressure_route_is_semantically_realized
      context finite target update rigid virialSetup virialCalculation
  have numerical :=
    numerical_equation_of_state_route_is_semantically_realized
      context finite target update equilibrium rigid virial numericalSetup
        numericalCalculation
  have scopeCertificate :=
    scope_route_is_semantically_realized
      context finite target update equilibrium rigid virial numerical
        scopeAssessment
  intro routeId routeMem
  simp [RoutedArgument.routeIds, routedArgument, routes] at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact finite
  · exact target
  · exact update
  · exact equilibrium
  · exact rigid
  · exact virial
  · exact numerical
  · exact scopeCertificate

/-- No completed route certificate is needed to cover a route identifier. -/
theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (finiteSetup : context.framework.FinitePeriodicSetup)
    (finiteCalculation :
      context.framework.FinitePeriodicModelCalculation)
    (targetSetup : context.framework.CanonicalTargetSetup)
    (targetCalculation :
      context.framework.CanonicalReductionCalculation)
    (naiveSetup : context.framework.NaiveSamplingSetup)
    (naiveCalculation : context.framework.NaiveSamplingCalculation)
    (updateSetup : context.framework.MetropolisUpdateSetup)
    (acceptanceCalculation :
      context.framework.AcceptanceRuleCalculation)
    (balanceCalculation : context.framework.PairwiseBalanceCalculation)
    (accessibilityCalculation :
      context.framework.AccessibilityCalculation)
    (equilibrationCalculation :
      context.framework.CanonicalEquilibrationCalculation)
    (interpretation :
      context.framework.CanonicalEnsembleInterpretation)
    (rigidSetup : context.framework.RigidSphereSetup)
    (rigidCalculation :
      context.framework.RigidSphereSpecializationCalculation)
    (virialSetup : context.framework.VirialPressureSetup)
    (virialCalculation : context.framework.VirialPressureCalculation)
    (numericalSetup : context.framework.NumericalRunSetup)
    (numericalCalculation : context.framework.NumericalRunCalculation)
    (scopeAssessment : context.framework.ScopeAssessment) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have routesCertified :=
    all_routes_are_semantically_realizable context finiteSetup
      finiteCalculation targetSetup targetCalculation naiveSetup
        naiveCalculation updateSetup acceptanceCalculation balanceCalculation
          accessibilityCalculation equilibrationCalculation interpretation
            rigidSetup rigidCalculation virialSetup virialCalculation
              numericalSetup numericalCalculation scopeAssessment
  intro routeId
  cases routeId with
  | finitePeriodicModel =>
      exact routesCertified .finitePeriodicModel (by native_decide)
  | canonicalConfigurationTarget =>
      exact routesCertified .canonicalConfigurationTarget (by native_decide)
  | modifiedImportanceUpdate =>
      exact routesCertified .modifiedImportanceUpdate (by native_decide)
  | canonicalEquilibration =>
      exact routesCertified .canonicalEquilibration (by native_decide)
  | rigidSphereSpecialization =>
      exact routesCertified .rigidSphereSpecialization (by native_decide)
  | virialPressure =>
      exact routesCertified .virialPressure (by native_decide)
  | numericalEquationOfState =>
      exact routesCertified .numericalEquationOfState (by native_decide)
  | scope =>
      exact routesCertified .scope (by native_decide)

end SemanticContext

end PhysicsLogic.Papers.Metropolis1953
