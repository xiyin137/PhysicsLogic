import PhysicsLogic.Papers.JacobiPDEReduction1837
import PhysicsLogic.Papers.JacobiPDEReduction1837.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Jacobi 1837

Every source-map atom is interpreted by paper-local PDE and dynamics
semantics. Every route has a checked semantic certificate, and dependent
routes consume the certified outputs of their declared predecessors.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.JacobiPDEReduction1837

open PhysicsLogic.Logic

structure SemanticContext (T : JacobiTypes) where
  framework : JacobiFramework T

namespace SemanticContext

variable {T : JacobiTypes}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .principalSetup => context.framework.TimeDependentMechanicalSetup
  | .principalCalculation => context.framework.PrincipalVariationCalculation
  | .principalResult => context.framework.EstablishedPrincipalEquation
  | .completeIntegralLocalData =>
      context.framework.CompleteIntegralRecoveryLocalData
  | .completeIntegralSetup => context.framework.CompleteIntegralRecoverySetup
  | .completeIntegralCalculation =>
      context.framework.CompleteIntegralRecoveryCalculation
  | .completeIntegralResult =>
      context.framework.EstablishedCompleteIntegralRecovery
  | .extensionLocalData =>
      context.framework.ConstraintAndTimeDependenceLocalData
  | .extensionSetup => context.framework.ConstraintAndTimeDependenceSetup
  | .extensionCalculation =>
      context.framework.ConstraintAndTimeDependenceCalculation
  | .extensionResult =>
      context.framework.EstablishedConstraintAndTimeDependenceExtension
  | .autonomousSetup => context.framework.AutonomousReductionSetup
  | .autonomousCalculation => context.framework.AutonomousReductionCalculation
  | .autonomousResult => context.framework.EstablishedAutonomousReduction
  | .hamiltonScopeLocalData => context.framework.HamiltonScopeLocalData
  | .hamiltonScopeSetup => context.framework.HamiltonScopeSetup
  | .hamiltonScopeCalculation => context.framework.HamiltonScopeCalculation
  | .hamiltonScopeResult => context.framework.EstablishedHamiltonScopeAssessment
  | .homogeneousLocalData => context.framework.HomogeneousStabilityLocalData
  | .homogeneousSetup => context.framework.HomogeneousStabilitySetup
  | .homogeneousCalculation =>
      context.framework.HomogeneousStabilityCalculation
  | .homogeneousResult => context.framework.EstablishedHomogeneousStabilityResult
  | .keplerLocalData => context.framework.KeplerExampleLocalData
  | .keplerSetup => context.framework.KeplerExampleSetup
  | .keplerCalculation => context.framework.KeplerExampleCalculation
  | .keplerResult => context.framework.EstablishedKeplerExample
  | .generalPdeSetup => context.framework.GeneralCharacteristicSetup
  | .generalPdeCalculation => context.framework.GeneralCharacteristicCalculation
  | .generalPdeResult =>
      context.framework.EstablishedGeneralCharacteristicReduction
  | .converseLocalData => context.framework.CharacteristicConverseLocalData
  | .converseSetup => context.framework.CharacteristicConverseSetup
  | .converseCalculation => context.framework.CharacteristicConverseCalculation
  | .converseResult => context.framework.EstablishedCharacteristicConverse
  | .pfaffLocalData => context.framework.PfaffComparisonLocalData
  | .pfaffSetup => context.framework.PfaffComparisonSetup
  | .pfaffCalculation => context.framework.PfaffComparisonCalculation
  | .pfaffResult => context.framework.EstablishedPfaffComparison
  | .completePaperResult => context.framework.CompletePaperResult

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
    (stepId : StepId) (claimId : ClaimId) (atom : Atom)
    (stepLookup : argument.stepRule? stepId = some ([], claimId))
    (formulaLookup :
      argument.claimFormula? claimId = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.StepSound context.interpretAtom stepId :=
  certifyPremiseFreeStep context stepId claimId stepLookup
    (atomClaim context claimId atom formulaLookup holds)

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
    (stepId : StepId) (premiseIds : List ClaimId)
    (claimId : ClaimId) (atom : Atom)
    (stepLookup :
      argument.stepRule? stepId = some (premiseIds, claimId))
    (formulaLookup :
      argument.claimFormula? claimId = some (.atom atom))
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

theorem principal_equation_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.TimeDependentMechanicalSetup)
    (calculation : context.framework.PrincipalVariationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .principalEquation := by
  have stepsSound :
      argument.StepsSound context.interpretAtom principalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePrincipalSetup, .calculatePrincipalVariation,
        .derivePrincipalResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .statePrincipalSetup
        .principalSetup .principalSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .calculatePrincipalVariation
        .principalCalculation .principalCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .derivePrincipalResult
        [.principalSetup, .principalCalculation]
          .principalResult .principalResult
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.endpoint_variation_establishes_time_dependent_principal_equation
                  (atomOfPremise context premises .principalSetup
                    .principalSetup (by simp) (by rfl))
                  (atomOfPremise context premises .principalCalculation
                    .principalCalculation (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds principalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .principalEquation principalRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem principal_result_retains_printed_hamilton_jacobi_formula_package
    (context : SemanticContext T)
    (principal : context.framework.EstablishedPrincipalEquation) :
    context.framework.SelectedPrincipalEquationFormulaPackageAt :=
  principal.2.2.2

theorem complete_integral_recovery_route_is_semantically_realized
    (context : SemanticContext T)
    (principalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .principalEquation)
    (localData : context.framework.CompleteIntegralRecoveryLocalData)
    (calculation : context.framework.CompleteIntegralRecoveryCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeIntegralRecovery := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeIntegralRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCompleteIntegralLocalData, .deriveCompleteIntegralSetup,
        .calculateCompleteIntegralRecovery,
        .deriveCompleteIntegralResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .stateCompleteIntegralLocalData .completeIntegralLocalData
          .completeIntegralLocalData (by decide) (by rfl) localData
    · exact certifyPremiseAwareStep context .deriveCompleteIntegralSetup
        [.principalResult, .completeIntegralLocalData]
          .completeIntegralSetup .completeIntegralSetup
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.principal_equation_and_complete_integral_data_yield_recovery_setup
                  (atomOfPremise context premises .principalResult
                    .principalResult (by simp) (by rfl))
                  (atomOfPremise context premises .completeIntegralLocalData
                    .completeIntegralLocalData (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context
        .calculateCompleteIntegralRecovery .completeIntegralCalculation
          .completeIntegralCalculation (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveCompleteIntegralResult
        [.completeIntegralSetup, .completeIntegralCalculation]
          .completeIntegralResult .completeIntegralResult
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.any_complete_integral_recovers_momenta_and_complete_motion_integrals
                  (atomOfPremise context premises .completeIntegralSetup
                    .completeIntegralSetup (by simp) (by rfl))
                  (atomOfPremise context premises .completeIntegralCalculation
                    .completeIntegralCalculation (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeIntegralRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.principalEquation]
    intro routeId routeMem
    simp at routeMem
    exact routeMem ▸ principalCertificate
  exact certifyRoute context .completeIntegralRecovery completeIntegralRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem complete_integral_result_retains_printed_derivative_formula_package
    (context : SemanticContext T)
    (recovery : context.framework.EstablishedCompleteIntegralRecovery) :
    context.framework.SelectedCompleteIntegralRecoveryFormulaPackageAt :=
  recovery.2.2.2.2.2

theorem constraint_and_time_extension_route_is_semantically_realized
    (context : SemanticContext T)
    (principalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .principalEquation)
    (completeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .completeIntegralRecovery)
    (localData : context.framework.ConstraintAndTimeDependenceLocalData)
    (calculation : context.framework.ConstraintAndTimeDependenceCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .constraintAndTimeExtension := by
  have stepsSound :
      argument.StepsSound context.interpretAtom extensionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateExtensionLocalData, .deriveExtensionSetup,
        .calculateExtension, .deriveExtensionResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateExtensionLocalData
        .extensionLocalData .extensionLocalData
          (by decide) (by rfl) localData
    · exact certifyPremiseAwareStep context .deriveExtensionSetup
        [.completeIntegralResult, .extensionLocalData]
          .extensionSetup .extensionSetup
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.complete_recovery_and_extension_data_yield_extension_setup
                  (atomOfPremise context premises .completeIntegralResult
                    .completeIntegralResult (by simp) (by rfl))
                  (atomOfPremise context premises .extensionLocalData
                    .extensionLocalData (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .calculateExtension
        .extensionCalculation .extensionCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveExtensionResult
        [.extensionSetup, .extensionCalculation]
          .extensionResult .extensionResult
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.principal_reconstruction_extends_beyond_autonomous_free_systems
                  (atomOfPremise context premises .extensionSetup
                    .extensionSetup (by simp) (by rfl))
                  (atomOfPremise context premises .extensionCalculation
                    .extensionCalculation (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds extensionRoute) := by
    rw [show routedArgument.routeDependencyIds extensionRoute =
      [.completeIntegralRecovery, .principalEquation] by native_decide]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact completeCertificate
    · exact principalCertificate
  exact certifyRoute context .constraintAndTimeExtension extensionRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem autonomous_reduction_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.AutonomousReductionSetup)
    (calculation : context.framework.AutonomousReductionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .autonomousReduction := by
  have stepsSound :
      argument.StepsSound context.interpretAtom autonomousRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateAutonomousSetup, .calculateAutonomousReduction,
        .deriveAutonomousResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateAutonomousSetup
        .autonomousSetup .autonomousSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .calculateAutonomousReduction
        .autonomousCalculation .autonomousCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveAutonomousResult
        [.autonomousSetup, .autonomousCalculation]
          .autonomousResult .autonomousResult
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.conserved_energy_reduces_the_principal_equation_and_recovers_time
                  (atomOfPremise context premises .autonomousSetup
                    .autonomousSetup (by simp) (by rfl))
                  (atomOfPremise context premises .autonomousCalculation
                    .autonomousCalculation (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds autonomousRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .autonomousReduction autonomousRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem hamilton_scope_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (autonomousCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .autonomousReduction)
    (localData : context.framework.HamiltonScopeLocalData)
    (calculation : context.framework.HamiltonScopeCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .hamiltonScopeAssessment := by
  have stepsSound :
      argument.StepsSound context.interpretAtom hamiltonScopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateHamiltonScopeLocalData, .deriveHamiltonScopeSetup,
        .calculateHamiltonScope,
        .deriveHamiltonScopeResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .stateHamiltonScopeLocalData .hamiltonScopeLocalData
          .hamiltonScopeLocalData (by decide) (by rfl) localData
    · exact certifyPremiseAwareStep context .deriveHamiltonScopeSetup
        [.autonomousResult, .hamiltonScopeLocalData]
          .hamiltonScopeSetup .hamiltonScopeSetup
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.autonomous_reduction_and_hamilton_data_yield_scope_setup
                  (atomOfPremise context premises .autonomousResult
                    .autonomousResult (by simp) (by rfl))
                  (atomOfPremise context premises .hamiltonScopeLocalData
                    .hamiltonScopeLocalData (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .calculateHamiltonScope
        .hamiltonScopeCalculation .hamiltonScopeCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveHamiltonScopeResult
        [.hamiltonScopeSetup, .hamiltonScopeCalculation]
          .hamiltonScopeResult .hamiltonScopeResult
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.hamilton_endpoint_pair_is_sufficient_but_not_required_for_recovery
                  (atomOfPremise context premises .hamiltonScopeSetup
                    .hamiltonScopeSetup (by simp) (by rfl))
                  (atomOfPremise context premises .hamiltonScopeCalculation
                    .hamiltonScopeCalculation (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds hamiltonScopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.autonomousReduction]
    intro routeId routeMem
    simp at routeMem
    exact routeMem ▸ autonomousCertificate
  exact certifyRoute context .hamiltonScopeAssessment hamiltonScopeRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem homogeneous_stability_route_is_semantically_realized
    (context : SemanticContext T)
    (autonomousCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .autonomousReduction)
    (localData : context.framework.HomogeneousStabilityLocalData)
    (calculation : context.framework.HomogeneousStabilityCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .homogeneousStability := by
  have stepsSound :
      argument.StepsSound context.interpretAtom homogeneousRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateHomogeneousLocalData, .deriveHomogeneousSetup,
        .calculateHomogeneousConsequences,
        .deriveHomogeneousResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateHomogeneousLocalData
        .homogeneousLocalData .homogeneousLocalData
          (by decide) (by rfl) localData
    · exact certifyPremiseAwareStep context .deriveHomogeneousSetup
        [.autonomousResult, .homogeneousLocalData]
          .homogeneousSetup .homogeneousSetup
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.autonomous_reduction_and_homogeneous_data_yield_stability_setup
                  (atomOfPremise context premises .autonomousResult
                    .autonomousResult (by simp) (by rfl))
                  (atomOfPremise context premises .homogeneousLocalData
                    .homogeneousLocalData (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context
        .calculateHomogeneousConsequences .homogeneousCalculation
          .homogeneousCalculation (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveHomogeneousResult
        [.homogeneousSetup, .homogeneousCalculation]
          .homogeneousResult .homogeneousResult
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.homogeneity_yields_action_time_identity_and_necessary_stability_tests
                  (atomOfPremise context premises .homogeneousSetup
                    .homogeneousSetup (by simp) (by rfl))
                  (atomOfPremise context premises .homogeneousCalculation
                    .homogeneousCalculation (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds homogeneousRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.autonomousReduction]
    intro routeId routeMem
    simp at routeMem
    exact routeMem ▸ autonomousCertificate
  exact certifyRoute context .homogeneousStability homogeneousRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem kepler_example_route_is_semantically_realized
    (context : SemanticContext T)
    (autonomousCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .autonomousReduction)
    (localData : context.framework.KeplerExampleLocalData)
    (calculation : context.framework.KeplerExampleCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .keplerExample := by
  have stepsSound :
      argument.StepsSound context.interpretAtom keplerRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateKeplerLocalData, .deriveKeplerSetup,
        .calculateKeplerFunction, .deriveKeplerResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateKeplerLocalData
        .keplerLocalData .keplerLocalData (by decide) (by rfl) localData
    · exact certifyPremiseAwareStep context .deriveKeplerSetup
        [.autonomousResult, .keplerLocalData] .keplerSetup .keplerSetup
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.autonomous_reduction_and_kepler_data_yield_example_setup
                (atomOfPremise context premises .autonomousResult
                  .autonomousResult (by simp) (by rfl))
                (atomOfPremise context premises .keplerLocalData
                  .keplerLocalData (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .calculateKeplerFunction
        .keplerCalculation .keplerCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveKeplerResult
        [.keplerSetup, .keplerCalculation]
          .keplerResult .keplerResult
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.lambert_time_yields_verified_kepler_characteristic_function
                  (atomOfPremise context premises .keplerSetup
                    .keplerSetup (by simp) (by rfl))
                  (atomOfPremise context premises .keplerCalculation
                    .keplerCalculation (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds keplerRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.autonomousReduction]
    intro routeId routeMem
    simp at routeMem
    exact routeMem ▸ autonomousCertificate
  exact certifyRoute context .keplerExample keplerRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem general_pde_reduction_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.GeneralCharacteristicSetup)
    (calculation : context.framework.GeneralCharacteristicCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .generalPdeReduction := by
  have stepsSound :
      argument.StepsSound context.interpretAtom generalPdeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateGeneralPdeSetup, .calculateGeneralCharacteristics,
        .deriveGeneralPdeResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateGeneralPdeSetup
        .generalPdeSetup .generalPdeSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .calculateGeneralCharacteristics .generalPdeCalculation
          .generalPdeCalculation (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveGeneralPdeResult
        [.generalPdeSetup, .generalPdeCalculation]
          .generalPdeResult .generalPdeResult
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.one_fully_integrated_characteristic_system_yields_complete_pde_integral
                  (atomOfPremise context premises .generalPdeSetup
                    .generalPdeSetup (by simp) (by rfl))
                  (atomOfPremise context premises .generalPdeCalculation
                    .generalPdeCalculation (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds generalPdeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .generalPdeReduction generalPdeRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem characteristic_converse_route_is_semantically_realized
    (context : SemanticContext T)
    (generalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalPdeReduction)
    (localData : context.framework.CharacteristicConverseLocalData)
    (calculation : context.framework.CharacteristicConverseCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .characteristicConverse := by
  have stepsSound :
      argument.StepsSound context.interpretAtom converseRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateConverseLocalData, .deriveConverseSetup,
        .calculateConverse, .deriveConverseResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateConverseLocalData
        .converseLocalData .converseLocalData (by decide) (by rfl) localData
    · exact certifyPremiseAwareStep context .deriveConverseSetup
        [.generalPdeResult, .converseLocalData]
          .converseSetup .converseSetup
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.general_reduction_and_converse_data_yield_converse_setup
                  (atomOfPremise context premises .generalPdeResult
                    .generalPdeResult (by simp) (by rfl))
                  (atomOfPremise context premises .converseLocalData
                    .converseLocalData (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .calculateConverse
        .converseCalculation .converseCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveConverseResult
        [.converseSetup, .converseCalculation]
          .converseResult .converseResult
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.complete_pde_integral_recovers_complete_characteristic_integrals
                  (atomOfPremise context premises .converseSetup
                    .converseSetup (by simp) (by rfl))
                  (atomOfPremise context premises .converseCalculation
                    .converseCalculation (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds converseRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.generalPdeReduction]
    intro routeId routeMem
    simp at routeMem
    exact routeMem ▸ generalCertificate
  exact certifyRoute context .characteristicConverse converseRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem pfaff_comparison_route_is_semantically_realized
    (context : SemanticContext T)
    (generalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalPdeReduction)
    (localData : context.framework.PfaffComparisonLocalData)
    (calculation : context.framework.PfaffComparisonCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .pfaffComparison := by
  have stepsSound :
      argument.StepsSound context.interpretAtom pfaffRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePfaffLocalData, .derivePfaffSetup,
        .calculatePfaffComparison, .derivePfaffResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .statePfaffLocalData
        .pfaffLocalData .pfaffLocalData (by decide) (by rfl) localData
    · exact certifyPremiseAwareStep context .derivePfaffSetup
        [.generalPdeResult, .pfaffLocalData]
          .pfaffSetup .pfaffSetup
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.general_reduction_and_pfaff_data_yield_comparison_setup
                  (atomOfPremise context premises .generalPdeResult
                    .generalPdeResult (by simp) (by rfl))
                  (atomOfPremise context premises .pfaffLocalData
                    .pfaffLocalData (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .calculatePfaffComparison
        .pfaffCalculation .pfaffCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .derivePfaffResult
        [.pfaffSetup, .pfaffCalculation]
          .pfaffResult .pfaffResult
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.general_pfaff_problem_retains_a_sequence_beyond_the_pde_special_case
                  (atomOfPremise context premises .pfaffSetup
                    .pfaffSetup (by simp) (by rfl))
                  (atomOfPremise context premises .pfaffCalculation
                    .pfaffCalculation (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds pfaffRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.generalPdeReduction]
    intro routeId routeMem
    simp at routeMem
    exact routeMem ▸ generalCertificate
  exact certifyRoute context .pfaffComparison pfaffRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem complete_paper_route_is_semantically_realized
    (context : SemanticContext T)
    (principalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .principalEquation)
    (completeIntegralCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .completeIntegralRecovery)
    (extensionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .constraintAndTimeExtension)
    (autonomousCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .autonomousReduction)
    (hamiltonScopeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .hamiltonScopeAssessment)
    (homogeneousCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .homogeneousStability)
    (keplerCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .keplerExample)
    (generalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalPdeReduction)
    (converseCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .characteristicConverse)
    (pfaffCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .pfaffComparison) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completePaper := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom [.assembleCompletePaper]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    exact certifyPremiseAwareStep context .assembleCompletePaper
      [.principalResult, .completeIntegralResult, .extensionResult,
        .autonomousResult, .hamiltonScopeResult, .homogeneousResult,
        .keplerResult, .generalPdeResult, .converseResult, .pfaffResult]
      .completePaperResult .completePaperResult
        (by decide) (by rfl) fun premises =>
          context.framework.paper_conclusions_from_distinct_routes
            (atomOfPremise context premises .principalResult
              .principalResult (by simp) (by rfl))
            (atomOfPremise context premises .completeIntegralResult
              .completeIntegralResult (by simp) (by rfl))
            (atomOfPremise context premises .extensionResult
              .extensionResult (by simp) (by rfl))
            (atomOfPremise context premises .autonomousResult
              .autonomousResult (by simp) (by rfl))
            (atomOfPremise context premises .hamiltonScopeResult
              .hamiltonScopeResult (by simp) (by rfl))
            (atomOfPremise context premises .homogeneousResult
              .homogeneousResult (by simp) (by rfl))
            (atomOfPremise context premises .keplerResult
              .keplerResult (by simp) (by rfl))
            (atomOfPremise context premises .generalPdeResult
              .generalPdeResult (by simp) (by rfl))
            (atomOfPremise context premises .converseResult
              .converseResult (by simp) (by rfl))
            (atomOfPremise context premises .pfaffResult
              .pfaffResult (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.principalEquation, .completeIntegralRecovery,
        .constraintAndTimeExtension, .autonomousReduction,
        .hamiltonScopeAssessment, .homogeneousStability, .keplerExample,
        .generalPdeReduction, .characteristicConverse, .pfaffComparison]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact principalCertificate
    · exact completeIntegralCertificate
    · exact extensionCertificate
    · exact autonomousCertificate
    · exact hamiltonScopeCertificate
    · exact homogeneousCertificate
    · exact keplerCertificate
    · exact generalCertificate
    · exact converseCertificate
    · exact pfaffCertificate
  exact certifyRoute context .completePaper completeRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (principalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .principalEquation)
    (completeIntegralCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .completeIntegralRecovery)
    (extensionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .constraintAndTimeExtension)
    (autonomousCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .autonomousReduction)
    (hamiltonScopeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .hamiltonScopeAssessment)
    (homogeneousCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .homogeneousStability)
    (keplerCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .keplerExample)
    (generalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalPdeReduction)
    (converseCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .characteristicConverse)
    (pfaffCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .pfaffComparison)
    (completeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .completePaper) :
    forall routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  intro routeId
  cases routeId with
  | principalEquation => exact principalCertificate
  | completeIntegralRecovery => exact completeIntegralCertificate
  | constraintAndTimeExtension => exact extensionCertificate
  | autonomousReduction => exact autonomousCertificate
  | hamiltonScopeAssessment => exact hamiltonScopeCertificate
  | homogeneousStability => exact homogeneousCertificate
  | keplerExample => exact keplerCertificate
  | generalPdeReduction => exact generalCertificate
  | characteristicConverse => exact converseCertificate
  | pfaffComparison => exact pfaffCertificate
  | completePaper => exact completeCertificate

end SemanticContext

end PhysicsLogic.Papers.JacobiPDEReduction1837
