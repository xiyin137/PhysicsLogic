import PhysicsLogic.Papers.HamiltonGeneralMethod1834
import PhysicsLogic.Papers.HamiltonGeneralMethod1834.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Hamilton 1834

Every source-map atom is interpreted by paper-local dynamics semantics. Every
route has a checked semantic certificate, and dependent routes consume the
certified output of their declared predecessors.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.HamiltonGeneralMethod1834

open PhysicsLogic.Logic

structure SemanticContext (T : HamiltonTypes) where
  framework : HamiltonFramework T

namespace SemanticContext

variable {T : HamiltonTypes}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .generalSetup => context.framework.GeneralDynamicsSetup
  | .stationaryActionComparisonScope =>
      context.framework.StationaryActionComparisonScope
  | .varyingActionCalculation => context.framework.VaryingActionCalculation
  | .varyingActionResult => context.framework.EstablishedVaryingAction
  | .endpointDerivativeCalculation =>
      context.framework.EndpointDerivativeCalculation
  | .endpointDerivativeResult =>
      context.framework.EstablishedEndpointDerivatives
  | .recoverySetup => context.framework.CharacteristicRecoverySetup
  | .completeRecoveryCalculation =>
      context.framework.CharacteristicRecoveryCalculation
  | .recoveryResult => context.framework.EstablishedCharacteristicRecovery
  | .equationSetup => context.framework.CharacteristicEquationSetup
  | .equationVerification =>
      context.framework.CharacteristicEquationCalculation
  | .equationResult =>
      context.framework.EstablishedCharacteristicEquationVerification
  | .methodApplicabilityScope =>
      context.framework.CharacteristicMethodApplicabilityScope
  | .relativeSetup => context.framework.RelativeReductionSetup
  | .relativeCalculation => context.framework.RelativeReductionCalculation
  | .relativeResult => context.framework.EstablishedRelativeReduction
  | .ternarySetup => context.framework.TernaryCharacteristicSetup
  | .ternaryCalculation => context.framework.TernaryCharacteristicCalculation
  | .ternaryResult =>
      context.framework.EstablishedTernaryCharacteristicRecovery
  | .multipleGeometrySetup => context.framework.MultipleSystemGeometrySetup
  | .multipleGeometryCalculation =>
      context.framework.MultipleSystemGeometryCalculation
  | .multipleGeometryResult =>
      context.framework.EstablishedMultipleSystemGeometryReduction
  | .binarySetup => context.framework.BinaryReductionSetup
  | .binaryCalculation => context.framework.BinaryReductionCalculation
  | .binaryResult => context.framework.EstablishedBinaryReduction
  | .keplerSetup => context.framework.KeplerSpecializationSetup
  | .keplerCalculation => context.framework.KeplerSpecializationCalculation
  | .keplerResult => context.framework.EstablishedKeplerSpecialization
  | .perturbationSetup => context.framework.PerturbationSetup
  | .exactCorrection => context.framework.ExactCorrectionCalculation
  | .relativeCorrectionSourceFormula =>
      context.framework.RelativeCorrectionSourceFormulaAt
  | .approximateCorrection =>
      context.framework.FirstOrderPerturbationCalculation
  | .perturbationResult => context.framework.EstablishedPerturbationScheme
  | .principalSetup => context.framework.PrincipalFunctionSetup
  | .principalCalculation => context.framework.PrincipalFunctionCalculation
  | .principalResult => context.framework.EstablishedPrincipalFunction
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

theorem method_applicability_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (scope : context.framework.CharacteristicMethodApplicabilityScope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .methodApplicabilityScope := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        methodApplicabilityScopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMethodApplicabilityScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    exact certifyPremiseFreeAtomStep context .stateMethodApplicabilityScope
      .methodApplicabilityScope .methodApplicabilityScope
        (by decide) (by rfl) scope
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds methodApplicabilityScopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .methodApplicabilityScope
    methodApplicabilityScopeRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem varying_action_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.GeneralDynamicsSetup)
    (stationary : context.framework.StationaryActionComparisonScope)
    (calculation : context.framework.VaryingActionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .varyingAction := by
  have stepsSound :
      argument.StepsSound context.interpretAtom varyingActionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateGeneralSetup, .stateStationaryActionComparison,
        .supplyVaryingActionCalculation, .deriveVaryingAction]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateGeneralSetup
        .generalSetup .generalSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .stateStationaryActionComparison .stationaryActionComparisonScope
          .stationaryActionComparisonScope
          (by decide) (by rfl) stationary
    · exact certifyPremiseFreeAtomStep context
        .supplyVaryingActionCalculation .varyingActionCalculation
          .varyingActionCalculation
          (by decide) (by rfl) calculation
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveVaryingAction
          [.generalSetup, .stationaryActionComparisonScope,
            .varyingActionCalculation]
          .varyingActionResult (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .generalSetup
          .generalSetup (by simp) (by rfl)
      have selectedStationary :=
        atomOfPremiseIn context premises .stationaryActionComparisonScope
          .stationaryActionComparisonScope (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .varyingActionCalculation
          .varyingActionCalculation (by simp) (by rfl)
      exact atomClaim context .varyingActionResult .varyingActionResult
        (by rfl)
          (context.framework
            |>.dynamically_possible_endpoint_variation_establishes_varying_action
              selectedSetup selectedStationary selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds varyingActionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .varyingAction varyingActionRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem endpoint_derivatives_route_is_semantically_realized
    (context : SemanticContext T)
    (varyingCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .varyingAction)
    (calculation : context.framework.EndpointDerivativeCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .endpointDerivatives := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        endpointDerivativeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyEndpointDerivativeCalculation, .deriveEndpointDerivatives]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .supplyEndpointDerivativeCalculation .endpointDerivativeCalculation
          .endpointDerivativeCalculation
          (by decide) (by rfl) calculation
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveEndpointDerivatives
          [.varyingActionResult, .endpointDerivativeCalculation]
          .endpointDerivativeResult (by decide) (by decide)
      intro premises
      have selectedVarying :=
        atomOfPremiseIn context premises .varyingActionResult
          .varyingActionResult (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .endpointDerivativeCalculation
          .endpointDerivativeCalculation (by simp) (by rfl)
      exact atomClaim context .endpointDerivativeResult
        .endpointDerivativeResult (by rfl)
          (context.framework
            |>.varying_action_recovers_opposite_signed_endpoint_momenta
              selectedVarying selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds endpointDerivativeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.varyingAction]
    intro routeId routeMem
    simp at routeMem
    exact routeMem ▸ varyingCertificate
  exact certifyRoute context .endpointDerivatives endpointDerivativeRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem characteristic_recovery_route_is_semantically_realized
    (context : SemanticContext T)
    (varyingCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .varyingAction)
    (endpointCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .endpointDerivatives)
    (setup : context.framework.CharacteristicRecoverySetup)
    (calculation : context.framework.CharacteristicRecoveryCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .characteristicRecovery := by
  have stepsSound :
      argument.StepsSound context.interpretAtom recoveryRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateRecoverySetup, .supplyCompleteRecoveryCalculation,
        .deriveCompleteRecovery]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateRecoverySetup
        .recoverySetup .recoverySetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .supplyCompleteRecoveryCalculation .completeRecoveryCalculation
          .completeRecoveryCalculation
          (by decide) (by rfl) calculation
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveCompleteRecovery
          [.endpointDerivativeResult, .recoverySetup,
            .completeRecoveryCalculation]
          .recoveryResult (by decide) (by decide)
      intro premises
      have selectedEndpoint :=
        atomOfPremiseIn context premises .endpointDerivativeResult
          .endpointDerivativeResult (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremiseIn context premises .recoverySetup
          .recoverySetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .completeRecoveryCalculation
          .completeRecoveryCalculation (by simp) (by rfl)
      exact atomClaim context .recoveryResult .recoveryResult
        (by rfl)
          (context.framework
            |>.endpoint_and_parameter_derivatives_recover_complete_motion
              selectedEndpoint selectedSetup selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds recoveryRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.endpointDerivatives, .varyingAction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact endpointCertificate
    · exact varyingCertificate
  exact certifyRoute context .characteristicRecovery recoveryRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem characteristic_equations_route_is_semantically_realized
    (context : SemanticContext T)
    (varyingCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .varyingAction)
    (endpointCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .endpointDerivatives)
    (setup : context.framework.CharacteristicEquationSetup)
    (calculation : context.framework.CharacteristicEquationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .characteristicEquations := by
  have stepsSound :
      argument.StepsSound context.interpretAtom equationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateEquationSetup, .supplyCharacteristicEquationCalculation,
        .deriveEquationResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateEquationSetup
        .equationSetup .equationSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .supplyCharacteristicEquationCalculation .equationVerification
          .equationVerification
          (by decide) (by rfl) calculation
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveEquationResult
          [.endpointDerivativeResult, .equationSetup, .equationVerification]
          .equationResult (by decide) (by decide)
      intro premises
      have selectedEndpoint :=
        atomOfPremiseIn context premises .endpointDerivativeResult
          .endpointDerivativeResult (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremiseIn context premises .equationSetup
          .equationSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .equationVerification
          .equationVerification (by simp) (by rfl)
      exact atomClaim context .equationResult .equationResult
        (by rfl)
          (context.framework
            |>.endpoint_energy_equations_recover_motion_and_known_integrals
              selectedEndpoint selectedSetup selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds equationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.endpointDerivatives, .varyingAction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact endpointCertificate
    · exact varyingCertificate
  exact certifyRoute context .characteristicEquations equationRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem relative_reduction_route_is_semantically_realized
    (context : SemanticContext T)
    (varyingCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .varyingAction)
    (setup : context.framework.RelativeReductionSetup)
    (calculation : context.framework.RelativeReductionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .relativeReduction := by
  have stepsSound :
      argument.StepsSound context.interpretAtom relativeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateRelativeSetup, .supplyRelativeReductionCalculation,
        .deriveRelativeResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateRelativeSetup
        .relativeSetup .relativeSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .supplyRelativeReductionCalculation .relativeCalculation
          .relativeCalculation
          (by decide) (by rfl) calculation
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveRelativeResult
          [.varyingActionResult, .relativeSetup, .relativeCalculation]
          .relativeResult (by decide) (by decide)
      intro premises
      have selectedVarying :=
        atomOfPremiseIn context premises .varyingActionResult
          .varyingActionResult (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremiseIn context premises .relativeSetup
          .relativeSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .relativeCalculation
          .relativeCalculation (by simp) (by rfl)
      exact atomClaim context .relativeResult .relativeResult
        (by rfl)
          (context.framework
            |>.transformed_coordinates_separate_centre_and_relative_dynamics
              selectedVarying selectedSetup selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds relativeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.varyingAction]
    intro routeId routeMem
    simp at routeMem
    exact routeMem ▸ varyingCertificate
  exact certifyRoute context .relativeReduction relativeRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem ternary_characteristic_recovery_route_is_semantically_realized
    (context : SemanticContext T)
    (varyingCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .varyingAction)
    (relativeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .relativeReduction)
    (setup : context.framework.TernaryCharacteristicSetup)
    (calculation : context.framework.TernaryCharacteristicCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .ternaryCharacteristicRecovery := by
  have stepsSound :
      argument.StepsSound context.interpretAtom ternaryRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateTernarySetup, .supplyTernaryCharacteristicCalculation,
        .deriveTernaryResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateTernarySetup
        .ternarySetup .ternarySetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .supplyTernaryCharacteristicCalculation .ternaryCalculation
          .ternaryCalculation
          (by decide) (by rfl) calculation
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveTernaryResult
          [.varyingActionResult, .relativeResult, .ternarySetup,
            .ternaryCalculation]
          .ternaryResult (by decide) (by decide)
      intro premises
      have selectedVarying :=
        atomOfPremiseIn context premises .varyingActionResult
          .varyingActionResult (by simp) (by rfl)
      have selectedRelative :=
        atomOfPremiseIn context premises .relativeResult
          .relativeResult (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremiseIn context premises .ternarySetup
          .ternarySetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .ternaryCalculation
          .ternaryCalculation (by simp) (by rfl)
      exact atomClaim context .ternaryResult .ternaryResult
        (by rfl)
          (context.framework
            |>.ternary_characteristic_action_recovers_full_and_relative_integrals
              selectedVarying selectedRelative selectedSetup
                selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds ternaryRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.varyingAction, .relativeReduction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact varyingCertificate
    · exact relativeCertificate
  exact certifyRoute context .ternaryCharacteristicRecovery ternaryRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem multiple_system_geometry_route_is_semantically_realized
    (context : SemanticContext T)
    (varyingCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .varyingAction)
    (relativeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .relativeReduction)
    (ternaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .ternaryCharacteristicRecovery)
    (setup : context.framework.MultipleSystemGeometrySetup)
    (calculation : context.framework.MultipleSystemGeometryCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .multipleSystemGeometry := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        multipleGeometryRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMultipleGeometrySetup, .supplyMultipleGeometryCalculation,
        .deriveMultipleGeometryResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateMultipleGeometrySetup
        .multipleGeometrySetup .multipleGeometrySetup
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .supplyMultipleGeometryCalculation .multipleGeometryCalculation
          .multipleGeometryCalculation
          (by decide) (by rfl) calculation
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveMultipleGeometryResult
          [.ternaryResult, .multipleGeometrySetup,
            .multipleGeometryCalculation]
          .multipleGeometryResult (by decide) (by decide)
      intro premises
      have selectedTernary :=
        atomOfPremiseIn context premises .ternaryResult
          .ternaryResult (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremiseIn context premises .multipleGeometrySetup
          .multipleGeometrySetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .multipleGeometryCalculation
          .multipleGeometryCalculation (by simp) (by rfl)
      exact atomClaim context .multipleGeometryResult .multipleGeometryResult
        (by rfl)
          (context.framework
            |>.translation_rotation_constraints_reduce_ternary_action_to_geometry
              selectedTernary selectedSetup selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds multipleGeometryRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.ternaryCharacteristicRecovery, .varyingAction, .relativeReduction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact ternaryCertificate
    · exact varyingCertificate
    · exact relativeCertificate
  exact certifyRoute context .multipleSystemGeometry multipleGeometryRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem binary_motion_route_is_semantically_realized
    (context : SemanticContext T)
    (varyingCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .varyingAction)
    (relativeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .relativeReduction)
    (setup : context.framework.BinaryReductionSetup)
    (calculation : context.framework.BinaryReductionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .binaryMotion := by
  have stepsSound :
      argument.StepsSound context.interpretAtom binaryRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateBinarySetup, .supplyBinaryReductionCalculation, .deriveBinaryResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateBinarySetup
        .binarySetup .binarySetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .supplyBinaryReductionCalculation .binaryCalculation
          .binaryCalculation
          (by decide) (by rfl) calculation
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveBinaryResult
          [.relativeResult, .binarySetup, .binaryCalculation]
          .binaryResult (by decide) (by decide)
      intro premises
      have selectedRelative :=
        atomOfPremiseIn context premises .relativeResult
          .relativeResult (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremiseIn context premises .binarySetup
          .binarySetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .binaryCalculation
          .binaryCalculation (by simp) (by rfl)
      exact atomClaim context .binaryResult .binaryResult
        (by rfl)
          (context.framework
            |>.binary_quadrature_recovers_centre_orbit_area_and_time_laws
              selectedRelative selectedSetup selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds binaryRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.relativeReduction, .varyingAction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact relativeCertificate
    · exact varyingCertificate
  exact certifyRoute context .binaryMotion binaryRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem kepler_specialization_route_is_semantically_realized
    (context : SemanticContext T)
    (varyingCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .varyingAction)
    (relativeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .relativeReduction)
    (binaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .binaryMotion)
    (setup : context.framework.KeplerSpecializationSetup)
    (calculation : context.framework.KeplerSpecializationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .keplerSpecialization := by
  have stepsSound :
      argument.StepsSound context.interpretAtom keplerRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateKeplerSetup, .supplyKeplerSpecializationCalculation, .deriveKeplerResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateKeplerSetup
        .keplerSetup .keplerSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .supplyKeplerSpecializationCalculation .keplerCalculation
          .keplerCalculation
          (by decide) (by rfl) calculation
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveKeplerResult
          [.binaryResult, .keplerSetup, .keplerCalculation]
          .keplerResult (by decide) (by decide)
      intro premises
      have selectedBinary :=
        atomOfPremiseIn context premises .binaryResult
          .binaryResult (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremiseIn context premises .keplerSetup
          .keplerSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .keplerCalculation
          .keplerCalculation (by simp) (by rfl)
      exact atomClaim context .keplerResult .keplerResult
        (by rfl)
          (context.framework
            |>.newtonian_binary_action_recovers_conics_and_lambert_time
              selectedBinary selectedSetup selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds keplerRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.binaryMotion, .relativeReduction, .varyingAction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact binaryCertificate
    · exact relativeCertificate
    · exact varyingCertificate
  exact certifyRoute context .keplerSpecialization keplerRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem perturbation_scheme_route_is_semantically_realized
    (context : SemanticContext T)
    (varyingCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .varyingAction)
    (relativeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .relativeReduction)
    (ternaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .ternaryCharacteristicRecovery)
    (multipleGeometryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .multipleSystemGeometry)
    (setup : context.framework.PerturbationSetup)
    (exactCalculation : context.framework.ExactCorrectionCalculation)
    (approximation : context.framework.FirstOrderPerturbationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .perturbationScheme := by
  have stepsSound :
      argument.StepsSound context.interpretAtom perturbationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePerturbationSetup, .supplyExactCorrectionCalculation,
        .retainRelativeCorrectionSourceFormula,
        .supplyFirstOrderPerturbationCalculation, .derivePerturbationResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .statePerturbationSetup
        .perturbationSetup .perturbationSetup
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .supplyExactCorrectionCalculation .exactCorrection
          .exactCorrection
          (by decide) (by rfl) exactCalculation
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .retainRelativeCorrectionSourceFormula
          [.varyingActionResult, .perturbationSetup, .exactCorrection]
          .relativeCorrectionSourceFormula (by decide) (by decide)
      intro premises
      have selectedVarying :=
        atomOfPremiseIn context premises .varyingActionResult
          .varyingActionResult (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremiseIn context premises .perturbationSetup
          .perturbationSetup (by simp) (by rfl)
      have selectedExact :=
        atomOfPremiseIn context premises .exactCorrection
          .exactCorrection (by simp) (by rfl)
      exact atomClaim context .relativeCorrectionSourceFormula
        .relativeCorrectionSourceFormula (by rfl)
          (context.framework
            |>.exact_correction_calculation_retains_equations_O5_and_P5
              selectedVarying selectedSetup selectedExact)
    · exact certifyPremiseFreeAtomStep context
        .supplyFirstOrderPerturbationCalculation .approximateCorrection
          .approximateCorrection
          (by decide) (by rfl) approximation
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .derivePerturbationResult
          [.varyingActionResult, .multipleGeometryResult,
            .perturbationSetup, .exactCorrection,
            .relativeCorrectionSourceFormula, .approximateCorrection]
          .perturbationResult (by decide) (by decide)
      intro premises
      have selectedVarying :=
        atomOfPremiseIn context premises .varyingActionResult
          .varyingActionResult (by simp) (by rfl)
      have selectedGeometry :=
        atomOfPremiseIn context premises .multipleGeometryResult
          .multipleGeometryResult (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremiseIn context premises .perturbationSetup
          .perturbationSetup (by simp) (by rfl)
      have selectedExact :=
        atomOfPremiseIn context premises .exactCorrection
          .exactCorrection (by simp) (by rfl)
      have selectedSourceFormula :=
        atomOfPremiseIn context premises .relativeCorrectionSourceFormula
          .relativeCorrectionSourceFormula (by simp) (by rfl)
      have selectedApproximation :=
        atomOfPremiseIn context premises .approximateCorrection
          .approximateCorrection (by simp) (by rfl)
      exact atomClaim context .perturbationResult .perturbationResult
        (by rfl)
          (context.framework
            |>.exact_action_split_and_order_control_yield_predominant_mass_perturbations
              selectedVarying selectedGeometry selectedSetup
                selectedSourceFormula selectedExact selectedApproximation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds perturbationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.varyingAction, .multipleSystemGeometry,
        .ternaryCharacteristicRecovery, .relativeReduction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact varyingCertificate
    · exact multipleGeometryCertificate
    · exact ternaryCertificate
    · exact relativeCertificate
  exact certifyRoute context .perturbationScheme perturbationRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem perturbation_route_exposes_relative_correction_source_formula
    (context : SemanticContext T)
    (varying : context.framework.EstablishedVaryingAction)
    (setup : context.framework.PerturbationSetup)
    (calculation : context.framework.ExactCorrectionCalculation) :
    context.interpretAtom .relativeCorrectionSourceFormula :=
  context.framework
    |>.exact_correction_calculation_retains_equations_O5_and_P5
      varying setup calculation

theorem principal_function_route_is_semantically_realized
    (context : SemanticContext T)
    (varyingCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .varyingAction)
    (setup : context.framework.PrincipalFunctionSetup)
    (calculation : context.framework.PrincipalFunctionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .principalFunction := by
  have stepsSound :
      argument.StepsSound context.interpretAtom principalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePrincipalSetup, .supplyPrincipalFunctionCalculation,
        .derivePrincipalResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .statePrincipalSetup
        .principalSetup .principalSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .supplyPrincipalFunctionCalculation .principalCalculation
          .principalCalculation
          (by decide) (by rfl) calculation
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .derivePrincipalResult
          [.varyingActionResult, .principalSetup, .principalCalculation]
          .principalResult (by decide) (by decide)
      intro premises
      have selectedVarying :=
        atomOfPremiseIn context premises .varyingActionResult
          .varyingActionResult (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremiseIn context premises .principalSetup
          .principalSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .principalCalculation
          .principalCalculation (by simp) (by rfl)
      exact atomClaim context .principalResult .principalResult
        (by rfl)
          (context.framework
            |>.time_principal_function_retains_variation_dynamics_and_sketch_scope
              selectedVarying selectedSetup selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds principalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.varyingAction]
    intro routeId routeMem
    simp at routeMem
    exact routeMem ▸ varyingCertificate
  exact certifyRoute context .principalFunction principalRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem complete_paper_route_is_semantically_realized
    (context : SemanticContext T)
    (varyingCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .varyingAction)
    (endpointCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .endpointDerivatives)
    (recoveryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .characteristicRecovery)
    (equationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .characteristicEquations)
    (applicabilityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .methodApplicabilityScope)
    (relativeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .relativeReduction)
    (ternaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .ternaryCharacteristicRecovery)
    (multipleGeometryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .multipleSystemGeometry)
    (binaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .binaryMotion)
    (keplerCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .keplerSpecialization)
    (perturbationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .perturbationScheme)
    (principalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .principalFunction) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completePaper := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom [.assembleCompletePaper]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply PaperArgument.stepSound_of_rule_lookup
      argument context.interpretAtom .assembleCompletePaper
        [.varyingActionResult, .endpointDerivativeResult, .recoveryResult,
          .equationResult, .methodApplicabilityScope,
          .relativeResult, .ternaryResult, .multipleGeometryResult,
          .binaryResult, .keplerResult, .perturbationResult, .principalResult]
        .completePaperResult (by decide) (by decide)
    intro premises
    have selectedVarying :=
      atomOfPremiseIn context premises .varyingActionResult
        .varyingActionResult (by simp) (by rfl)
    have selectedEndpoint :=
      atomOfPremiseIn context premises .endpointDerivativeResult
        .endpointDerivativeResult (by simp) (by rfl)
    have selectedRecovery :=
      atomOfPremiseIn context premises .recoveryResult
        .recoveryResult (by simp) (by rfl)
    have selectedEquations :=
      atomOfPremiseIn context premises .equationResult
        .equationResult (by simp) (by rfl)
    have selectedApplicability :=
      atomOfPremiseIn context premises .methodApplicabilityScope
        .methodApplicabilityScope (by simp) (by rfl)
    have selectedRelative :=
      atomOfPremiseIn context premises .relativeResult
        .relativeResult (by simp) (by rfl)
    have selectedTernary :=
      atomOfPremiseIn context premises .ternaryResult
        .ternaryResult (by simp) (by rfl)
    have selectedGeometry :=
      atomOfPremiseIn context premises .multipleGeometryResult
        .multipleGeometryResult (by simp) (by rfl)
    have selectedBinary :=
      atomOfPremiseIn context premises .binaryResult
        .binaryResult (by simp) (by rfl)
    have selectedKepler :=
      atomOfPremiseIn context premises .keplerResult
        .keplerResult (by simp) (by rfl)
    have selectedPerturbation :=
      atomOfPremiseIn context premises .perturbationResult
        .perturbationResult (by simp) (by rfl)
    have selectedPrincipal :=
      atomOfPremiseIn context premises .principalResult
        .principalResult (by simp) (by rfl)
    exact atomClaim context .completePaperResult .completePaperResult
      (by rfl)
        (context.framework.paper_conclusions_from_distinct_routes
          selectedVarying selectedEndpoint selectedRecovery selectedEquations
            selectedApplicability selectedRelative selectedTernary
              selectedGeometry selectedBinary selectedKepler
                selectedPerturbation selectedPrincipal)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.varyingAction, .endpointDerivatives, .characteristicRecovery,
        .characteristicEquations, .methodApplicabilityScope,
        .relativeReduction, .ternaryCharacteristicRecovery,
        .multipleSystemGeometry, .binaryMotion,
        .keplerSpecialization, .perturbationScheme, .principalFunction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
    · exact varyingCertificate
    · exact endpointCertificate
    · exact recoveryCertificate
    · exact equationCertificate
    · exact applicabilityCertificate
    · exact relativeCertificate
    · exact ternaryCertificate
    · exact multipleGeometryCertificate
    · exact binaryCertificate
    · exact keplerCertificate
    · exact perturbationCertificate
    · exact principalCertificate
  exact certifyRoute context .completePaper completeRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (varyingCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .varyingAction)
    (endpointCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .endpointDerivatives)
    (recoveryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .characteristicRecovery)
    (equationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .characteristicEquations)
    (applicabilityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .methodApplicabilityScope)
    (relativeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .relativeReduction)
    (ternaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .ternaryCharacteristicRecovery)
    (multipleGeometryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .multipleSystemGeometry)
    (binaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .binaryMotion)
    (keplerCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .keplerSpecialization)
    (perturbationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .perturbationScheme)
    (principalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .principalFunction)
    (completeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .completePaper) :
    forall routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  intro routeId
  cases routeId with
  | varyingAction => exact varyingCertificate
  | endpointDerivatives => exact endpointCertificate
  | characteristicRecovery => exact recoveryCertificate
  | characteristicEquations => exact equationCertificate
  | methodApplicabilityScope => exact applicabilityCertificate
  | relativeReduction => exact relativeCertificate
  | ternaryCharacteristicRecovery => exact ternaryCertificate
  | multipleSystemGeometry => exact multipleGeometryCertificate
  | binaryMotion => exact binaryCertificate
  | keplerSpecialization => exact keplerCertificate
  | perturbationScheme => exact perturbationCertificate
  | principalFunction => exact principalCertificate
  | completePaper => exact completeCertificate

end SemanticContext

end PhysicsLogic.Papers.HamiltonGeneralMethod1834
