import PhysicsLogic.Papers.Kennard1927
import PhysicsLogic.Papers.Kennard1927.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Kennard 1927

Every source-map atom receives proposition-valued paper-local semantics and
every route has a checked semantic realization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Kennard1927

open PhysicsLogic.Logic

structure SemanticContext (T : KennardTypes) where
  framework : KennardFramework T

namespace SemanticContext

variable {T : KennardTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .transformationProbabilitySetup =>
      context.framework.TransformationProbabilitySetup
  | .transformationProbabilityCalculation =>
      context.framework.TransformationProbabilityCalculation
  | .dualProbabilityDescription =>
      context.framework.EstablishedDualProbabilityDescription
  | .precisionLocalSetup =>
      context.framework.PrecisionLocalSetup
  | .precisionSetup =>
      context.framework.PrecisionSetup
  | .gaussianMinimumLocalSetup =>
      context.framework.GaussianMinimumLocalSetup
  | .gaussianMinimumSetup =>
      context.framework.GaussianMinimumSetup
  | .gaussianMinimumCalculation =>
      context.framework.GaussianMinimumCalculation
  | .gaussianMinimum =>
      context.framework.EstablishedGaussianMinimum
  | .generalPositivityCalculation =>
      context.framework.GeneralPositivityCalculation
  | .generalKennardInequality =>
      context.framework.EstablishedGeneralKennardInequality
  | .sharedStateDispersionUncertainty =>
      context.framework.toStateDispersionUncertaintyContext
        |>.EstablishedStateDispersionUncertaintyAt
          context.framework.sharedStateDispersionModel
  | .alternativeExactObservationLocalSetup =>
      context.framework.AlternativeExactObservationLocalSetup
  | .alternativeExactObservationSetup =>
      context.framework.AlternativeExactObservationSetup
  | .alternativeExactObservationCalculation =>
      context.framework.AlternativeExactObservationCalculation
  | .alternativeExactObservationInterpretation =>
      context.framework.EstablishedAlternativeExactObservationInterpretation
  | .jointLimitedObservationSetup =>
      context.framework.JointLimitedObservationSetup
  | .jointObservationInterpretationCalculation =>
      context.framework.JointObservationInterpretationCalculation
  | .jointObservationInterpretation =>
      context.framework.EstablishedJointObservationInterpretation
  | .simpleMotionSetup =>
      context.framework.SimpleMotionSetup
  | .simpleMotionCalculation =>
      context.framework.SimpleMotionCalculation
  | .simpleMotionScope =>
      context.framework.EstablishedSimpleMotionScope
  | .noncommutativeScopeCalculation =>
      context.framework.NoncommutativeScopeCalculation
  | .noncommutativeScopeResult =>
      ∀ motion,
        context.framework.noncommutativeMultiplicationChangesEquationFormAt
            motion context.framework.selectedRegime →
          context.framework.additionalQuantumDepartureExpectedAt
              motion context.framework.selectedRegime ∧
            context.framework.departureNotObtainedBySimpleUncertaintyTransferAt
              motion context.framework.selectedRegime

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
      argument.ClaimsHold context.interpretAtom premises →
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

theorem transformation_probability_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.TransformationProbabilitySetup)
    (calculation :
      context.framework.TransformationProbabilityCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .transformationProbability := by
  have setupClaim :=
    atomClaim context .transformationSetup
      .transformationProbabilitySetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .transformationCalculation
      .transformationProbabilityCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        transformationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateTransformationSetup, .supplyTransformationCalculation,
        .deriveDualProbability]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateTransformationSetup
        .transformationSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context
        .supplyTransformationCalculation .transformationCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveDualProbability
        [.transformationSetup, .transformationCalculation]
          .dualProbability (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.transformationSetup, .transformationCalculation] premises
          .transformationSetup .transformationProbabilitySetup
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.transformationSetup, .transformationCalculation] premises
          .transformationCalculation .transformationProbabilityCalculation
            (by simp) (by rfl)
      exact atomClaim context .dualProbability .dualProbabilityDescription
        (by rfl)
        (context.framework
          |>.transformation_amplitudes_define_alternative_probability_curves
            setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds transformationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .transformationProbability transformationRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem precision_definitions_route_is_semantically_realized
    (context : SemanticContext T)
    (transformationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .transformationProbability)
    (localSetup : context.framework.PrecisionLocalSetup) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .precisionDefinitions := by
  have localSetupClaim :=
    atomClaim context .precisionLocalSetup .precisionLocalSetup
      (by rfl) localSetup
  have stepsSound :
      argument.StepsSound context.interpretAtom precisionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePrecisionLocalSetup, .assemblePrecisionSetup]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .statePrecisionLocalSetup
        .precisionLocalSetup (by decide) localSetupClaim
    · apply certifyPremiseAwareStep context .assemblePrecisionSetup
        [.dualProbability, .precisionLocalSetup] .precisionSetup
          (by decide)
      intro premises
      have dualFromPremises := atomOfPremise context
        [.dualProbability, .precisionLocalSetup] premises
          .dualProbability .dualProbabilityDescription (by simp) (by rfl)
      have localSetupFromPremises := atomOfPremise context
        [.dualProbability, .precisionLocalSetup] premises
          .precisionLocalSetup .precisionLocalSetup (by simp) (by rfl)
      exact atomClaim context .precisionSetup .precisionSetup
        (by rfl)
        (context.framework
          |>.dual_probability_and_local_precision_definitions_establish_setup
            dualFromPremises localSetupFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds precisionRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.transformationProbability]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact transformationCertificate
  exact
    certifyRoute context .precisionDefinitions precisionRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem gaussian_minimum_route_is_semantically_realized
    (context : SemanticContext T)
    (transformationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .transformationProbability)
    (precisionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .precisionDefinitions)
    (localSetup : context.framework.GaussianMinimumLocalSetup)
    (calculation : context.framework.GaussianMinimumCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .gaussianMinimum := by
  have localSetupClaim :=
    atomClaim context .gaussianLocalSetup .gaussianMinimumLocalSetup
      (by rfl) localSetup
  have calculationClaim :=
    atomClaim context .gaussianCalculation .gaussianMinimumCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom gaussianRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateGaussianLocalSetup, .assembleGaussianSetup,
        .supplyGaussianCalculation, .deriveGaussianResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateGaussianLocalSetup
        .gaussianLocalSetup (by decide) localSetupClaim
    · apply certifyPremiseAwareStep context .assembleGaussianSetup
        [.precisionSetup, .gaussianLocalSetup] .gaussianSetup
          (by decide)
      intro premises
      have precisionFromPremises := atomOfPremise context
        [.precisionSetup, .gaussianLocalSetup] premises .precisionSetup
          .precisionSetup (by simp) (by rfl)
      have localSetupFromPremises := atomOfPremise context
        [.precisionSetup, .gaussianLocalSetup] premises
          .gaussianLocalSetup .gaussianMinimumLocalSetup (by simp) (by rfl)
      exact atomClaim context .gaussianSetup .gaussianMinimumSetup
        (by rfl)
        (context.framework
          |>.precision_and_local_gaussian_choice_establish_minimum_setup
            precisionFromPremises localSetupFromPremises)
    · exact certifyPremiseFreeStep context .supplyGaussianCalculation
        .gaussianCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveGaussianResult
        [.gaussianSetup, .gaussianCalculation]
          .gaussianResult (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.gaussianSetup, .gaussianCalculation] premises
          .gaussianSetup .gaussianMinimumSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.gaussianSetup, .gaussianCalculation] premises
          .gaussianCalculation .gaussianMinimumCalculation
            (by simp) (by rfl)
      exact atomClaim context .gaussianResult .gaussianMinimum
        (by rfl)
        (context.framework
          |>.gaussian_amplitude_saturates_kennard_bound
            setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds gaussianRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.precisionDefinitions, .transformationProbability]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact precisionCertificate
    · exact transformationCertificate
  exact
    certifyRoute context .gaussianMinimum gaussianRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem general_inequality_route_is_semantically_realized
    (context : SemanticContext T)
    (transformationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .transformationProbability)
    (precisionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .precisionDefinitions)
    (calculation : context.framework.GeneralPositivityCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .generalInequality := by
  have calculationClaim :=
    atomClaim context .positivityCalculation
      .generalPositivityCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom generalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyPositivityCalculation, .deriveGeneralResult,
        .realizeSharedResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyPositivityCalculation
        .positivityCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveGeneralResult
        [.precisionSetup, .positivityCalculation]
          .generalResult (by decide)
      intro premises
      have precisionFromPremises := atomOfPremise context
        [.precisionSetup, .positivityCalculation] premises
          .precisionSetup .precisionSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.precisionSetup, .positivityCalculation] premises
          .positivityCalculation .generalPositivityCalculation
            (by simp) (by rfl)
      exact atomClaim context .generalResult .generalKennardInequality
        (by rfl)
        (context.framework
          |>.positivity_calculation_establishes_general_kennard_inequality
            precisionFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context .realizeSharedResult
        [.generalResult] .sharedResult (by decide)
      intro premises
      have generalFromPremises := atomOfPremise context
        [.generalResult] premises .generalResult
          .generalKennardInequality (by simp) (by rfl)
      exact atomClaim context .sharedResult
        .sharedStateDispersionUncertainty (by rfl)
        (context.framework
          |>.established_general_inequality_realizes_shared_state_dispersion_uncertainty
            generalFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds generalRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.precisionDefinitions, .transformationProbability]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact precisionCertificate
    · exact transformationCertificate
  exact
    certifyRoute context .generalInequality generalRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem alternative_exact_observations_route_is_semantically_realized
    (context : SemanticContext T)
    (transformationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .transformationProbability)
    (localSetup : context.framework.AlternativeExactObservationLocalSetup)
    (calculation :
      context.framework.AlternativeExactObservationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .alternativeExactObservations := by
  have localSetupClaim :=
    atomClaim context .alternativeLocalSetup
      .alternativeExactObservationLocalSetup (by rfl) localSetup
  have calculationClaim :=
    atomClaim context .alternativeCalculation
      .alternativeExactObservationCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        alternativeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateAlternativeLocalSetup, .assembleAlternativeSetup,
        .supplyAlternativeCalculation, .deriveAlternativeResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateAlternativeLocalSetup
        .alternativeLocalSetup (by decide) localSetupClaim
    · apply certifyPremiseAwareStep context .assembleAlternativeSetup
        [.dualProbability, .alternativeLocalSetup] .alternativeSetup
          (by decide)
      intro premises
      have dualFromPremises := atomOfPremise context
        [.dualProbability, .alternativeLocalSetup] premises
          .dualProbability
          .dualProbabilityDescription (by simp) (by rfl)
      have localSetupFromPremises := atomOfPremise context
        [.dualProbability, .alternativeLocalSetup] premises
          .alternativeLocalSetup .alternativeExactObservationLocalSetup
            (by simp) (by rfl)
      exact atomClaim context .alternativeSetup
        .alternativeExactObservationSetup (by rfl)
        (context.framework
          |>.dual_probability_and_local_exact_observations_establish_setup
            dualFromPremises localSetupFromPremises)
    · exact certifyPremiseFreeStep context .supplyAlternativeCalculation
        .alternativeCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveAlternativeResult
        [.alternativeSetup, .alternativeCalculation]
          .alternativeResult (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.alternativeSetup, .alternativeCalculation] premises
          .alternativeSetup .alternativeExactObservationSetup
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.alternativeSetup, .alternativeCalculation] premises
          .alternativeCalculation .alternativeExactObservationCalculation
            (by simp) (by rfl)
      exact atomClaim context .alternativeResult
        .alternativeExactObservationInterpretation (by rfl)
        (context.framework
          |>.probability_curves_describe_mutually_exclusive_exact_observations
            setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds alternativeRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.transformationProbability]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact transformationCertificate
  exact
    certifyRoute context .alternativeExactObservations
      alternativeRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem joint_limited_observation_route_is_semantically_realized
    (context : SemanticContext T)
    (transformationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .transformationProbability)
    (precisionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .precisionDefinitions)
    (generalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalInequality)
    (setup : context.framework.JointLimitedObservationSetup)
    (calculation :
      context.framework.JointObservationInterpretationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .jointLimitedObservation := by
  have setupClaim :=
    atomClaim context .jointSetup .jointLimitedObservationSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .jointCalculation
      .jointObservationInterpretationCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom jointRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateJointSetup, .supplyJointCalculation, .deriveJointResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateJointSetup
        .jointSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyJointCalculation
        .jointCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveJointResult
        [.generalResult, .jointSetup, .jointCalculation]
          .jointResult (by decide)
      intro premises
      have generalFromPremises := atomOfPremise context
        [.generalResult, .jointSetup, .jointCalculation] premises
          .generalResult .generalKennardInequality (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.generalResult, .jointSetup, .jointCalculation] premises
          .jointSetup .jointLimitedObservationSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.generalResult, .jointSetup, .jointCalculation] premises
          .jointCalculation .jointObservationInterpretationCalculation
            (by simp) (by rfl)
      exact atomClaim context .jointResult .jointObservationInterpretation
        (by rfl)
        (context.framework
          |>.limited_joint_observation_merges_error_with_statistical_uncertainty
            generalFromPremises setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds jointRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.generalInequality, .precisionDefinitions,
          .transformationProbability]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact generalCertificate
    · exact precisionCertificate
    · exact transformationCertificate
  exact
    certifyRoute context .jointLimitedObservation jointRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem simple_motion_and_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.SimpleMotionSetup)
    (calculation : context.framework.SimpleMotionCalculation)
    (scopeCalculation : context.framework.NoncommutativeScopeCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .simpleMotionAndScope := by
  have setupClaim :=
    atomClaim context .simpleSetup .simpleMotionSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .simpleCalculation .simpleMotionCalculation
      (by rfl) calculation
  have scopeCalculationClaim :=
    atomClaim context .scopeCalculation .noncommutativeScopeCalculation
      (by rfl) scopeCalculation
  have stepsSound :
      argument.StepsSound context.interpretAtom simpleRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSimpleSetup, .supplySimpleCalculation,
        .deriveSimpleResult, .supplyScopeCalculation, .deriveScopeResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSimpleSetup
        .simpleSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplySimpleCalculation
        .simpleCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveSimpleResult
        [.simpleSetup, .simpleCalculation]
          .simpleResult (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.simpleSetup, .simpleCalculation] premises .simpleSetup
          .simpleMotionSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.simpleSetup, .simpleCalculation] premises .simpleCalculation
          .simpleMotionCalculation (by simp) (by rfl)
      exact atomClaim context .simpleResult .simpleMotionScope
        (by rfl)
        (context.framework
          |>.simple_motion_classical_form_leaves_initial_dispersion_as_difference
            setupFromPremises calculationFromPremises)
    · exact certifyPremiseFreeStep context .supplyScopeCalculation
        .scopeCalculation
          (by decide) scopeCalculationClaim
    · apply certifyPremiseAwareStep context .deriveScopeResult
        [.scopeCalculation] .scopeResult (by decide)
      intro premises
      have calculationFromPremises := atomOfPremise context
        [.scopeCalculation] premises .scopeCalculation
          .noncommutativeScopeCalculation (by simp) (by rfl)
      exact atomClaim context .scopeResult .noncommutativeScopeResult
        (by rfl) (by
          intro motion changed
          exact
            context.framework
              |>.changed_noncommutative_equation_form_supports_additional_departures
                calculationFromPremises motion changed)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds simpleRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .simpleMotionAndScope simpleRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (transformationSetup :
      context.framework.TransformationProbabilitySetup)
    (transformationCalculation :
      context.framework.TransformationProbabilityCalculation)
    (precisionLocalSetup : context.framework.PrecisionLocalSetup)
    (gaussianLocalSetup : context.framework.GaussianMinimumLocalSetup)
    (gaussianCalculation : context.framework.GaussianMinimumCalculation)
    (positivityCalculation :
      context.framework.GeneralPositivityCalculation)
    (alternativeLocalSetup :
      context.framework.AlternativeExactObservationLocalSetup)
    (alternativeCalculation :
      context.framework.AlternativeExactObservationCalculation)
    (jointSetup : context.framework.JointLimitedObservationSetup)
    (jointCalculation :
      context.framework.JointObservationInterpretationCalculation)
    (simpleSetup : context.framework.SimpleMotionSetup)
    (simpleCalculation : context.framework.SimpleMotionCalculation)
    (scopeCalculation :
      context.framework.NoncommutativeScopeCalculation) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have transformation :=
    transformation_probability_route_is_semantically_realized
      context transformationSetup transformationCalculation
  have precision :=
    precision_definitions_route_is_semantically_realized
      context transformation precisionLocalSetup
  have gaussian :=
    gaussian_minimum_route_is_semantically_realized
      context transformation precision gaussianLocalSetup gaussianCalculation
  have general :=
    general_inequality_route_is_semantically_realized
      context transformation precision positivityCalculation
  have alternative :=
    alternative_exact_observations_route_is_semantically_realized
      context transformation alternativeLocalSetup alternativeCalculation
  have joint :=
    joint_limited_observation_route_is_semantically_realized
      context transformation precision general jointSetup jointCalculation
  have simple :=
    simple_motion_and_scope_route_is_semantically_realized
      context simpleSetup simpleCalculation scopeCalculation
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.transformationProbability, .precisionDefinitions, .gaussianMinimum,
      .generalInequality, .alternativeExactObservations,
      .jointLimitedObservation, .simpleMotionAndScope]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact transformation
  · exact precision
  · exact gaussian
  · exact general
  · exact alternative
  · exact joint
  · exact simple

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.Kennard1927
