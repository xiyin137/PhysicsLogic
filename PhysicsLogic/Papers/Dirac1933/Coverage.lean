import PhysicsLogic.Papers.Dirac1933
import PhysicsLogic.Papers.Dirac1933.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Dirac 1933

Every source atom is interpreted by a paper-local proposition, and every
declared route is certified by a substantive theorem from the primary paper
module.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Dirac1933

open PhysicsLogic.Logic

structure SemanticContext (T : DiracTypes) where
  framework : Framework T

namespace SemanticContext

variable {T : DiracTypes}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .contactSetup => context.framework.ContactTransformationSetup
  | .contactCalculation => context.framework.ContactTransformationCalculation
  | .contactAnalogyBridge => context.framework.ContactAnalogyBridge
  | .contactAnalogy =>
      context.framework.EstablishedContactTransformationAnalogy
  | .actionPhaseSetup => context.framework.ActionPhaseSetup
  | .actionPhaseCalculation => context.framework.ActionPhaseCalculation
  | .actionPhaseCorrespondence =>
      context.framework.EstablishedActionPhaseCorrespondence
  | .compositionSetup => context.framework.TransformationCompositionSetup
  | .compositionCalculation =>
      context.framework.TransformationCompositionCalculation
  | .transformationComposition =>
      context.framework.EstablishedTransformationComposition
  | .finiteSmallClassicalSetup =>
      context.framework.FiniteSmallPlanckSetup
  | .finiteSmallStationaryCalculation =>
      context.framework.FiniteSmallStationaryPhaseCalculation
  | .finiteSmallApproximationBridge =>
      context.framework.FiniteSmallApproximationBridge
  | .finiteSmallClassicalApproximation =>
      context.framework.EstablishedFiniteSmallPlanckApproximation
  | .classicalLimitSetup => context.framework.ClassicalLimitSetup
  | .stationaryPhaseCalculation =>
      context.framework.StationaryPhaseCalculation
  | .stationaryActionBridge => context.framework.StationaryActionBridge
  | .classicalActionLimit => context.framework.EstablishedClassicalActionLimit
  | .fieldSetup => context.framework.FieldGeneralizationSetup
  | .fieldCalculation => context.framework.FieldCompositionCalculation
  | .fieldGeneralization => context.framework.EstablishedFieldGeneralization
  | .probabilitySetup => context.framework.ProbabilityInterpretationSetup
  | .probabilityCalculation => context.framework.ProbabilityWeightCalculation
  | .probabilityBridge => context.framework.ProbabilityInterpretationBridge
  | .probabilityInterpretations =>
      context.framework.EstablishedProbabilityInterpretations
  | .completeResult => context.framework.CompleteResult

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

theorem contact_transformation_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.ContactTransformationSetup)
    (calculation : context.framework.ContactTransformationCalculation)
    (bridge : context.framework.ContactAnalogyBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .contactTransformation := by
  have setupClaim := atomClaim context .contactSetup .contactSetup (by rfl) setup
  have calculationClaim := atomClaim context .contactCalculation
    .contactCalculation (by rfl) calculation
  have bridgeClaim := atomClaim context .contactBridge
    .contactAnalogyBridge (by rfl) bridge
  have stepsSound :
      argument.StepsSound context.interpretAtom contactRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateContactSetup, .supplyContactCalculation,
        .supplyContactBridge, .deriveContactAnalogy]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateContactSetup .contactSetup
        (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyContactCalculation
        .contactCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .supplyContactBridge
        .contactBridge (by decide) bridgeClaim
    · apply certifyPremiseAwareStep context .deriveContactAnalogy
        [.contactSetup, .contactCalculation, .contactBridge] .contactResult
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.contactSetup, .contactCalculation, .contactBridge]
        premises .contactSetup .contactSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.contactSetup, .contactCalculation, .contactBridge]
        premises .contactCalculation .contactCalculation
          (by simp) (by rfl)
      have bridgeFromPremises := atomOfPremise context
        [.contactSetup, .contactCalculation, .contactBridge]
        premises .contactBridge .contactAnalogyBridge
          (by simp) (by rfl)
      exact atomClaim context .contactResult .contactAnalogy
        (by rfl)
        (context.framework
          |>.ordered_mixed_representation_establishes_contact_analogy
            setupFromPremises calculationFromPremises
              bridgeFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds contactRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .contactTransformation contactRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem action_phase_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds actionRoute))
    (setup : context.framework.ActionPhaseSetup)
    (calculation : context.framework.ActionPhaseCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .actionPhase := by
  have setupClaim := atomClaim context .actionSetup .actionPhaseSetup
    (by rfl) setup
  have calculationClaim := atomClaim context .actionCalculation
    .actionPhaseCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom actionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateActionSetup, .supplyActionCalculation, .deriveActionPhase]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateActionSetup
        .actionSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyActionCalculation
        .actionCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveActionPhase
        [.contactResult, .actionSetup, .actionCalculation] .actionResult
          (by decide)
      intro premises
      have contactFromPremises := atomOfPremise context
        [.contactResult, .actionSetup, .actionCalculation]
        premises .contactResult .contactAnalogy (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.contactResult, .actionSetup, .actionCalculation]
        premises .actionSetup .actionPhaseSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.contactResult, .actionSetup, .actionCalculation]
        premises .actionCalculation .actionPhaseCalculation
          (by simp) (by rfl)
      exact atomClaim context .actionResult .actionPhaseCorrespondence
        (by rfl)
        (context.framework
          |>.endpoint_contact_transformation_establishes_action_phase
            contactFromPremises setupFromPremises
              calculationFromPremises)
  exact certifyRoute context .actionPhase actionRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem transformation_composition_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds compositionRoute))
    (setup : context.framework.TransformationCompositionSetup)
    (calculation : context.framework.TransformationCompositionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .transformationComposition := by
  have setupClaim := atomClaim context .compositionSetup .compositionSetup
    (by rfl) setup
  have calculationClaim := atomClaim context .compositionCalculation
    .compositionCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom compositionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCompositionSetup, .supplyCompositionCalculation,
        .deriveComposition]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateCompositionSetup
        .compositionSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyCompositionCalculation
        .compositionCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveComposition
        [.actionResult, .compositionSetup, .compositionCalculation]
          .compositionResult
          (by decide)
      intro premises
      have actionFromPremises := atomOfPremise context
        [.actionResult, .compositionSetup, .compositionCalculation]
        premises .actionResult .actionPhaseCorrespondence
          (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.actionResult, .compositionSetup, .compositionCalculation]
        premises .compositionSetup .compositionSetup
          (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.actionResult, .compositionSetup, .compositionCalculation]
        premises .compositionCalculation .compositionCalculation
          (by simp) (by rfl)
      exact atomClaim context .compositionResult
        .transformationComposition (by rfl)
        (context.framework
          |>.intermediate_configuration_integration_establishes_composition
            actionFromPremises setupFromPremises
              calculationFromPremises)
  exact certifyRoute context .transformationComposition compositionRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem finite_small_classical_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds finiteSmallClassicalRoute))
    (setup : context.framework.FiniteSmallPlanckSetup)
    (calculation : context.framework.FiniteSmallStationaryPhaseCalculation)
    (bridge : context.framework.FiniteSmallApproximationBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteSmallClassicalApproximation := by
  have setupClaim := atomClaim context .finiteSmallClassicalSetup
    .finiteSmallClassicalSetup
    (by rfl) setup
  have calculationClaim := atomClaim context .finiteSmallClassicalCalculation
    .finiteSmallStationaryCalculation (by rfl) calculation
  have bridgeClaim := atomClaim context .finiteSmallClassicalBridge
    .finiteSmallApproximationBridge (by rfl) bridge
  have stepsSound :
      argument.StepsSound
        context.interpretAtom finiteSmallClassicalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFiniteSmallClassicalSetup,
        .supplyFiniteSmallClassicalCalculation,
        .supplyFiniteSmallClassicalBridge,
        .deriveFiniteSmallClassicalResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context
        .stateFiniteSmallClassicalSetup .finiteSmallClassicalSetup
          (by decide) setupClaim
    · exact certifyPremiseFreeStep context
        .supplyFiniteSmallClassicalCalculation
          .finiteSmallClassicalCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context
        .supplyFiniteSmallClassicalBridge .finiteSmallClassicalBridge
          (by decide) bridgeClaim
    · apply certifyPremiseAwareStep context
        .deriveFiniteSmallClassicalResult
        [.compositionResult, .finiteSmallClassicalSetup,
          .finiteSmallClassicalCalculation, .finiteSmallClassicalBridge]
          .finiteSmallClassicalResult (by decide)
      intro premises
      have compositionFromPremises := atomOfPremise context
        [.compositionResult, .finiteSmallClassicalSetup,
          .finiteSmallClassicalCalculation, .finiteSmallClassicalBridge]
        premises .compositionResult .transformationComposition
          (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.compositionResult, .finiteSmallClassicalSetup,
          .finiteSmallClassicalCalculation, .finiteSmallClassicalBridge]
        premises .finiteSmallClassicalSetup .finiteSmallClassicalSetup
          (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.compositionResult, .finiteSmallClassicalSetup,
          .finiteSmallClassicalCalculation, .finiteSmallClassicalBridge]
        premises .finiteSmallClassicalCalculation
          .finiteSmallStationaryCalculation (by simp) (by rfl)
      have bridgeFromPremises := atomOfPremise context
        [.compositionResult, .finiteSmallClassicalSetup,
          .finiteSmallClassicalCalculation, .finiteSmallClassicalBridge]
        premises .finiteSmallClassicalBridge .finiteSmallApproximationBridge
          (by simp) (by rfl)
      exact atomClaim context .finiteSmallClassicalResult
        .finiteSmallClassicalApproximation (by rfl)
        (context.framework
          |>.finite_small_planck_stationary_phase_selects_approximate_stationary_configurations
            compositionFromPremises setupFromPremises
              calculationFromPremises bridgeFromPremises)
  exact certifyRoute context .finiteSmallClassicalApproximation
    finiteSmallClassicalRoute (by rfl) dependencies stepsSound
      (by decide) (by decide) (by decide)

theorem classical_limit_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds classicalRoute))
    (setup : context.framework.ClassicalLimitSetup)
    (calculation : context.framework.StationaryPhaseCalculation)
    (bridge : context.framework.StationaryActionBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .classicalLimit := by
  have setupClaim := atomClaim context .classicalSetup .classicalLimitSetup
    (by rfl) setup
  have calculationClaim := atomClaim context .stationaryCalculation
    .stationaryPhaseCalculation (by rfl) calculation
  have bridgeClaim := atomClaim context .stationaryBridge
    .stationaryActionBridge (by rfl) bridge
  have stepsSound :
      argument.StepsSound context.interpretAtom classicalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateClassicalSetup, .supplyStationaryCalculation,
        .supplyStationaryBridge, .deriveClassicalLimit]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateClassicalSetup
        .classicalSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyStationaryCalculation
        .stationaryCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .supplyStationaryBridge
        .stationaryBridge (by decide) bridgeClaim
    · apply certifyPremiseAwareStep context .deriveClassicalLimit
        [.compositionResult, .classicalSetup, .stationaryCalculation,
          .stationaryBridge]
          .classicalResult (by decide)
      intro premises
      have compositionFromPremises := atomOfPremise context
        [.compositionResult, .classicalSetup, .stationaryCalculation,
          .stationaryBridge]
        premises .compositionResult .transformationComposition
          (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.compositionResult, .classicalSetup, .stationaryCalculation,
          .stationaryBridge]
        premises .classicalSetup .classicalLimitSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.compositionResult, .classicalSetup, .stationaryCalculation,
          .stationaryBridge]
        premises .stationaryCalculation .stationaryPhaseCalculation
          (by simp) (by rfl)
      have bridgeFromPremises := atomOfPremise context
        [.compositionResult, .classicalSetup, .stationaryCalculation,
          .stationaryBridge]
        premises .stationaryBridge .stationaryActionBridge
          (by simp) (by rfl)
      exact atomClaim context .classicalResult .classicalActionLimit
        (by rfl)
        (context.framework
          |>.stationary_phase_recovers_classical_action_principle
            compositionFromPremises setupFromPremises
              calculationFromPremises bridgeFromPremises)
  exact certifyRoute context .classicalLimit classicalRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem field_generalization_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.FieldGeneralizationSetup)
    (calculation : context.framework.FieldCompositionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .fieldGeneralization := by
  have setupClaim := atomClaim context .fieldSetup .fieldSetup (by rfl) setup
  have calculationClaim := atomClaim context .fieldCalculation
    .fieldCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom fieldRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFieldSetup, .supplyFieldCalculation,
        .deriveFieldGeneralization]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateFieldSetup .fieldSetup
        (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyFieldCalculation
        .fieldCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveFieldGeneralization
        [.fieldSetup, .fieldCalculation] .fieldResult (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.fieldSetup, .fieldCalculation] premises .fieldSetup .fieldSetup
          (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.fieldSetup, .fieldCalculation] premises .fieldCalculation
          .fieldCalculation (by simp) (by rfl)
      exact atomClaim context .fieldResult .fieldGeneralization
        (by rfl)
        (context.framework
          |>.boundary_data_and_region_split_establish_field_composition
            setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds fieldRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .fieldGeneralization fieldRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem probability_interpretation_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds probabilityRoute))
    (setup : context.framework.ProbabilityInterpretationSetup)
    (calculation : context.framework.ProbabilityWeightCalculation)
    (bridge : context.framework.ProbabilityInterpretationBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .probabilityInterpretation := by
  have setupClaim := atomClaim context .probabilitySetup .probabilitySetup
    (by rfl) setup
  have calculationClaim := atomClaim context .probabilityCalculation
    .probabilityCalculation (by rfl) calculation
  have bridgeClaim := atomClaim context .probabilityBridge .probabilityBridge
    (by rfl) bridge
  have stepsSound :
      argument.StepsSound context.interpretAtom probabilityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateProbabilitySetup, .supplyProbabilityCalculation,
        .supplyProbabilityBridge, .deriveProbabilityInterpretations]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateProbabilitySetup
        .probabilitySetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyProbabilityCalculation
        .probabilityCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .supplyProbabilityBridge
        .probabilityBridge (by decide) bridgeClaim
    · apply certifyPremiseAwareStep context
        .deriveProbabilityInterpretations
        [.contactResult, .fieldResult, .probabilitySetup,
          .probabilityCalculation, .probabilityBridge]
          .probabilityResult (by decide)
      intro premises
      have contactFromPremises := atomOfPremise context
        [.contactResult, .fieldResult, .probabilitySetup,
          .probabilityCalculation, .probabilityBridge]
        premises .contactResult .contactAnalogy (by simp) (by rfl)
      have fieldFromPremises := atomOfPremise context
        [.contactResult, .fieldResult, .probabilitySetup,
          .probabilityCalculation, .probabilityBridge]
        premises .fieldResult .fieldGeneralization (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.contactResult, .fieldResult, .probabilitySetup,
          .probabilityCalculation, .probabilityBridge]
        premises .probabilitySetup .probabilitySetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.contactResult, .fieldResult, .probabilitySetup,
          .probabilityCalculation, .probabilityBridge]
        premises .probabilityCalculation .probabilityCalculation
          (by simp) (by rfl)
      have bridgeFromPremises := atomOfPremise context
        [.contactResult, .fieldResult, .probabilitySetup,
          .probabilityCalculation, .probabilityBridge]
        premises .probabilityBridge .probabilityBridge
          (by simp) (by rfl)
      exact atomClaim context .probabilityResult .probabilityInterpretations
        (by rfl)
        (context.framework
          |>.modulus_square_supports_both_probability_readings
            contactFromPremises fieldFromPremises setupFromPremises
              calculationFromPremises bridgeFromPremises)
  exact certifyRoute context .probabilityInterpretation probabilityRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem complete_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute)) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom [.combineCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareStep context .combineCompleteResult
      [.contactResult, .actionResult, .compositionResult,
        .finiteSmallClassicalResult, .classicalResult, .fieldResult,
        .probabilityResult]
      .completeResult (by decide)
    intro premises
    have contactFromPremises := atomOfPremise context
      [.contactResult, .actionResult, .compositionResult,
        .finiteSmallClassicalResult, .classicalResult, .fieldResult,
        .probabilityResult]
      premises .contactResult .contactAnalogy (by simp) (by rfl)
    have actionFromPremises := atomOfPremise context
      [.contactResult, .actionResult, .compositionResult,
        .finiteSmallClassicalResult, .classicalResult, .fieldResult,
        .probabilityResult]
      premises .actionResult .actionPhaseCorrespondence (by simp) (by rfl)
    have compositionFromPremises := atomOfPremise context
      [.contactResult, .actionResult, .compositionResult,
        .finiteSmallClassicalResult, .classicalResult, .fieldResult,
        .probabilityResult]
      premises .compositionResult .transformationComposition
        (by simp) (by rfl)
    have finiteSmallFromPremises := atomOfPremise context
      [.contactResult, .actionResult, .compositionResult,
        .finiteSmallClassicalResult, .classicalResult, .fieldResult,
        .probabilityResult]
      premises .finiteSmallClassicalResult
        .finiteSmallClassicalApproximation (by simp) (by rfl)
    have classicalFromPremises := atomOfPremise context
      [.contactResult, .actionResult, .compositionResult,
        .finiteSmallClassicalResult, .classicalResult, .fieldResult,
        .probabilityResult]
      premises .classicalResult .classicalActionLimit (by simp) (by rfl)
    have fieldFromPremises := atomOfPremise context
      [.contactResult, .actionResult, .compositionResult,
        .finiteSmallClassicalResult, .classicalResult, .fieldResult,
        .probabilityResult]
      premises .fieldResult .fieldGeneralization (by simp) (by rfl)
    have probabilityFromPremises := atomOfPremise context
      [.contactResult, .actionResult, .compositionResult,
        .finiteSmallClassicalResult, .classicalResult, .fieldResult,
        .probabilityResult]
      premises .probabilityResult .probabilityInterpretations
        (by simp) (by rfl)
    exact atomClaim context .completeResult .completeResult (by rfl)
      (context.framework.complete_dirac_1933_logic
        contactFromPremises actionFromPremises compositionFromPremises
          finiteSmallFromPremises classicalFromPremises fieldFromPremises
            probabilityFromPremises)
  exact certifyRoute context .completeAssessment completeRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (contactSetup : context.framework.ContactTransformationSetup)
    (contactCalculation : context.framework.ContactTransformationCalculation)
    (contactBridge : context.framework.ContactAnalogyBridge)
    (actionSetup : context.framework.ActionPhaseSetup)
    (actionCalculation : context.framework.ActionPhaseCalculation)
    (compositionSetup : context.framework.TransformationCompositionSetup)
    (compositionCalculation :
      context.framework.TransformationCompositionCalculation)
    (finiteSmallSetup : context.framework.FiniteSmallPlanckSetup)
    (finiteSmallCalculation :
      context.framework.FiniteSmallStationaryPhaseCalculation)
    (finiteSmallBridge : context.framework.FiniteSmallApproximationBridge)
    (classicalSetup : context.framework.ClassicalLimitSetup)
    (stationaryCalculation : context.framework.StationaryPhaseCalculation)
    (stationaryBridge : context.framework.StationaryActionBridge)
    (fieldSetup : context.framework.FieldGeneralizationSetup)
    (fieldCalculation : context.framework.FieldCompositionCalculation)
    (probabilitySetup : context.framework.ProbabilityInterpretationSetup)
    (probabilityCalculation : context.framework.ProbabilityWeightCalculation)
    (probabilityBridge : context.framework.ProbabilityInterpretationBridge) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have contactCertificate :=
    contact_transformation_route_is_semantically_realized context
      contactSetup contactCalculation contactBridge
  have actionDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds actionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.contactTransformation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact contactCertificate
  have actionCertificate :=
    action_phase_route_is_semantically_realized context actionDependencies
      actionSetup actionCalculation
  have compositionDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds compositionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.actionPhase, .contactTransformation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact actionCertificate
    · exact contactCertificate
  have compositionCertificate :=
    transformation_composition_route_is_semantically_realized context
      compositionDependencies compositionSetup compositionCalculation
  have finiteDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds finiteSmallClassicalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.transformationComposition, .actionPhase, .contactTransformation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact compositionCertificate
    · exact actionCertificate
    · exact contactCertificate
  have finiteSmallCertificate :=
    finite_small_classical_route_is_semantically_realized context
      finiteDependencies finiteSmallSetup finiteSmallCalculation
        finiteSmallBridge
  have classicalDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds classicalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.transformationComposition, .actionPhase, .contactTransformation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact compositionCertificate
    · exact actionCertificate
    · exact contactCertificate
  have classicalCertificate :=
    classical_limit_route_is_semantically_realized context
      classicalDependencies classicalSetup stationaryCalculation
        stationaryBridge
  have fieldCertificate :=
    field_generalization_route_is_semantically_realized context
      fieldSetup fieldCalculation
  have probabilityDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds probabilityRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.contactTransformation, .fieldGeneralization]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact contactCertificate
    · exact fieldCertificate
  have probabilityCertificate :=
    probability_interpretation_route_is_semantically_realized context
      probabilityDependencies probabilitySetup probabilityCalculation
        probabilityBridge
  have completeDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.contactTransformation, .actionPhase, .transformationComposition,
        .finiteSmallClassicalApproximation, .classicalLimit,
        .fieldGeneralization, .probabilityInterpretation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact contactCertificate
    · exact actionCertificate
    · exact compositionCertificate
    · exact finiteSmallCertificate
    · exact classicalCertificate
    · exact fieldCertificate
    · exact probabilityCertificate
  have completeCertificate :=
    complete_assessment_route_is_semantically_realized context
      completeDependencies
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.contactTransformation, .actionPhase, .transformationComposition,
      .finiteSmallClassicalApproximation, .classicalLimit,
      .fieldGeneralization, .probabilityInterpretation, .completeAssessment]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact contactCertificate
  · exact actionCertificate
  · exact compositionCertificate
  · exact finiteSmallCertificate
  · exact classicalCertificate
  · exact fieldCertificate
  · exact probabilityCertificate
  · exact completeCertificate

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (contactSetup : context.framework.ContactTransformationSetup)
    (contactCalculation : context.framework.ContactTransformationCalculation)
    (contactBridge : context.framework.ContactAnalogyBridge)
    (actionSetup : context.framework.ActionPhaseSetup)
    (actionCalculation : context.framework.ActionPhaseCalculation)
    (compositionSetup : context.framework.TransformationCompositionSetup)
    (compositionCalculation :
      context.framework.TransformationCompositionCalculation)
    (finiteSmallSetup : context.framework.FiniteSmallPlanckSetup)
    (finiteSmallCalculation :
      context.framework.FiniteSmallStationaryPhaseCalculation)
    (finiteSmallBridge : context.framework.FiniteSmallApproximationBridge)
    (classicalSetup : context.framework.ClassicalLimitSetup)
    (stationaryCalculation : context.framework.StationaryPhaseCalculation)
    (stationaryBridge : context.framework.StationaryActionBridge)
    (fieldSetup : context.framework.FieldGeneralizationSetup)
    (fieldCalculation : context.framework.FieldCompositionCalculation)
    (probabilitySetup : context.framework.ProbabilityInterpretationSetup)
    (probabilityCalculation : context.framework.ProbabilityWeightCalculation)
    (probabilityBridge : context.framework.ProbabilityInterpretationBridge) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds :=
  all_routes_are_semantically_realizable context contactSetup
    contactCalculation contactBridge actionSetup actionCalculation
      compositionSetup compositionCalculation finiteSmallSetup
        finiteSmallCalculation finiteSmallBridge classicalSetup
          stationaryCalculation stationaryBridge fieldSetup fieldCalculation
            probabilitySetup probabilityCalculation probabilityBridge

end SemanticContext

end PhysicsLogic.Papers.Dirac1933
