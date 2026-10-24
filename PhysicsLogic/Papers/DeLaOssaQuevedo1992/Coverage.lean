import PhysicsLogic.Papers.DeLaOssaQuevedo1992
import PhysicsLogic.Papers.DeLaOssaQuevedo1992.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for de la Ossa-Quevedo 1992

Every source-map atom is interpreted by paper-local non-abelian sigma-model
semantics. Route certificates preserve the distinction between the local
parent-action construction, its one-loop applications, and the unresolved
global-equivalence problem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.DeLaOssaQuevedo1992

open PhysicsLogic.Logic

structure SemanticContext (T : DeLaOssaQuevedoTypes) where
  framework : DeLaOssaQuevedoFramework T

namespace SemanticContext

variable {T : DeLaOssaQuevedoTypes}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .abelianSetup => context.framework.AbelianReviewSetup
  | .abelianCalculation => context.framework.AbelianReviewCalculation
  | .abelianResult => context.framework.EstablishedAbelianReview
  | .nonAbelianLocalSetup =>
      context.framework.NonAbelianParentLocalSetup
  | .nonAbelianSetup => context.framework.NonAbelianParentSetup
  | .parentConstruction =>
      context.framework.NonAbelianParentConstruction
  | .parentPathIntegral =>
      context.framework.parentPathIntegralConstructedAt
        context.framework.nonAbelianParentAction
          context.framework.selectedGaugeField
            context.framework.selectedMultiplier
              context.framework.localNonAbelianRegime ∧
        context.framework.EquationThreeThreeCurvatureFormulaAt ∧
          context.framework.EquationThreeTwoMultiplierConstraintFormulaAt
  | .parentCalculation =>
      context.framework.NonAbelianParentCalculation
  | .originalRecovery =>
      context.framework.integratingOutMultiplierRecoversAt
        context.framework.selectedMultiplier
          context.framework.nonAbelianParentAction
            context.framework.originalAction
              context.framework.localNonAbelianRegime
  | .dualConstruction =>
      context.framework.integratingOutGaugeFieldsProducesAt
          context.framework.selectedGaugeField
            context.framework.nonAbelianParentAction
              context.framework.nonAbelianDualAction
                context.framework.localNonAbelianRegime ∧
        context.framework.dualActionFormulaCalculatedAt
          context.framework.nonAbelianDualAction context.framework.dualBackground
            context.framework.localNonAbelianRegime ∧
          context.framework.EquationThreeTenPredualActionFormulaAt
  | .nonAbelianResult =>
      context.framework.EstablishedNonAbelianParentDualReduction
  | .measureLocalSetup =>
      context.framework.MeasureAndDilatonLocalSetup
  | .measureSetup => context.framework.MeasureAndDilatonSetup
  | .determinantCalculation => context.framework.MeasureAndDilatonCalculation
  | .measureResult => context.framework.EstablishedMeasureAndDilaton
  | .exampleLocalSetup => context.framework.SONExampleLocalSetup
  | .exampleSetup => context.framework.SONExampleSetup
  | .exampleCalculation => context.framework.SONExampleCalculation
  | .exampleResult => context.framework.EstablishedSONExamples
  | .blackHoleLocalSetup =>
      context.framework.BlackHoleApplicationLocalSetup
  | .blackHoleSetup => context.framework.BlackHoleApplicationSetup
  | .blackHoleCalculation => context.framework.BlackHoleApplicationCalculation
  | .blackHoleResult => context.framework.EstablishedBlackHoleApplications
  | .globalLocalSetup =>
      context.framework.GlobalEquivalenceCaveatLocalSetup
  | .globalSetup => context.framework.GlobalEquivalenceCaveatSetup
  | .globalOpen => context.framework.GlobalOpenProblems
  | .orbifoldAssessment => context.framework.OrbifoldAssessment
  | .globalResult => context.framework.EstablishedGlobalEquivalenceCaveat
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

theorem abelian_review_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.AbelianReviewSetup)
    (calculation : context.framework.AbelianReviewCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .abelianReview := by
  have stepsSound :
      argument.StepsSound context.interpretAtom abelianRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateAbelianSetup, .calculateAbelianReduction, .deriveAbelianResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateAbelianSetup
        .abelianSetup .abelianSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .calculateAbelianReduction
        .abelianCalculation .abelianCalculation
          (by decide) (by rfl) calculation
    · apply certifyPremiseAwareAtomStep context .deriveAbelianResult
        [.abelianSetup, .abelianCalculation]
          .abelianResult .abelianResult (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .abelianSetup .abelianSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .abelianCalculation .abelianCalculation (by simp) (by rfl)
      exact context.framework
        |>.abelian_first_order_review_recovers_original_and_dual_actions
          selectedSetup selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds abelianRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .abelianReview abelianRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem nonabelian_parent_reduction_route_is_semantically_realized
    (context : SemanticContext T)
    (abelianCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .abelianReview)
    (localSetup : context.framework.NonAbelianParentLocalSetup)
    (construction : context.framework.NonAbelianParentConstruction)
    (calculation : context.framework.NonAbelianParentCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .nonAbelianParentReduction := by
  have stepsSound :
      argument.StepsSound context.interpretAtom nonAbelianRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateNonAbelianLocalSetup, .stateNonAbelianSetup,
        .supplyParentConstruction, .constructParentPathIntegral,
        .supplyParentCalculation, .recoverOriginal, .constructDual,
        .deriveNonAbelianResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .stateNonAbelianLocalSetup .nonAbelianLocalSetup
          .nonAbelianLocalSetup (by decide) (by rfl) localSetup
    · apply certifyPremiseAwareAtomStep context .stateNonAbelianSetup
        [.abelianResult, .nonAbelianLocalSetup]
          .nonAbelianSetup .nonAbelianSetup (by decide) (by rfl)
      intro premises
      have abelian := atomOfPremiseIn context premises
        .abelianResult .abelianResult (by simp) (by rfl)
      have selectedLocalSetup := atomOfPremiseIn context premises
        .nonAbelianLocalSetup .nonAbelianLocalSetup (by simp) (by rfl)
      exact context.framework
        |>.abelian_review_and_local_data_establish_nonabelian_parent_setup
          abelian selectedLocalSetup
    · exact certifyPremiseFreeAtomStep context .supplyParentConstruction
        .parentConstruction .parentConstruction
          (by decide) (by rfl) construction
    · apply certifyPremiseAwareAtomStep context
        .constructParentPathIntegral
        [.nonAbelianSetup, .parentConstruction]
          .parentPathIntegral .parentPathIntegral (by decide) (by rfl)
      intro premises
      have setup := atomOfPremiseIn context premises
        .nonAbelianSetup .nonAbelianSetup (by simp) (by rfl)
      have selectedConstruction := atomOfPremiseIn context premises
        .parentConstruction .parentConstruction (by simp) (by rfl)
      exact context.framework
        |>.parent_construction_applies_to_selected_nonabelian_setup
          setup selectedConstruction
    · exact certifyPremiseFreeAtomStep context .supplyParentCalculation
        .parentCalculation .parentCalculation
          (by decide) (by rfl) calculation
    · apply certifyPremiseAwareAtomStep context .recoverOriginal
        [.nonAbelianSetup, .parentPathIntegral, .parentCalculation]
          .originalRecovery .originalRecovery (by decide) (by rfl)
      intro premises
      have setup := atomOfPremiseIn context premises
        .nonAbelianSetup .nonAbelianSetup (by simp) (by rfl)
      have parent := atomOfPremiseIn context premises
        .parentPathIntegral .parentPathIntegral (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .parentCalculation .parentCalculation (by simp) (by rfl)
      exact context.framework
        |>.parent_calculation_recovers_original_action
          setup parent.1 selectedCalculation
    · apply certifyPremiseAwareAtomStep context .constructDual
        [.nonAbelianSetup, .parentPathIntegral, .parentCalculation]
          .dualConstruction .dualConstruction (by decide) (by rfl)
      intro premises
      have setup := atomOfPremiseIn context premises
        .nonAbelianSetup .nonAbelianSetup (by simp) (by rfl)
      have parent := atomOfPremiseIn context premises
        .parentPathIntegral .parentPathIntegral (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .parentCalculation .parentCalculation (by simp) (by rfl)
      exact context.framework
        |>.parent_calculation_constructs_dual_action
          setup parent.1 selectedCalculation
    · apply certifyPremiseAwareAtomStep context .deriveNonAbelianResult
        [.nonAbelianSetup, .parentPathIntegral, .originalRecovery,
          .dualConstruction]
          .nonAbelianResult .nonAbelianResult (by decide) (by rfl)
      intro premises
      have setup := atomOfPremiseIn context premises
        .nonAbelianSetup .nonAbelianSetup (by simp) (by rfl)
      have parent := atomOfPremiseIn context premises
        .parentPathIntegral .parentPathIntegral (by simp) (by rfl)
      have original := atomOfPremiseIn context premises
        .originalRecovery .originalRecovery (by simp) (by rfl)
      have dual := atomOfPremiseIn context premises
        .dualConstruction .dualConstruction (by simp) (by rfl)
      exact context.framework
        |>.selected_parent_outputs_establish_local_dual_reduction
          setup parent original dual
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds nonAbelianRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.abelianReview]
    intro routeId routeMem
    simp at routeMem
    exact routeMem ▸ abelianCertificate
  exact certifyRoute context .nonAbelianParentReduction nonAbelianRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem measure_and_dilaton_route_is_semantically_realized
    (context : SemanticContext T)
    (abelianCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .abelianReview)
    (parentCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .nonAbelianParentReduction)
    (localSetup : context.framework.MeasureAndDilatonLocalSetup)
    (calculation : context.framework.MeasureAndDilatonCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .measureAndDilaton := by
  have stepsSound :
      argument.StepsSound context.interpretAtom measureRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMeasureLocalSetup, .stateMeasureSetup,
        .calculateDeterminants, .deriveMeasureResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateMeasureLocalSetup
        .measureLocalSetup .measureLocalSetup
          (by decide) (by rfl) localSetup
    · apply certifyPremiseAwareAtomStep context .stateMeasureSetup
        [.nonAbelianResult, .measureLocalSetup]
          .measureSetup .measureSetup (by decide) (by rfl)
      intro premises
      have parent := atomOfPremiseIn context premises
        .nonAbelianResult .nonAbelianResult (by simp) (by rfl)
      have selectedLocalSetup := atomOfPremiseIn context premises
        .measureLocalSetup .measureLocalSetup (by simp) (by rfl)
      exact context.framework
        |>.parent_result_and_local_measure_data_establish_measure_setup
          parent selectedLocalSetup
    · exact certifyPremiseFreeAtomStep context .calculateDeterminants
        .determinantCalculation .determinantCalculation
          (by decide) (by rfl) calculation
    · apply certifyPremiseAwareAtomStep context .deriveMeasureResult
        [.measureSetup, .determinantCalculation]
          .measureResult .measureResult (by decide) (by rfl)
      intro premises
      have setup := atomOfPremiseIn context premises
        .measureSetup .measureSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .determinantCalculation .determinantCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.determinants_fix_dual_measure_and_leading_dilaton_shift
          setup selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds measureRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.nonAbelianParentReduction, .abelianReview]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact parentCertificate
    · exact abelianCertificate
  exact certifyRoute context .measureAndDilaton measureRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem son_examples_route_is_semantically_realized
    (context : SemanticContext T)
    (abelianCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .abelianReview)
    (parentCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .nonAbelianParentReduction)
    (localSetup : context.framework.SONExampleLocalSetup)
    (calculation : context.framework.SONExampleCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .soNExamples := by
  have stepsSound :
      argument.StepsSound context.interpretAtom exampleRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateExampleLocalSetup, .stateExampleSetup,
        .calculateExamples, .deriveExampleResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateExampleLocalSetup
        .exampleLocalSetup .exampleLocalSetup
          (by decide) (by rfl) localSetup
    · apply certifyPremiseAwareAtomStep context .stateExampleSetup
        [.nonAbelianResult, .exampleLocalSetup]
          .exampleSetup .exampleSetup (by decide) (by rfl)
      intro premises
      have parent := atomOfPremiseIn context premises
        .nonAbelianResult .nonAbelianResult (by simp) (by rfl)
      have selectedLocalSetup := atomOfPremiseIn context premises
        .exampleLocalSetup .exampleLocalSetup (by simp) (by rfl)
      exact context.framework
        |>.parent_result_and_local_example_data_establish_example_setup
          parent selectedLocalSetup
    · exact certifyPremiseFreeAtomStep context .calculateExamples
        .exampleCalculation .exampleCalculation
          (by decide) (by rfl) calculation
    · apply certifyPremiseAwareAtomStep context .deriveExampleResult
        [.exampleSetup, .exampleCalculation]
          .exampleResult .exampleResult (by decide) (by rfl)
      intro premises
      have setup := atomOfPremiseIn context premises
        .exampleSetup .exampleSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .exampleCalculation .exampleCalculation (by simp) (by rfl)
      exact context.framework
        |>.son_examples_recover_abelian_limit_and_allow_isometry_loss
          setup selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds exampleRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.nonAbelianParentReduction, .abelianReview]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact parentCertificate
    · exact abelianCertificate
  exact certifyRoute context .soNExamples exampleRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem black_hole_applications_route_is_semantically_realized
    (context : SemanticContext T)
    (abelianCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .abelianReview)
    (parentCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .nonAbelianParentReduction)
    (measureCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .measureAndDilaton)
    (localSetup : context.framework.BlackHoleApplicationLocalSetup)
    (calculation : context.framework.BlackHoleApplicationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .blackHoleApplications := by
  have stepsSound :
      argument.StepsSound context.interpretAtom blackHoleRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateBlackHoleLocalSetup, .stateBlackHoleSetup,
        .calculateBlackHoleDuals, .deriveBlackHoleResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .stateBlackHoleLocalSetup .blackHoleLocalSetup
          .blackHoleLocalSetup (by decide) (by rfl) localSetup
    · apply certifyPremiseAwareAtomStep context .stateBlackHoleSetup
        [.measureResult, .blackHoleLocalSetup]
          .blackHoleSetup .blackHoleSetup (by decide) (by rfl)
      intro premises
      have measure := atomOfPremiseIn context premises
        .measureResult .measureResult (by simp) (by rfl)
      have selectedLocalSetup := atomOfPremiseIn context premises
        .blackHoleLocalSetup .blackHoleLocalSetup (by simp) (by rfl)
      exact context.framework
        |>.measure_result_and_local_black_hole_data_establish_application_setup
          measure selectedLocalSetup
    · exact certifyPremiseFreeAtomStep context .calculateBlackHoleDuals
        .blackHoleCalculation .blackHoleCalculation
          (by decide) (by rfl) calculation
    · apply certifyPremiseAwareAtomStep context .deriveBlackHoleResult
        [.blackHoleSetup, .blackHoleCalculation]
          .blackHoleResult .blackHoleResult (by decide) (by rfl)
      intro premises
      have setup := atomOfPremiseIn context premises
        .blackHoleSetup .blackHoleSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .blackHoleCalculation .blackHoleCalculation (by simp) (by rfl)
      exact context.framework
        |>.black_hole_duals_are_leading_order_solutions_with_qualified_scope
          setup selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds blackHoleRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.measureAndDilaton, .nonAbelianParentReduction, .abelianReview]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact measureCertificate
    · exact parentCertificate
    · exact abelianCertificate
  exact certifyRoute context .blackHoleApplications blackHoleRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem global_equivalence_caveat_route_is_semantically_realized
    (context : SemanticContext T)
    (abelianCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .abelianReview)
    (parentCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .nonAbelianParentReduction)
    (localSetup : context.framework.GlobalEquivalenceCaveatLocalSetup)
    (unknownRange :
      ¬context.framework.multiplierRangeKnownAt
        context.framework.selectedMultiplier context.framework.globalRegime)
    (notEstablished :
      ¬context.framework.globalCFTEquivalenceEstablishedAt
        context.framework.originalDescription context.framework.dualDescription
          context.framework.globalRegime)
    (notNecessary :
      context.framework.equivalenceNotNecessaryAt
        context.framework.originalDescription context.framework.dualDescription
          context.framework.globalRegime)
    (orbifold :
      context.framework.orbifoldRelationClaimedAt
        context.framework.originalDescription context.framework.dualDescription
          context.framework.globalRegime)
    (unknownGroup :
      ¬context.framework.fullDualityGroupKnownAt
        context.framework.selectedIsometryGroup context.framework.globalRegime) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .globalEquivalenceCaveat := by
  have stepsSound :
      argument.StepsSound context.interpretAtom globalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateGlobalLocalSetup, .stateGlobalSetup,
        .recordGlobalOpenProblem, .assessOrbifoldRelation,
        .deriveGlobalResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateGlobalLocalSetup
        .globalLocalSetup .globalLocalSetup
          (by decide) (by rfl) localSetup
    · apply certifyPremiseAwareAtomStep context .stateGlobalSetup
        [.nonAbelianResult, .globalLocalSetup]
          .globalSetup .globalSetup (by decide) (by rfl)
      intro premises
      have parent := atomOfPremiseIn context premises
        .nonAbelianResult .nonAbelianResult (by simp) (by rfl)
      have selectedLocalSetup := atomOfPremiseIn context premises
        .globalLocalSetup .globalLocalSetup (by simp) (by rfl)
      exact context.framework
        |>.parent_result_and_local_global_data_establish_global_setup
          parent selectedLocalSetup
    · exact certifyPremiseFreeAtomStep context .recordGlobalOpenProblem
        .globalOpen .globalOpen (by decide) (by rfl)
          (context.framework
            |>.selected_open_inputs_establish_global_open_problems
              unknownRange notEstablished unknownGroup)
    · exact certifyPremiseFreeAtomStep context .assessOrbifoldRelation
        .orbifoldAssessment .orbifoldAssessment (by decide) (by rfl)
          (context.framework
            |>.selected_orbifold_inputs_establish_orbifold_assessment
              notNecessary orbifold)
    · apply certifyPremiseAwareAtomStep context .deriveGlobalResult
        [.globalSetup, .globalOpen, .orbifoldAssessment]
          .globalResult .globalResult (by decide) (by rfl)
      intro premises
      have setup := atomOfPremiseIn context premises
        .globalSetup .globalSetup (by simp) (by rfl)
      have openProblems := atomOfPremiseIn context premises
        .globalOpen .globalOpen (by simp) (by rfl)
      have assessment := atomOfPremiseIn context premises
        .orbifoldAssessment .orbifoldAssessment (by simp) (by rfl)
      exact context.framework
        |>.selected_global_outputs_establish_equivalence_caveat
          setup openProblems assessment
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds globalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.nonAbelianParentReduction, .abelianReview]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact parentCertificate
    · exact abelianCertificate
  exact certifyRoute context .globalEquivalenceCaveat globalRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem complete_paper_route_is_semantically_realized
    (context : SemanticContext T)
    (abelianCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .abelianReview)
    (parentCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .nonAbelianParentReduction)
    (measureCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .measureAndDilaton)
    (exampleCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .soNExamples)
    (blackHoleCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .blackHoleApplications)
    (globalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .globalEquivalenceCaveat) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completePaper := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom [.assembleCompletePaper]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareAtomStep context .assembleCompletePaper
      [.abelianResult, .nonAbelianResult, .measureResult, .exampleResult,
        .blackHoleResult, .globalResult]
      .completePaperResult .completePaperResult
        (by decide) (by rfl)
    intro premises
    have abelian := atomOfPremiseIn context premises
      .abelianResult .abelianResult (by simp) (by rfl)
    have parent := atomOfPremiseIn context premises
      .nonAbelianResult .nonAbelianResult (by simp) (by rfl)
    have measure := atomOfPremiseIn context premises
      .measureResult .measureResult (by simp) (by rfl)
    have examples := atomOfPremiseIn context premises
      .exampleResult .exampleResult (by simp) (by rfl)
    have blackHoles := atomOfPremiseIn context premises
      .blackHoleResult .blackHoleResult (by simp) (by rfl)
    have global := atomOfPremiseIn context premises
      .globalResult .globalResult (by simp) (by rfl)
    exact context.framework.paper_conclusions_from_distinct_routes
      abelian parent measure examples blackHoles global
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.abelianReview, .nonAbelianParentReduction, .measureAndDilaton,
        .soNExamples, .blackHoleApplications, .globalEquivalenceCaveat]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact abelianCertificate
    · exact parentCertificate
    · exact measureCertificate
    · exact exampleCertificate
    · exact blackHoleCertificate
    · exact globalCertificate
  exact certifyRoute context .completePaper completeRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (abelianSetup : context.framework.AbelianReviewSetup)
    (abelianCalculation : context.framework.AbelianReviewCalculation)
    (nonAbelianLocalSetup :
      context.framework.NonAbelianParentLocalSetup)
    (parentConstruction : context.framework.NonAbelianParentConstruction)
    (parentCalculation : context.framework.NonAbelianParentCalculation)
    (measureLocalSetup : context.framework.MeasureAndDilatonLocalSetup)
    (measureCalculation : context.framework.MeasureAndDilatonCalculation)
    (exampleLocalSetup : context.framework.SONExampleLocalSetup)
    (exampleCalculation : context.framework.SONExampleCalculation)
    (blackHoleLocalSetup :
      context.framework.BlackHoleApplicationLocalSetup)
    (blackHoleCalculation :
      context.framework.BlackHoleApplicationCalculation)
    (globalLocalSetup :
      context.framework.GlobalEquivalenceCaveatLocalSetup)
    (unknownRange :
      ¬context.framework.multiplierRangeKnownAt
        context.framework.selectedMultiplier context.framework.globalRegime)
    (notEstablished :
      ¬context.framework.globalCFTEquivalenceEstablishedAt
        context.framework.originalDescription context.framework.dualDescription
          context.framework.globalRegime)
    (notNecessary :
      context.framework.equivalenceNotNecessaryAt
        context.framework.originalDescription context.framework.dualDescription
          context.framework.globalRegime)
    (orbifold :
      context.framework.orbifoldRelationClaimedAt
        context.framework.originalDescription context.framework.dualDescription
          context.framework.globalRegime)
    (unknownGroup :
      ¬context.framework.fullDualityGroupKnownAt
        context.framework.selectedIsometryGroup context.framework.globalRegime) :
    forall routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have abelianCertificate :=
    abelian_review_route_is_semantically_realized
      context abelianSetup abelianCalculation
  have parentCertificate :=
    nonabelian_parent_reduction_route_is_semantically_realized
      context abelianCertificate nonAbelianLocalSetup
        parentConstruction parentCalculation
  have measureCertificate :=
    measure_and_dilaton_route_is_semantically_realized
      context abelianCertificate parentCertificate
        measureLocalSetup measureCalculation
  have exampleCertificate :=
    son_examples_route_is_semantically_realized
      context abelianCertificate parentCertificate
        exampleLocalSetup exampleCalculation
  have blackHoleCertificate :=
    black_hole_applications_route_is_semantically_realized
      context abelianCertificate parentCertificate measureCertificate
        blackHoleLocalSetup blackHoleCalculation
  have globalCertificate :=
    global_equivalence_caveat_route_is_semantically_realized
      context abelianCertificate parentCertificate globalLocalSetup
        unknownRange notEstablished notNecessary orbifold unknownGroup
  have completeCertificate :=
    complete_paper_route_is_semantically_realized
      context abelianCertificate parentCertificate measureCertificate
        exampleCertificate blackHoleCertificate globalCertificate
  intro routeId
  cases routeId with
  | abelianReview => exact abelianCertificate
  | nonAbelianParentReduction => exact parentCertificate
  | measureAndDilaton => exact measureCertificate
  | soNExamples => exact exampleCertificate
  | blackHoleApplications => exact blackHoleCertificate
  | globalEquivalenceCaveat => exact globalCertificate
  | completePaper => exact completeCertificate

end SemanticContext

end PhysicsLogic.Papers.DeLaOssaQuevedo1992
