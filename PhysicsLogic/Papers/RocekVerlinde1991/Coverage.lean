import PhysicsLogic.Papers.RocekVerlinde1991
import PhysicsLogic.Papers.RocekVerlinde1991.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Rocek-Verlinde 1991

Every source-map atom is interpreted by paper-local sigma-model semantics.
Route certificates establish dependency availability only; every dependent
setup, calculation output, explanation, and synthesis step reconstructs its
semantics from the exact declared premise map.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.RocekVerlinde1991

open PhysicsLogic.Logic

structure SemanticContext (T : RocekVerlindeTypes) where
  framework : RocekVerlindeFramework T

namespace SemanticContext

variable {T : RocekVerlindeTypes}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .bosonicSetup => context.framework.BosonicDualReductionSetup
  | .bosonicCalculation =>
      context.framework.BosonicDualReductionCalculation
  | .parentConstruction =>
      context.framework.parentActionGaugesIsometryAt
        context.framework.parentAction context.framework.selectedIsometry
          context.framework.originalAction context.framework.bosonicRegime
  | .originalReduction =>
      context.framework.integratingOutMultiplierRecoversAt
        context.framework.selectedMultiplier context.framework.parentAction
          context.framework.originalAction context.framework.bosonicRegime
  | .dualReduction =>
      context.framework.integratingOutGaugeFieldProducesAt
          context.framework.selectedGaugeField context.framework.parentAction
            context.framework.dualAction context.framework.bosonicRegime ∧
        context.framework.dualBackgroundRulesCalculatedAt
          context.framework.originalBackground context.framework.dualBackground
            context.framework.dualAction context.framework.bosonicRegime
  | .bosonicResult => context.framework.EstablishedBosonicDualReduction
  | .oneLoopLocalSetup => context.framework.OneLoopCorrectionLocalSetup
  | .oneLoopSetup => context.framework.OneLoopCorrectionSetup
  | .jacobianCalculation => context.framework.OneLoopCorrectionCalculation
  | .oneLoopResult => context.framework.EstablishedOneLoopCorrection
  | .globalLocalSetup => context.framework.CompactGlobalLocalSetup
  | .globalSetup => context.framework.CompactGlobalSetup
  | .holonomyCalculation => context.framework.CompactGlobalCalculation
  | .globalEquivalence =>
      context.framework.parentPathIntegralEquivalentToOriginalAt
        context.framework.parentAction context.framework.originalAction
          context.framework.compactGlobalRegime
  | .globalResult => context.framework.EstablishedCompactGlobalCompletion
  | .quotientLocalSetup => context.framework.QuotientConstructionLocalSetup
  | .quotientSetup => context.framework.QuotientConstructionSetup
  | .quotientCalculation => context.framework.QuotientConstructionCalculation
  | .quotientExplanationMechanism =>
      context.framework.SharedQuotientExplanationMechanism
  | .quotientResult => context.framework.EstablishedQuotientConstruction
  | .quotientExplanationTransfer =>
      context.framework.SelectedQuotientExplanationTransfer
  | .modeLocalSetup => context.framework.ModeAndSingularityLocalSetup
  | .modeSetup => context.framework.ModeAndSingularitySetup
  | .modeCalculation => context.framework.ModeAndSingularityCalculation
  | .modeResult =>
      context.framework.EstablishedModeAndSingularityInterpretation
  | .n2Setup => context.framework.N2DualitySetup
  | .n2Calculation => context.framework.N2DualityCalculation
  | .n2Result => context.framework.EstablishedN2Duality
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

theorem bosonic_dual_reduction_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.BosonicDualReductionSetup)
    (calculation : context.framework.BosonicDualReductionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .bosonicDualReduction := by
  have stepsSound :
      argument.StepsSound context.interpretAtom bosonicRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateBosonicSetup, .supplyBosonicCalculation,
        .buildParentAction, .recoverOriginal, .produceDual,
        .deriveBosonicResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateBosonicSetup
        .bosonicSetup .bosonicSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplyBosonicCalculation
        .bosonicCalculation .bosonicCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .buildParentAction
        [.bosonicSetup] .parentConstruction .parentConstruction
          (by decide) (by rfl) fun premises => by
            rcases atomOfPremise context premises .bosonicSetup
                .bosonicSetup (by simp) (by rfl) with
              ⟨_, _, _, _, _, _, _, parent, _, _⟩
            exact parent
    · exact certifyPremiseAwareStep context .recoverOriginal
        [.bosonicSetup, .bosonicCalculation]
        .originalReduction .originalReduction
          (by decide) (by rfl) fun premises =>
            (atomOfPremise context premises .bosonicCalculation
              .bosonicCalculation (by simp) (by rfl))
              (atomOfPremise context premises .bosonicSetup
                .bosonicSetup (by simp) (by rfl))
              |>.1
    · exact certifyPremiseAwareStep context .produceDual
        [.bosonicSetup, .bosonicCalculation]
        .dualReduction .dualReduction
          (by decide) (by rfl) fun premises =>
            let outputs :=
              (atomOfPremise context premises .bosonicCalculation
                .bosonicCalculation (by simp) (by rfl))
                (atomOfPremise context premises .bosonicSetup
                  .bosonicSetup (by simp) (by rfl))
            ⟨outputs.2.1, outputs.2.2⟩
    · exact certifyPremiseAwareStep context .deriveBosonicResult
        [.bosonicSetup, .originalReduction, .dualReduction]
        .bosonicResult .bosonicResult
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.bosonic_setup_and_reductions_yield_established_dual_reduction
                (atomOfPremise context premises .bosonicSetup
                  .bosonicSetup (by simp) (by rfl))
                (atomOfPremise context premises .originalReduction
                  .originalReduction (by simp) (by rfl))
                (atomOfPremise context premises .dualReduction
                  .dualReduction (by simp) (by rfl))
  exact
    certifyIndependentRoute context .bosonicDualReduction bosonicRoute
      (by rfl) (by rfl) stepsSound (by rfl) (by rfl) (by rfl)

theorem one_loop_correction_route_is_semantically_realized
    (context : SemanticContext T)
    (bosonicCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .bosonicDualReduction)
    (localSetup : context.framework.OneLoopCorrectionLocalSetup)
    (calculation : context.framework.OneLoopCorrectionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .oneLoopCorrection := by
  have stepsSound :
      argument.StepsSound context.interpretAtom oneLoopRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateOneLoopLocalSetup, .deriveOneLoopSetup,
        .calculateJacobian, .deriveOneLoopResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateOneLoopLocalSetup
        .oneLoopLocalSetup .oneLoopLocalSetup
          (by decide) (by rfl) localSetup
    · exact certifyPremiseAwareStep context .deriveOneLoopSetup
        [.bosonicResult, .oneLoopLocalSetup]
        .oneLoopSetup .oneLoopSetup
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.bosonic_result_and_one_loop_local_setup_yield_one_loop_setup
                (atomOfPremise context premises .bosonicResult
                  .bosonicResult (by simp) (by rfl))
                (atomOfPremise context premises .oneLoopLocalSetup
                  .oneLoopLocalSetup (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .calculateJacobian
        .jacobianCalculation .jacobianCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveOneLoopResult
        [.oneLoopSetup, .jacobianCalculation]
        .oneLoopResult .oneLoopResult
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.gauge_jacobian_requires_dilaton_shift_for_one_loop_conformality
                (atomOfPremise context premises .oneLoopSetup
                  .oneLoopSetup (by simp) (by rfl))
                (atomOfPremise context premises .jacobianCalculation
                  .jacobianCalculation (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds oneLoopRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.bosonicDualReduction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact bosonicCertificate
  exact
    certifyRoute context .oneLoopCorrection oneLoopRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem compact_global_equivalence_route_is_semantically_realized
    (context : SemanticContext T)
    (bosonicCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .bosonicDualReduction)
    (localSetup : context.framework.CompactGlobalLocalSetup)
    (calculation : context.framework.CompactGlobalCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .compactGlobalEquivalence := by
  have stepsSound :
      argument.StepsSound context.interpretAtom globalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateGlobalLocalSetup, .deriveGlobalSetup,
        .calculateHolonomyRemoval, .establishGlobalEquivalence,
        .deriveGlobalResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateGlobalLocalSetup
        .globalLocalSetup .globalLocalSetup
          (by decide) (by rfl) localSetup
    · exact certifyPremiseAwareStep context .deriveGlobalSetup
        [.bosonicResult, .globalLocalSetup]
        .globalSetup .globalSetup
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.bosonic_result_and_compact_local_setup_yield_compact_setup
                (atomOfPremise context premises .bosonicResult
                  .bosonicResult (by simp) (by rfl))
                (atomOfPremise context premises .globalLocalSetup
                  .globalLocalSetup (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .calculateHolonomyRemoval
        .holonomyCalculation .holonomyCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .establishGlobalEquivalence
        [.globalSetup, .holonomyCalculation]
        .globalEquivalence .globalEquivalence
          (by decide) (by rfl) fun premises =>
            ((atomOfPremise context premises .holonomyCalculation
              .holonomyCalculation (by simp) (by rfl))
              (atomOfPremise context premises .globalSetup
                .globalSetup (by simp) (by rfl))).2.2
    · exact certifyPremiseAwareStep context .deriveGlobalResult
        [.globalSetup, .holonomyCalculation, .globalEquivalence]
        .globalResult .globalResult
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.compact_setup_calculation_and_equivalence_yield_completion
                (atomOfPremise context premises .globalSetup
                  .globalSetup (by simp) (by rfl))
                (atomOfPremise context premises .holonomyCalculation
                  .holonomyCalculation (by simp) (by rfl))
                (atomOfPremise context premises .globalEquivalence
                  .globalEquivalence (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds globalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.bosonicDualReduction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact bosonicCertificate
  exact
    certifyRoute context .compactGlobalEquivalence globalRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem quotient_construction_route_is_semantically_realized
    (context : SemanticContext T)
    (bosonicCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .bosonicDualReduction)
    (globalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .compactGlobalEquivalence)
    (localSetup : context.framework.QuotientConstructionLocalSetup)
    (calculation : context.framework.QuotientConstructionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .quotientConstruction := by
  have stepsSound :
      argument.StepsSound context.interpretAtom quotientRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateQuotientLocalSetup, .deriveQuotientSetup,
        .calculateQuotients, .deriveQuotientResult,
        .deriveQuotientExplanationMechanism,
        .deriveQuotientExplanationTransfer]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateQuotientLocalSetup
        .quotientLocalSetup .quotientLocalSetup
          (by decide) (by rfl) localSetup
    · exact certifyPremiseAwareStep context .deriveQuotientSetup
        [.globalResult, .quotientLocalSetup]
        .quotientSetup .quotientSetup
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.global_result_and_quotient_local_setup_yield_quotient_setup
                (atomOfPremise context premises .globalResult
                  .globalResult (by simp) (by rfl))
                (atomOfPremise context premises .quotientLocalSetup
                  .quotientLocalSetup (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .calculateQuotients
        .quotientCalculation .quotientCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveQuotientResult
        [.quotientSetup, .quotientCalculation]
        .quotientResult .quotientResult
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.vector_and_axial_quotients_realize_dual_cft_descriptions
                (atomOfPremise context premises .quotientSetup
                  .quotientSetup (by simp) (by rfl))
                (atomOfPremise context premises .quotientCalculation
                  .quotientCalculation (by simp) (by rfl))
    · exact certifyPremiseAwareStep context
        .deriveQuotientExplanationMechanism
        [.quotientResult] .quotientExplanationMechanism
          .quotientExplanationMechanism
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.established_quotient_construction_supplies_shared_explanation_mechanism
                  (atomOfPremise context premises .quotientResult
                    .quotientResult (by simp) (by rfl))
    · exact certifyPremiseAwareStep context
        .deriveQuotientExplanationTransfer
        [.quotientExplanationMechanism, .quotientResult]
          .quotientExplanationTransfer
          .quotientExplanationTransfer
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.quotient_result_and_mechanism_realize_explanation_transfer
                  (atomOfPremise context premises .quotientResult
                    .quotientResult (by simp) (by rfl))
                  (atomOfPremise context premises
                    .quotientExplanationMechanism
                      .quotientExplanationMechanism
                        (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds quotientRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.compactGlobalEquivalence, .bosonicDualReduction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact globalCertificate
    · exact bosonicCertificate
  exact
    certifyRoute context .quotientConstruction quotientRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem mode_and_singularity_route_is_semantically_realized
    (context : SemanticContext T)
    (bosonicCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .bosonicDualReduction)
    (globalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .compactGlobalEquivalence)
    (quotientCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .quotientConstruction)
    (localSetup : context.framework.ModeAndSingularityLocalSetup)
    (calculation : context.framework.ModeAndSingularityCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .modeAndSingularity := by
  have stepsSound :
      argument.StepsSound context.interpretAtom modeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateModeLocalSetup, .deriveModeSetup,
        .calculateModeMap, .deriveModeResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateModeLocalSetup
        .modeLocalSetup .modeLocalSetup
          (by decide) (by rfl) localSetup
    · exact certifyPremiseAwareStep context .deriveModeSetup
        [.quotientResult, .modeLocalSetup]
        .modeSetup .modeSetup
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.quotient_result_and_mode_local_setup_yield_mode_setup
                (atomOfPremise context premises .quotientResult
                  .quotientResult (by simp) (by rfl))
                (atomOfPremise context premises .modeLocalSetup
                  .modeLocalSetup (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .calculateModeMap
        .modeCalculation .modeCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveModeResult
        [.modeSetup, .modeCalculation]
        .modeResult .modeResult
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.fixed_points_and_modes_receive_dual_singularity_and_winding_meaning
                (atomOfPremise context premises .modeSetup
                  .modeSetup (by simp) (by rfl))
                (atomOfPremise context premises .modeCalculation
                  .modeCalculation (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds modeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.quotientConstruction, .compactGlobalEquivalence,
        .bosonicDualReduction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact quotientCertificate
    · exact globalCertificate
    · exact bosonicCertificate
  exact
    certifyRoute context .modeAndSingularity modeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem n2_duality_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.N2DualitySetup)
    (calculation : context.framework.N2DualityCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .n2Duality := by
  have stepsSound :
      argument.StepsSound context.interpretAtom n2Route.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateN2Setup, .calculateN2Dual, .deriveN2Result]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateN2Setup
        .n2Setup .n2Setup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .calculateN2Dual
        .n2Calculation .n2Calculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveN2Result
        [.n2Setup, .n2Calculation]
        .n2Result .n2Result
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.n2_multiplier_and_gauge_eliminations_give_legendre_dual_models
                (atomOfPremise context premises .n2Setup
                  .n2Setup (by simp) (by rfl))
                (atomOfPremise context premises .n2Calculation
                  .n2Calculation (by simp) (by rfl))
  exact
    certifyIndependentRoute context .n2Duality n2Route
      (by rfl) (by rfl) stepsSound (by rfl) (by rfl) (by rfl)

theorem complete_paper_route_is_semantically_realized
    (context : SemanticContext T)
    (bosonicCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .bosonicDualReduction)
    (oneLoopCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .oneLoopCorrection)
    (globalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .compactGlobalEquivalence)
    (quotientCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .quotientConstruction)
    (modeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .modeAndSingularity)
    (n2Certificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .n2Duality) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completePaper := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom [.assembleCompletePaper]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    exact certifyPremiseAwareStep context .assembleCompletePaper
      [.bosonicResult, .oneLoopResult, .globalResult, .quotientResult,
        .quotientExplanationTransfer, .modeResult, .n2Result]
      .completePaperResult .completePaperResult
        (by decide) (by rfl) fun premises =>
          context.framework.paper_conclusions_from_distinct_routes
            (atomOfPremise context premises .bosonicResult
              .bosonicResult (by simp) (by rfl))
            (atomOfPremise context premises .oneLoopResult
              .oneLoopResult (by simp) (by rfl))
            (atomOfPremise context premises .globalResult
              .globalResult (by simp) (by rfl))
            (atomOfPremise context premises .quotientResult
              .quotientResult (by simp) (by rfl))
            (atomOfPremise context premises .quotientExplanationTransfer
              .quotientExplanationTransfer (by simp) (by rfl))
            (atomOfPremise context premises .modeResult
              .modeResult (by simp) (by rfl))
            (atomOfPremise context premises .n2Result
              .n2Result (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.bosonicDualReduction, .oneLoopCorrection, .compactGlobalEquivalence,
        .quotientConstruction, .modeAndSingularity, .n2Duality]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact bosonicCertificate
    · exact oneLoopCertificate
    · exact globalCertificate
    · exact quotientCertificate
    · exact modeCertificate
    · exact n2Certificate
  exact
    certifyRoute context .completePaper completeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (bosonicSetup : context.framework.BosonicDualReductionSetup)
    (bosonicCalculation : context.framework.BosonicDualReductionCalculation)
    (oneLoopLocalSetup : context.framework.OneLoopCorrectionLocalSetup)
    (oneLoopCalculation : context.framework.OneLoopCorrectionCalculation)
    (globalLocalSetup : context.framework.CompactGlobalLocalSetup)
    (globalCalculation : context.framework.CompactGlobalCalculation)
    (quotientLocalSetup : context.framework.QuotientConstructionLocalSetup)
    (quotientCalculation : context.framework.QuotientConstructionCalculation)
    (modeLocalSetup : context.framework.ModeAndSingularityLocalSetup)
    (modeCalculation : context.framework.ModeAndSingularityCalculation)
    (n2Setup : context.framework.N2DualitySetup)
    (n2Calculation : context.framework.N2DualityCalculation) :
    forall routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have bosonic :=
    bosonic_dual_reduction_route_is_semantically_realized
      context bosonicSetup bosonicCalculation
  have oneLoop :=
    one_loop_correction_route_is_semantically_realized
      context bosonic oneLoopLocalSetup oneLoopCalculation
  have global :=
    compact_global_equivalence_route_is_semantically_realized
      context bosonic globalLocalSetup globalCalculation
  have quotient :=
    quotient_construction_route_is_semantically_realized
      context bosonic global quotientLocalSetup quotientCalculation
  have mode :=
    mode_and_singularity_route_is_semantically_realized
      context bosonic global quotient modeLocalSetup modeCalculation
  have n2 :=
    n2_duality_route_is_semantically_realized
      context n2Setup n2Calculation
  have complete :=
    complete_paper_route_is_semantically_realized
      context bosonic oneLoop global quotient mode n2
  intro routeId
  cases routeId with
  | bosonicDualReduction => exact bosonic
  | oneLoopCorrection => exact oneLoop
  | compactGlobalEquivalence => exact global
  | quotientConstruction => exact quotient
  | modeAndSingularity => exact mode
  | n2Duality => exact n2
  | completePaper => exact complete

end SemanticContext

end PhysicsLogic.Papers.RocekVerlinde1991
