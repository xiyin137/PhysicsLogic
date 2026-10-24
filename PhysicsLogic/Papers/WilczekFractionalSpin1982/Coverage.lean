import PhysicsLogic.Papers.WilczekFractionalSpin1982
import PhysicsLogic.Papers.WilczekFractionalSpin1982.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Wilczek 1982

Every source-map atom receives proposition-valued paper-local semantics and
every named route has a checked realization from explicit setup,
calculation, interpretation, and scope hypotheses.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.WilczekFractionalSpin1982

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : WilczekTypes) where
  framework : FractionalSpinFramework T

namespace SemanticContext

variable {T : WilczekTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .oneAnyonSetup =>
      context.framework.OneAnyonSetup
  | .oneAnyonGaugeCalculation =>
      context.framework.OneAnyonGaugeCalculation
  | .shiftedOneAnyonAngularMomentum =>
      context.framework.OneAnyonAngularMomentumResult
  | .twoAnyonLocalSetup =>
      context.framework.TwoAnyonLocalSetup
  | .twoAnyonExchangeSetup =>
      context.framework.TwoAnyonExchangeSetup
  | .twoAnyonPhaseCalculation =>
      context.framework.TwoAnyonPhaseCalculation
  | .twoAnyonExchangePhase =>
      context.framework.TwoAnyonExchangePhaseResult
  | .intermediateStatisticsParameter =>
      context.framework.IntermediateStatisticsParameter
  | .fractionalClassificationBridge =>
      context.framework.FractionalStatisticsBridge
  | .fractionalExchangeStatistics =>
      context.framework.exchangePhaseHasFractionalStatistics
        context.framework.twoAnyonState context.framework.exchangePhase
          context.framework.weakElectrostaticRegime
  | .continuousChargeFluxCompositeFamily =>
      context.framework.SourceChargeFluxInterpolationFamily
  | .spinStatisticsLocalSetup =>
      context.framework.GeneralizedSpinStatisticsLocalSetup
  | .spinStatisticsSetup =>
      context.framework.GeneralizedSpinStatisticsSetup
  | .spinStatisticsCalculation =>
      context.framework.GeneralizedSpinStatisticsCalculation
  | .generalizedSpinStatistics =>
      context.framework.anyonSpin =
          context.framework.intrinsicSpin +
            context.framework.anomalousAngularMomentum ∧
        context.framework.interchangePhaseEqualsTwoPiSpinPhase
          context.framework.twoAnyonState context.framework.exchangePhase
            context.framework.anyonSpin ∧
        context.framework.generalizedSpinStatisticsConnection
          context.framework.chargedFluxComposite
            context.framework.twoAnyonState context.framework.anyonSpin
  | .relativeMotionLocalData =>
      context.framework.RelativeMotionLocalData
  | .relativeMotionAssessment =>
      context.framework.RelativeMotionAssessment
  | .centrifugalBarrier =>
      context.framework.relativeAngularMomentumFormula
          context.framework.twoAnyonState
            context.framework.anomalousAngularMomentum
              context.framework.relativeAngularMomentum ∧
        context.framework.relativeAngularMomentum =
          2 * (context.framework.relativeModeNumber : Real) +
            2 * context.framework.anomalousAngularMomentum ∧
        context.framework.nonzeroAnomalousMomentumProducesCentrifugalBarrier
          context.framework.twoAnyonState
            context.framework.anomalousAngularMomentum
  | .harmonicWellLocalSetup =>
      context.framework.HarmonicWellLocalSetup
  | .harmonicWellSetup =>
      context.framework.HarmonicWellSetup
  | .harmonicSpectrumCalculation =>
      context.framework.HarmonicWellSpectrumCalculation
  | .noncompositeTwoAnyonSpectrum =>
      context.framework.relativeOscillatorSpectrumUsesShiftedAngularMomenta
          context.framework.harmonicWellHamiltonian
            context.framework.relativeSpectrum
              context.framework.oscillatorSpacing
                context.framework.anomalousAngularMomentum ∧
        context.framework.totalSpectrumReadFromSeparatedSpectra
          context.framework.centerOfMassSpectrum
            context.framework.relativeSpectrum
              context.framework.twoAnyonSpectrum ∧
        context.framework.centerOfMassGroundEnergy =
          context.framework.oscillatorSpacing ∧
        context.framework.energyOccursInSpectrum
          context.framework.centerOfMassGroundEnergy
            context.framework.centerOfMassSpectrum ∧
        context.framework.relativeLowerBranchGroundEnergy =
          (1 + 2 * context.framework.anomalousAngularMomentum) *
            context.framework.oscillatorSpacing ∧
        context.framework.energyOccursInSpectrum
          context.framework.relativeLowerBranchGroundEnergy
            context.framework.relativeSpectrum ∧
        context.framework.relativeUpperBranchGroundEnergy =
          (3 - 2 * context.framework.anomalousAngularMomentum) *
            context.framework.oscillatorSpacing ∧
        context.framework.energyOccursInSpectrum
          context.framework.relativeUpperBranchGroundEnergy
            context.framework.relativeSpectrum ∧
        ¬context.framework.twoAnyonLevelsSimplyGeneratedFromOneAnyonLevels
          context.framework.oneAnyonSpectrum
            context.framework.twoAnyonSpectrum
  | .windingPathSetup =>
      context.framework.WindingPathSetup
  | .windingPathCalculation =>
      context.framework.WindingPathCalculation
  | .topologicalWindingPhase =>
      context.framework.pathAmplitudePhaseProportionalToWindingNumber
          context.framework.twoAnyonState context.framework.fullWindingPath
            context.framework.fullWindingPhase ∧
        context.framework.windingPhaseCanBeViewedAsTopologicalInteraction
          context.framework.twoAnyonState
            context.framework.fullWindingPath ∧
        context.framework.windingPhaseCanBeIncorporatedIntoStates
          context.framework.twoAnyonState
            context.framework.fullWindingPath ∧
        context.framework.extendedNonPeriodicStatesRequired
          context.framework.twoAnyonState
  | .manyAnyonLocalSetup =>
      context.framework.ManyAnyonLocalSetup
  | .manyAnyonSetup =>
      context.framework.ManyAnyonScopeSetup
  | .manyAnyonConfigurationAssessment =>
      context.framework.ManyAnyonConfigurationAssessment
  | .unresolvedManyAnyonProblem =>
      context.framework.wavefunctionDefinedOnUniversalCover
          context.framework.manyAnyonState
            context.framework.universalCoveringSpace
              context.framework.threeAnyonConfigurationSpace ∧
        context.framework.universalCoverAwkwardToParametrize
          context.framework.universalCoveringSpace ∧
        ¬context.framework.paperProvidesCompleteManyAnyonSolution
          context.framework.anyonSystem ∧
        context.framework.manyAnyonStatisticalMechanicsRemainsOpen
          context.framework.anyonSystem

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

theorem one_anyon_angular_momentum_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.OneAnyonSetup)
    (calculation : context.framework.OneAnyonGaugeCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .oneAnyonAngularMomentum := by
  apply certifyIndependentRoute context .oneAnyonAngularMomentum
    oneAnyonRoute (by rfl) (by rfl)
  · change argument.StepsSound context.interpretAtom
      [.stateOneAnyonSetup, .supplyOneAnyonCalculation,
        .deriveOneAnyonResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateOneAnyonSetup
        .oneSetup .oneAnyonSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplyOneAnyonCalculation
        .oneCalculation .oneAnyonGaugeCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveOneAnyonResult
        [.oneSetup, .oneCalculation] .oneResult
          .shiftedOneAnyonAngularMomentum
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.singular_gauge_boundary_condition_shifts_one_anyon_angular_momentum
                  (atomOfPremise context premises .oneSetup
                    .oneAnyonSetup (by simp) (by rfl))
                  (atomOfPremise context premises .oneCalculation
                    .oneAnyonGaugeCalculation (by simp) (by rfl))
  · rfl
  · rfl
  · rfl

theorem two_anyon_exchange_route_is_semantically_realized
    (context : SemanticContext T)
    (oneAnyonCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .oneAnyonAngularMomentum)
    (localSetup : context.framework.TwoAnyonLocalSetup)
    (calculation : context.framework.TwoAnyonPhaseCalculation)
    (intermediate : context.framework.IntermediateStatisticsParameter)
    (classification : context.framework.FractionalStatisticsBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .twoAnyonExchange := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds twoAnyonRoute) := by
    rw [show routedArgument.routeDependencyIds twoAnyonRoute =
      [.oneAnyonAngularMomentum] by native_decide]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact oneAnyonCertificate
  apply certifyRoute context .twoAnyonExchange
    twoAnyonRoute (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.stateTwoAnyonLocalSetup, .deriveTwoAnyonSetup,
        .supplyTwoAnyonCalculation, .deriveExchangePhase,
        .stateIntermediateParameter, .stateClassificationBridge,
        .deriveFractionalStatistics, .retainContinuousChargeFluxFamily]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .stateTwoAnyonLocalSetup .twoLocalSetup .twoAnyonLocalSetup
          (by decide) (by rfl) localSetup
    · exact certifyPremiseAwareStep context .deriveTwoAnyonSetup
        [.oneResult, .twoLocalSetup] .twoSetup .twoAnyonExchangeSetup
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.one_anyon_result_and_two_anyon_local_setup_yield_two_anyon_setup
                (atomOfPremise context premises .oneResult
                  .shiftedOneAnyonAngularMomentum (by simp) (by rfl))
                (atomOfPremise context premises .twoLocalSetup
                  .twoAnyonLocalSetup (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .supplyTwoAnyonCalculation
        .twoCalculation .twoAnyonPhaseCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveExchangePhase
        [.twoSetup, .twoCalculation] .exchangePhase
          .twoAnyonExchangePhase (by decide) (by rfl) fun premises =>
            context.framework
              |>.two_anyon_boundary_conditions_identify_exchange_phase
                (atomOfPremise context premises .twoSetup
                  .twoAnyonExchangeSetup (by simp) (by rfl))
                (atomOfPremise context premises .twoCalculation
                  .twoAnyonPhaseCalculation (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context
        .stateIntermediateParameter .intermediateParameter
          .intermediateStatisticsParameter (by decide) (by rfl) intermediate
    · exact certifyPremiseFreeAtomStep context .stateClassificationBridge
        .classificationBridge .fractionalClassificationBridge
          (by decide) (by rfl) classification
    · exact certifyPremiseAwareStep context .deriveFractionalStatistics
        [.exchangePhase, .intermediateParameter, .classificationBridge]
          .fractionalStatistics .fractionalExchangeStatistics
            (by decide) (by rfl) fun premises =>
              (context.framework
                |>.intermediate_charge_flux_parameter_yields_fractional_statistics
                  (atomOfPremise context premises .exchangePhase
                    .twoAnyonExchangePhase (by simp) (by rfl))
                  (atomOfPremise context premises .intermediateParameter
                    .intermediateStatisticsParameter (by simp) (by rfl))
                  (atomOfPremise context premises .classificationBridge
                    .fractionalClassificationBridge (by simp) (by rfl))
              ).2.2.2.2.1
    · exact certifyPremiseAwareStep context
        .retainContinuousChargeFluxFamily
          [.exchangePhase, .intermediateParameter, .classificationBridge]
            .continuousFamily .continuousChargeFluxCompositeFamily
              (by decide) (by rfl) fun premises =>
                context.framework
                  |>.fractional_statistics_result_retains_physical_charge_flux_family
                    (context.framework
                      |>.intermediate_charge_flux_parameter_yields_fractional_statistics
                        (atomOfPremise context premises .exchangePhase
                          .twoAnyonExchangePhase (by simp) (by rfl))
                        (atomOfPremise context premises .intermediateParameter
                          .intermediateStatisticsParameter (by simp) (by rfl))
                        (atomOfPremise context premises .classificationBridge
                          .fractionalClassificationBridge (by simp) (by rfl)))
  · rfl
  · rfl
  · rfl

theorem generalized_spin_statistics_route_is_semantically_realized
    (context : SemanticContext T)
    (oneAnyonCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .oneAnyonAngularMomentum)
    (exchangeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .twoAnyonExchange)
    (localSetup :
      context.framework.GeneralizedSpinStatisticsLocalSetup)
    (calculation :
      context.framework.GeneralizedSpinStatisticsCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .generalizedSpinStatistics := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds spinStatisticsRoute) := by
    rw [show routedArgument.routeDependencyIds spinStatisticsRoute =
      [.twoAnyonExchange, .oneAnyonAngularMomentum] by native_decide]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact exchangeCertificate
    · exact oneAnyonCertificate
  apply certifyRoute context .generalizedSpinStatistics
    spinStatisticsRoute (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.stateSpinLocalSetup, .deriveSpinSetup,
        .supplySpinCalculation, .deriveSpinResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateSpinLocalSetup
        .spinLocalSetup .spinStatisticsLocalSetup
          (by decide) (by rfl) localSetup
    · exact certifyPremiseAwareStep context .deriveSpinSetup
        [.exchangePhase, .spinLocalSetup] .spinSetup .spinStatisticsSetup
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.exchange_phase_and_spin_local_setup_yield_spin_setup
                (atomOfPremise context premises .exchangePhase
                  .twoAnyonExchangePhase (by simp) (by rfl))
                (atomOfPremise context premises .spinLocalSetup
                  .spinStatisticsLocalSetup (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .supplySpinCalculation
        .spinCalculation .spinStatisticsCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveSpinResult
        [.spinSetup, .spinCalculation] .spinResult
          .generalizedSpinStatistics (by decide) (by rfl) fun premises =>
            context.framework
              |>.generalized_spin_statistics_matches_exchange_phase
                (atomOfPremise context premises .spinSetup
                  .spinStatisticsSetup (by simp) (by rfl))
                (atomOfPremise context premises .spinCalculation
                  .spinStatisticsCalculation (by simp) (by rfl))
  · rfl
  · rfl
  · rfl

theorem relative_motion_route_is_semantically_realized
    (context : SemanticContext T)
    (oneAnyonCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .oneAnyonAngularMomentum)
    (exchangeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .twoAnyonExchange)
    (nonzero : context.framework.anomalousAngularMomentum ≠ 0)
    (assessment : context.framework.RelativeMotionAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .relativeMotion := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds relativeMotionRoute) := by
    rw [show routedArgument.routeDependencyIds relativeMotionRoute =
      [.twoAnyonExchange, .oneAnyonAngularMomentum] by native_decide]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact exchangeCertificate
    · exact oneAnyonCertificate
  apply certifyRoute context .relativeMotion
    relativeMotionRoute (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.stateRelativeLocalData, .supplyRelativeAssessment,
        .deriveRelativeResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateRelativeLocalData
        .relativeLocalData .relativeMotionLocalData
          (by decide) (by rfl) nonzero
    · exact certifyPremiseFreeAtomStep context .supplyRelativeAssessment
        .relativeAssessment .relativeMotionAssessment
          (by decide) (by rfl) assessment
    · exact certifyPremiseAwareStep context .deriveRelativeResult
        [.exchangePhase, .relativeLocalData, .relativeAssessment]
          .relativeResult .centrifugalBarrier
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.shifted_relative_angular_momentum_produces_centrifugal_barrier
                  (atomOfPremise context premises .exchangePhase
                    .twoAnyonExchangePhase (by simp) (by rfl))
                  (atomOfPremise context premises .relativeLocalData
                    .relativeMotionLocalData (by simp) (by rfl))
                  (atomOfPremise context premises .relativeAssessment
                    .relativeMotionAssessment (by simp) (by rfl))
  · rfl
  · rfl
  · rfl

theorem harmonic_well_route_is_semantically_realized
    (context : SemanticContext T)
    (oneAnyonCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .oneAnyonAngularMomentum)
    (exchangeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .twoAnyonExchange)
    (localSetup : context.framework.HarmonicWellLocalSetup)
    (intermediate : context.framework.IntermediateStatisticsParameter)
    (calculation : context.framework.HarmonicWellSpectrumCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .harmonicWell := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds harmonicWellRoute) := by
    rw [show routedArgument.routeDependencyIds harmonicWellRoute =
      [.twoAnyonExchange, .oneAnyonAngularMomentum] by native_decide]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact exchangeCertificate
    · exact oneAnyonCertificate
  apply certifyRoute context .harmonicWell
    harmonicWellRoute (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.stateHarmonicLocalSetup, .deriveHarmonicSetup,
        .stateHarmonicIntermediateParameter, .supplyHarmonicCalculation,
        .deriveHarmonicResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .stateHarmonicLocalSetup .harmonicLocalSetup
          .harmonicWellLocalSetup (by decide) (by rfl) localSetup
    · exact certifyPremiseAwareStep context .deriveHarmonicSetup
        [.exchangePhase, .harmonicLocalSetup]
          .harmonicSetup .harmonicWellSetup
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.exchange_phase_and_harmonic_local_setup_yield_harmonic_setup
                  (atomOfPremise context premises .exchangePhase
                    .twoAnyonExchangePhase (by simp) (by rfl))
                  (atomOfPremise context premises .harmonicLocalSetup
                    .harmonicWellLocalSetup (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context
        .stateHarmonicIntermediateParameter
          .harmonicIntermediateParameter .intermediateStatisticsParameter
            (by decide) (by rfl) intermediate
    · exact certifyPremiseFreeAtomStep context
        .supplyHarmonicCalculation .harmonicCalculation
          .harmonicSpectrumCalculation (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveHarmonicResult
        [.harmonicSetup, .harmonicIntermediateParameter,
          .harmonicCalculation] .harmonicResult
            .noncompositeTwoAnyonSpectrum
              (by decide) (by rfl) fun premises =>
                context.framework
                  |>.harmonic_well_two_anyon_levels_are_not_simple_one_anyon_combinations
                    (atomOfPremise context premises .harmonicSetup
                      .harmonicWellSetup (by simp) (by rfl))
                    (atomOfPremise context premises
                      .harmonicIntermediateParameter
                        .intermediateStatisticsParameter
                          (by simp) (by rfl))
                    (atomOfPremise context premises .harmonicCalculation
                      .harmonicSpectrumCalculation
                        (by simp) (by rfl))
  · rfl
  · rfl
  · rfl

theorem winding_paths_route_is_semantically_realized
    (context : SemanticContext T)
    (oneAnyonCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .oneAnyonAngularMomentum)
    (exchangeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .twoAnyonExchange)
    (calculation : context.framework.WindingPathCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .windingPaths := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds windingPathsRoute) := by
    rw [show routedArgument.routeDependencyIds windingPathsRoute =
      [.twoAnyonExchange, .oneAnyonAngularMomentum] by native_decide]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact exchangeCertificate
    · exact oneAnyonCertificate
  apply certifyRoute context .windingPaths
    windingPathsRoute (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.deriveWindingSetup, .supplyWindingCalculation,
        .deriveWindingResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseAwareStep context .deriveWindingSetup
        [.exchangePhase] .windingSetup .windingPathSetup
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.exchange_phase_yields_winding_path_setup
                (atomOfPremise context premises .exchangePhase
                  .twoAnyonExchangePhase (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .supplyWindingCalculation
        .windingCalculation .windingPathCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveWindingResult
        [.windingSetup, .windingCalculation] .windingResult
          .topologicalWindingPhase (by decide) (by rfl) fun premises =>
            context.framework
              |>.winding_number_controls_two_anyon_path_phase
                (atomOfPremise context premises .windingSetup
                  .windingPathSetup (by simp) (by rfl))
                (atomOfPremise context premises .windingCalculation
                  .windingPathCalculation (by simp) (by rfl))
  · rfl
  · rfl
  · rfl

theorem many_anyon_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (oneAnyonCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .oneAnyonAngularMomentum)
    (exchangeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .twoAnyonExchange)
    (localSetup : context.framework.ManyAnyonLocalSetup)
    (assessment : context.framework.ManyAnyonConfigurationAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .manyAnyonScope := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds manyAnyonScopeRoute) := by
    rw [show routedArgument.routeDependencyIds manyAnyonScopeRoute =
      [.twoAnyonExchange, .oneAnyonAngularMomentum] by native_decide]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact exchangeCertificate
    · exact oneAnyonCertificate
  apply certifyRoute context .manyAnyonScope
    manyAnyonScopeRoute (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.stateManyAnyonLocalSetup, .deriveManyAnyonSetup,
        .supplyManyAnyonAssessment, .retainManyAnyonLimitation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .stateManyAnyonLocalSetup .manyLocalSetup .manyAnyonLocalSetup
          (by decide) (by rfl) localSetup
    · exact certifyPremiseAwareStep context .deriveManyAnyonSetup
        [.fractionalStatistics, .manyLocalSetup]
          .manySetup .manyAnyonSetup
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.fractional_statistics_and_many_anyon_local_setup_yield_many_anyon_setup
                  (atomOfPremise context premises .fractionalStatistics
                    .fractionalExchangeStatistics (by simp) (by rfl))
                  (atomOfPremise context premises .manyLocalSetup
                    .manyAnyonLocalSetup (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context
        .supplyManyAnyonAssessment .manyAssessment
          .manyAnyonConfigurationAssessment
            (by decide) (by rfl) assessment
    · exact certifyPremiseAwareStep context .retainManyAnyonLimitation
        [.manySetup, .manyAssessment] .manyResult
          .unresolvedManyAnyonProblem
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.many_anyon_configuration_space_remains_unsolved
                  (atomOfPremise context premises .manySetup
                    .manyAnyonSetup (by simp) (by rfl))
                  (atomOfPremise context premises .manyAssessment
                    .manyAnyonConfigurationAssessment
                      (by simp) (by rfl))
  · rfl
  · rfl
  · rfl

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (oneSetup : context.framework.OneAnyonSetup)
    (oneCalculation : context.framework.OneAnyonGaugeCalculation)
    (twoLocalSetup : context.framework.TwoAnyonLocalSetup)
    (twoCalculation : context.framework.TwoAnyonPhaseCalculation)
    (intermediate : context.framework.IntermediateStatisticsParameter)
    (classification : context.framework.FractionalStatisticsBridge)
    (spinLocalSetup :
      context.framework.GeneralizedSpinStatisticsLocalSetup)
    (spinCalculation :
      context.framework.GeneralizedSpinStatisticsCalculation)
    (nonzero : context.framework.anomalousAngularMomentum ≠ 0)
    (relativeAssessment : context.framework.RelativeMotionAssessment)
    (harmonicLocalSetup : context.framework.HarmonicWellLocalSetup)
    (harmonicCalculation :
      context.framework.HarmonicWellSpectrumCalculation)
    (windingCalculation : context.framework.WindingPathCalculation)
    (manyLocalSetup : context.framework.ManyAnyonLocalSetup)
    (manyAssessment : context.framework.ManyAnyonConfigurationAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have oneCertificate :=
    one_anyon_angular_momentum_route_is_semantically_realized
      context oneSetup oneCalculation
  have exchangeCertificate :=
    two_anyon_exchange_route_is_semantically_realized
      context oneCertificate twoLocalSetup twoCalculation
        intermediate classification
  have spinCertificate :=
    generalized_spin_statistics_route_is_semantically_realized
      context oneCertificate exchangeCertificate
        spinLocalSetup spinCalculation
  have relativeCertificate :=
    relative_motion_route_is_semantically_realized
      context oneCertificate exchangeCertificate
        nonzero relativeAssessment
  have harmonicCertificate :=
    harmonic_well_route_is_semantically_realized
      context oneCertificate exchangeCertificate harmonicLocalSetup
        intermediate harmonicCalculation
  have windingCertificate :=
    winding_paths_route_is_semantically_realized
      context oneCertificate exchangeCertificate windingCalculation
  have manyCertificate :=
    many_anyon_scope_route_is_semantically_realized
      context oneCertificate exchangeCertificate
        manyLocalSetup manyAssessment
  change routedArgument.RoutesSemanticallyCertified
    context.interpretAtom
      [.oneAnyonAngularMomentum, .twoAnyonExchange,
        .generalizedSpinStatistics, .relativeMotion,
        .harmonicWell, .windingPaths, .manyAnyonScope]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact oneCertificate
  · exact exchangeCertificate
  · exact spinCertificate
  · exact relativeCertificate
  · exact harmonicCertificate
  · exact windingCertificate
  · exact manyCertificate

end SemanticContext

end PhysicsLogic.Papers.WilczekFractionalSpin1982
