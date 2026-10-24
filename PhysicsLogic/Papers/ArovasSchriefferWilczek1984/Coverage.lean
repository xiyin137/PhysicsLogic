import PhysicsLogic.Papers.ArovasSchriefferWilczek1984
import PhysicsLogic.Papers.ArovasSchriefferWilczek1984.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Arovas-Schrieffer-Wilczek 1984

Every source-map atom receives proposition-valued paper-local semantics and
every named route has a checked realization from explicit setup,
calculation, interpretation, and approximation hypotheses.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.ArovasSchriefferWilczek1984

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : ArovasTypes) where
  framework : FractionalStatisticsFramework T

namespace SemanticContext

variable {T : ArovasTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .quantumHallStateSetup =>
      context.framework.QuantumHallStateSetup
  | .quasiparticleStateCalculation =>
      context.framework.QuasiparticleStateCalculation
  | .localizedQuasiparticleStates =>
      context.framework.excitationRepresentedBy
          context.framework.quasihole
            context.framework.oneQuasiholeState ∧
        context.framework.excitationRepresentedBy
          context.framework.quasiparticle
            context.framework.quasiparticleState ∧
        context.framework.excitationLocalizedAt
          context.framework.quasihole
            context.framework.movingQuasiholePosition ∧
        context.framework.excitationLocalizedAt
          context.framework.quasiparticle
            context.framework.movingQuasiholePosition
  | .adiabaticLocalInputs =>
      context.framework.AdiabaticLocalSetup
  | .adiabaticTransportSetup =>
      context.framework.AdiabaticTransportSetup
  | .adiabaticTheoremCalculation =>
      context.framework.AdiabaticTheoremCalculation
  | .traversalIndependentCyclePhase =>
      context.framework.toAdiabaticCyclePhaseContext
        |>.EstablishedAdiabaticCyclePhaseAt
          context.framework.adiabaticCyclePhaseModel
  | .densityPhaseCalculation =>
      context.framework.DensityPhaseCalculation
  | .quasiholeAdmissibility =>
      context.framework.admissibleExcitation
        context.framework.quasihole context.framework.bulkRegime
  | .quasiholeChargeCalculation =>
      context.framework.QuasiholeChargeCalculation
  | .quasiholeFractionalCharge =>
      context.framework.QuasiholeFractionalChargeSector
  | .quasiparticleAdmissibility =>
      context.framework.admissibleExcitation
        context.framework.quasiparticle context.framework.bulkRegime
  | .quasiparticleChargeCalculation =>
      context.framework.QuasiparticleChargeCalculation
  | .quasiparticleOppositeCharge =>
      context.framework.QuasiparticleOppositeChargeSector
  | .twoQuasiholeConfiguration =>
      context.framework.TwoQuasiholeConfigurationSetup
  | .twoQuasiholeStatisticsSetup =>
      context.framework.TwoQuasiholeStatisticsSetup
  | .twoQuasiholePhaseCalculation =>
      context.framework.TwoQuasiholePhaseCalculation
  | .exchangePhase =>
      context.framework.ExchangePhaseResult
  | .statisticsClassificationBridge =>
      context.framework.StatisticsClassificationBridge
  | .nonintegralFillingInput =>
      context.framework.nonintegralFilling context.framework.filling
  | .fractionalStatistics =>
      context.framework.exchangePhaseHasFractionalStatistics
        context.framework.exchangePhase
  | .thirdQuasiholeSetup =>
      context.framework.thirdQuasiholeNearby
        context.framework.movingQuasiholePosition
          context.framework.secondQuasiholeInside
            context.framework.secondQuasiholeOutside
  | .thirdQuasiholeAssessment =>
      context.framework.ThirdQuasiholePathAssessment
  | .pathDependentExchangeScope =>
      context.framework.exchangePhaseDependsOnPathWithThirdQuasihole
          context.framework.twoQuasiholeState
            context.framework.transportLoop ∧
        ¬context.framework.pairPermutationClassificationSufficient
          context.framework.twoQuasiholeState
  | .statisticalPotentialSetup =>
      context.framework.StatisticalPotentialSetup
  | .statisticalPotentialCalculation =>
      context.framework.StatisticalPotentialCalculation
  | .conventionalStatisticsReformulation =>
      context.framework.SelectedStatisticalPotentialFormulaAt ∧
        context.framework.statisticalPotentialHasNoIndependentDynamics
            context.framework.statisticalVectorPotential ∧
          context.framework.statisticalPotentialCirculationGivesPhase
            context.framework.statisticalVectorPotential
              context.framework.secondQuasiholeInside
                context.framework.encirclingStatisticalPhase ∧
          context.framework.statisticalPotentialHasInverseSeparationForm
            context.framework.statisticalVectorPotential ∧
          context.framework.conventionalStatisticsWithPotentialEquivalent
            context.framework.twoQuasiholeState
              context.framework.statisticalVectorPotential
  | .physicalFluxLocalInputs =>
      context.framework.PhysicalFluxTubeLocalSetup
  | .physicalFluxTubeSetup =>
      context.framework.PhysicalFluxTubeSetup
  | .physicalFluxTubeCalculation =>
      context.framework.PhysicalFluxTubeCalculation
  | .arbitraryFluxCharge =>
      context.framework.chargeAccumulatesAroundFluxTube
          context.framework.physicalFluxTube
            (context.framework.accumulatedChargeMagnitudeAt
              context.framework.physicalFluxTube) ∧
        context.framework.accumulatedChargeMagnitudeAt
            context.framework.physicalFluxTube =
          context.framework.filling *
            context.framework.electronChargeMagnitude *
              (context.framework.insertedFluxMagnitude /
                context.framework.fluxQuantum) ∧
        context.framework.fluxRatioNeedNotBeRational
          context.framework.insertedFluxMagnitude
            context.framework.fluxQuantum
  | .variationalScopeAssessment =>
      context.framework.VariationalScopeAssessment
  | .qualifiedPaperScope =>
      context.framework.quasiholeStateVariationalNotExactAdiabatic
          context.framework.oneQuasiholeState ∧
        context.framework.statisticsExpectedInsensitiveToVariationalMismatch
          context.framework.oneQuasiholeState ∧
        context.framework.modelHamiltonianCanMakeStateExact
          context.framework.quasiholeHamiltonian
            context.framework.oneQuasiholeState ∧
        ¬context.framework.arbitraryManyBodyCorrectionsProvenHarmless
          context.framework.oneQuasiholeState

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
    (id : StepId) (conclusionId : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusionId))
    (holds : argument.ClaimHolds context.interpretAtom conclusionId) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom id conclusionId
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
    (id : StepId) (premises : List ClaimId) (conclusionId : ClaimId)
    (lookup : argument.stepRule? id = some (premises, conclusionId))
    (rule :
      argument.ClaimsHold context.interpretAtom premises ->
        argument.ClaimHolds context.interpretAtom conclusionId) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premises conclusionId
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

theorem quasiparticle_states_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.QuantumHallStateSetup)
    (calculation : context.framework.QuasiparticleStateCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .quasiparticleStates := by
  have setupClaim :=
    atomClaim context .stateSetup .quantumHallStateSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .stateCalculation .quasiparticleStateCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        quasiparticleStatesRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateQuantumHallSetup, .supplyQuasiparticleStates,
        .deriveLocalizedStates]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateQuantumHallSetup
        .stateSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyQuasiparticleStates
        .stateCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveLocalizedStates
        [.stateSetup, .stateCalculation] .localizedStates (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.stateSetup, .stateCalculation]
          premises .stateSetup .quantumHallStateSetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.stateSetup, .stateCalculation]
          premises .stateCalculation .quasiparticleStateCalculation
            (by simp) (by rfl)
      exact atomClaim context .localizedStates
        .localizedQuasiparticleStates (by rfl)
          (context.framework
            |>.selected_wavefunctions_realize_localized_excitations
              setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds quasiparticleStatesRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .quasiparticleStates
      quasiparticleStatesRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem adiabatic_cycle_route_is_semantically_realized
    (context : SemanticContext T)
    (stateCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .quasiparticleStates)
    (localSetup : context.framework.AdiabaticLocalSetup)
    (calculation : context.framework.AdiabaticTheoremCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .adiabaticCycle := by
  have localInputsClaim :=
    atomClaim context .adiabaticLocalInputs .adiabaticLocalInputs
      (by rfl) localSetup
  have calculationClaim :=
    atomClaim context .adiabaticCalculation .adiabaticTheoremCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        adiabaticCycleRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateAdiabaticLocalInputs, .deriveAdiabaticSetup,
        .supplyAdiabaticCalculation,
        .deriveAdiabaticPhase]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateAdiabaticLocalInputs
        .adiabaticLocalInputs (by decide) localInputsClaim
    · apply certifyPremiseAwareStep context .deriveAdiabaticSetup
        [.localizedStates, .adiabaticLocalInputs] .adiabaticSetup
          (by decide)
      intro premises
      have localizedFromPremises :=
        atomOfPremise context [.localizedStates, .adiabaticLocalInputs]
          premises .localizedStates .localizedQuasiparticleStates
            (by simp) (by rfl)
      have localInputsFromPremises :=
        atomOfPremise context [.localizedStates, .adiabaticLocalInputs]
          premises .adiabaticLocalInputs .adiabaticLocalInputs
            (by simp) (by rfl)
      exact atomClaim context .adiabaticSetup .adiabaticTransportSetup
        (by rfl) ⟨localizedFromPremises.1, localInputsFromPremises⟩
    · exact certifyPremiseFreeStep context .supplyAdiabaticCalculation
        .adiabaticCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveAdiabaticPhase
        [.adiabaticSetup, .adiabaticCalculation] .adiabaticPhase
          (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.adiabaticSetup, .adiabaticCalculation]
          premises .adiabaticSetup .adiabaticTransportSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.adiabaticSetup, .adiabaticCalculation]
          premises .adiabaticCalculation .adiabaticTheoremCalculation
            (by simp) (by rfl)
      exact atomClaim context .adiabaticPhase
        .traversalIndependentCyclePhase (by rfl)
          (context.framework
            |>.adiabatic_transport_establishes_shared_cycle_phase
              setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds adiabaticCycleRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.quasiparticleStates]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact stateCertificate
  exact
    certifyRoute context .adiabaticCycle
      adiabaticCycleRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem quasihole_charge_route_is_semantically_realized
    (context : SemanticContext T)
    (stateCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .quasiparticleStates)
    (adiabaticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .adiabaticCycle)
    (admissible :
      context.framework.admissibleExcitation
        context.framework.quasihole context.framework.bulkRegime)
    (density : context.framework.DensityPhaseCalculation)
    (calculation : context.framework.QuasiholeChargeCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .quasiholeCharge := by
  have admissibleClaim :=
    atomClaim context .quasiholeAdmissibility .quasiholeAdmissibility
      (by rfl) admissible
  have densityClaim :=
    atomClaim context .densityCalculation .densityPhaseCalculation
      (by rfl) density
  have calculationClaim :=
    atomClaim context .quasiholeChargeCalculation
      .quasiholeChargeCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        quasiholeChargeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyDensityCalculation, .stateQuasiholeAdmissibility,
        .supplyQuasiholeChargeCalculation,
        .deriveQuasiholeCharge]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyDensityCalculation
        .densityCalculation (by decide) densityClaim
    · exact certifyPremiseFreeStep context .stateQuasiholeAdmissibility
        .quasiholeAdmissibility (by decide) admissibleClaim
    · exact certifyPremiseFreeStep context .supplyQuasiholeChargeCalculation
        .quasiholeChargeCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveQuasiholeCharge
        [.quasiholeAdmissibility, .adiabaticPhase, .densityCalculation,
          .quasiholeChargeCalculation]
        .quasiholeCharge (by decide)
      intro premises
      have admissibleFromPremises :=
        atomOfPremise context
          [.quasiholeAdmissibility, .adiabaticPhase, .densityCalculation,
            .quasiholeChargeCalculation]
          premises .quasiholeAdmissibility .quasiholeAdmissibility
            (by simp) (by rfl)
      have phaseFromPremises :=
        atomOfPremise context
          [.quasiholeAdmissibility, .adiabaticPhase, .densityCalculation,
            .quasiholeChargeCalculation]
          premises .adiabaticPhase .traversalIndependentCyclePhase
            (by simp) (by rfl)
      have densityFromPremises :=
        atomOfPremise context
          [.quasiholeAdmissibility, .adiabaticPhase, .densityCalculation,
            .quasiholeChargeCalculation]
          premises .densityCalculation .densityPhaseCalculation
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.quasiholeAdmissibility, .adiabaticPhase, .densityCalculation,
            .quasiholeChargeCalculation]
          premises .quasiholeChargeCalculation .quasiholeChargeCalculation
            (by simp) (by rfl)
      exact atomClaim context .quasiholeCharge
        .quasiholeFractionalCharge (by rfl)
          (context.framework
            |>.adiabatic_density_phase_identifies_quasihole_charge
              admissibleFromPremises phaseFromPremises
                densityFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds quasiholeChargeRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.adiabaticCycle, .quasiparticleStates]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact adiabaticCertificate
    · exact stateCertificate
  exact
    certifyRoute context .quasiholeCharge
      quasiholeChargeRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem quasiparticle_charge_route_is_semantically_realized
    (context : SemanticContext T)
    (stateCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .quasiparticleStates)
    (admissible :
      context.framework.admissibleExcitation
        context.framework.quasiparticle context.framework.bulkRegime)
    (calculation : context.framework.QuasiparticleChargeCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .quasiparticleCharge := by
  have admissibleClaim :=
    atomClaim context .quasiparticleAdmissibility
      .quasiparticleAdmissibility (by rfl) admissible
  have calculationClaim :=
    atomClaim context .quasiparticleChargeCalculation
      .quasiparticleChargeCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        quasiparticleChargeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateQuasiparticleAdmissibility,
        .supplyQuasiparticleChargeCalculation,
        .deriveQuasiparticleCharge]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context
        .stateQuasiparticleAdmissibility .quasiparticleAdmissibility
          (by decide) admissibleClaim
    · exact certifyPremiseFreeStep context
        .supplyQuasiparticleChargeCalculation
          .quasiparticleChargeCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveQuasiparticleCharge
        [.localizedStates, .quasiparticleAdmissibility,
          .quasiparticleChargeCalculation]
        .quasiparticleCharge (by decide)
      intro premises
      have localizedFromPremises :=
        atomOfPremise context
          [.localizedStates, .quasiparticleAdmissibility,
            .quasiparticleChargeCalculation]
          premises .localizedStates .localizedQuasiparticleStates
            (by simp) (by rfl)
      have admissibleFromPremises :=
        atomOfPremise context
          [.localizedStates, .quasiparticleAdmissibility,
            .quasiparticleChargeCalculation]
          premises .quasiparticleAdmissibility .quasiparticleAdmissibility
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.localizedStates, .quasiparticleAdmissibility,
            .quasiparticleChargeCalculation]
          premises .quasiparticleChargeCalculation
            .quasiparticleChargeCalculation (by simp) (by rfl)
      exact atomClaim context .quasiparticleCharge
        .quasiparticleOppositeCharge (by rfl)
          (context.framework
            |>.quasiparticle_calculation_identifies_opposite_charge
              localizedFromPremises.2.1 admissibleFromPremises
                calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds
          quasiparticleChargeRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.quasiparticleStates]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact stateCertificate
  exact
    certifyRoute context .quasiparticleCharge
      quasiparticleChargeRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem fractional_statistics_route_is_semantically_realized
    (context : SemanticContext T)
    (stateCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .quasiparticleStates)
    (adiabaticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .adiabaticCycle)
    (configuration : context.framework.TwoQuasiholeConfigurationSetup)
    (calculation : context.framework.TwoQuasiholePhaseCalculation)
    (classification : context.framework.StatisticsClassificationBridge)
    (nonintegral :
      context.framework.nonintegralFilling context.framework.filling)
    (nearby :
      context.framework.thirdQuasiholeNearby
        context.framework.movingQuasiholePosition
          context.framework.secondQuasiholeInside
            context.framework.secondQuasiholeOutside)
    (assessment : context.framework.ThirdQuasiholePathAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .fractionalStatistics := by
  have configurationClaim :=
    atomClaim context .statisticsLocalInputs .twoQuasiholeConfiguration
      (by rfl) configuration
  have calculationClaim :=
    atomClaim context .statisticsCalculation
      .twoQuasiholePhaseCalculation (by rfl) calculation
  have classificationClaim :=
    atomClaim context .classificationBridge
      .statisticsClassificationBridge (by rfl) classification
  have nonintegralClaim :=
    atomClaim context .nonintegralFilling .nonintegralFillingInput
      (by rfl) nonintegral
  have assessmentClaim :=
    atomClaim context .thirdParticleAssessment
      .thirdQuasiholeAssessment (by rfl) assessment
  have nearbyClaim :=
    atomClaim context .thirdParticleSetup
      .thirdQuasiholeSetup (by rfl) nearby
  have stepsSound :
      argument.StepsSound context.interpretAtom
        fractionalStatisticsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateStatisticsLocalInputs, .deriveStatisticsSetup,
        .supplyStatisticsCalculation,
        .deriveExchangePhase, .stateClassificationBridge,
        .stateNonintegralFilling, .deriveFractionalStatistics,
        .stateThirdParticleSetup,
        .stateThirdParticleAssessment, .derivePathDependentScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateStatisticsLocalInputs
        .statisticsLocalInputs (by decide) configurationClaim
    · apply certifyPremiseAwareStep context .deriveStatisticsSetup
        [.adiabaticPhase, .statisticsLocalInputs] .statisticsSetup
          (by decide)
      intro premises
      have phaseFromPremises :=
        atomOfPremise context [.adiabaticPhase, .statisticsLocalInputs]
          premises .adiabaticPhase .traversalIndependentCyclePhase
            (by simp) (by rfl)
      have configurationFromPremises :=
        atomOfPremise context [.adiabaticPhase, .statisticsLocalInputs]
          premises .statisticsLocalInputs .twoQuasiholeConfiguration
            (by simp) (by rfl)
      exact atomClaim context .statisticsSetup
        .twoQuasiholeStatisticsSetup (by rfl)
          ⟨phaseFromPremises, configurationFromPremises⟩
    · exact certifyPremiseFreeStep context .supplyStatisticsCalculation
        .statisticsCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveExchangePhase
        [.statisticsSetup, .statisticsCalculation] .exchangePhase
          (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.statisticsSetup, .statisticsCalculation]
          premises .statisticsSetup .twoQuasiholeStatisticsSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.statisticsSetup, .statisticsCalculation]
          premises .statisticsCalculation .twoQuasiholePhaseCalculation
            (by simp) (by rfl)
      exact atomClaim context .exchangePhase .exchangePhase (by rfl)
        (context.framework
          |>.two_quasihole_comparison_identifies_exchange_phase
            setupFromPremises calculationFromPremises)
    · exact certifyPremiseFreeStep context .stateClassificationBridge
        .classificationBridge (by decide) classificationClaim
    · exact certifyPremiseFreeStep context .stateNonintegralFilling
        .nonintegralFilling (by decide) nonintegralClaim
    · apply certifyPremiseAwareStep context .deriveFractionalStatistics
        [.exchangePhase, .classificationBridge, .nonintegralFilling]
        .fractionalStatistics (by decide)
      intro premises
      have exchangeFromPremises :=
        atomOfPremise context
          [.exchangePhase, .classificationBridge, .nonintegralFilling]
          premises .exchangePhase .exchangePhase (by simp) (by rfl)
      have classificationFromPremises :=
        atomOfPremise context
          [.exchangePhase, .classificationBridge, .nonintegralFilling]
          premises .classificationBridge .statisticsClassificationBridge
            (by simp) (by rfl)
      have nonintegralFromPremises :=
        atomOfPremise context
          [.exchangePhase, .classificationBridge, .nonintegralFilling]
          premises .nonintegralFilling .nonintegralFillingInput
            (by simp) (by rfl)
      exact atomClaim context .fractionalStatistics .fractionalStatistics
        (by rfl)
          (context.framework
            |>.nonintegral_filling_establishes_fractional_statistics
              exchangeFromPremises nonintegralFromPremises
                classificationFromPremises)
    · exact certifyPremiseFreeStep context .stateThirdParticleSetup
        .thirdParticleSetup (by decide) nearbyClaim
    · exact certifyPremiseFreeStep context .stateThirdParticleAssessment
        .thirdParticleAssessment (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context .derivePathDependentScope
        [.thirdParticleSetup, .thirdParticleAssessment]
        .pathDependentScope (by decide)
      intro premises
      have nearbyFromPremises :=
        atomOfPremise context
          [.thirdParticleSetup, .thirdParticleAssessment]
          premises .thirdParticleSetup .thirdQuasiholeSetup
            (by simp) (by rfl)
      have assessmentFromPremises :=
        atomOfPremise context
          [.thirdParticleSetup, .thirdParticleAssessment]
          premises .thirdParticleAssessment .thirdQuasiholeAssessment
            (by simp) (by rfl)
      exact atomClaim context .pathDependentScope
        .pathDependentExchangeScope (by rfl)
          (context.framework
            |>.nearby_third_quasihole_rejects_bare_pair_permutation_classification
              nearbyFromPremises assessmentFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds
          fractionalStatisticsRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.adiabaticCycle, .quasiparticleStates]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact adiabaticCertificate
    · exact stateCertificate
  exact
    certifyRoute context .fractionalStatistics
      fractionalStatisticsRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem statistical_potential_route_is_semantically_realized
    (context : SemanticContext T)
    (stateCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .quasiparticleStates)
    (adiabaticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .adiabaticCycle)
    (quasiholeChargeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .quasiholeCharge)
    (statisticsCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .fractionalStatistics)
    (calculation : context.framework.StatisticalPotentialCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .statisticalPotential := by
  have calculationClaim :=
    atomClaim context .potentialCalculation
      .statisticalPotentialCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        statisticalPotentialRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePotentialSetup, .supplyPotentialCalculation,
        .derivePotentialReformulation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .statePotentialSetup
        [.quasiholeCharge, .exchangePhase, .fractionalStatistics]
          .potentialSetup
          (by decide)
      intro premises
      have chargeFromPremises :=
        atomOfPremise context
          [.quasiholeCharge, .exchangePhase, .fractionalStatistics]
          premises .quasiholeCharge .quasiholeFractionalCharge
            (by simp) (by rfl)
      have exchangeFromPremises :=
        atomOfPremise context
          [.quasiholeCharge, .exchangePhase, .fractionalStatistics]
          premises .exchangePhase .exchangePhase (by simp) (by rfl)
      have fractionalFromPremises :=
        atomOfPremise context
          [.quasiholeCharge, .exchangePhase, .fractionalStatistics]
          premises .fractionalStatistics .fractionalStatistics
            (by simp) (by rfl)
      exact atomClaim context .potentialSetup .statisticalPotentialSetup
        (by rfl)
          ⟨chargeFromPremises, exchangeFromPremises, fractionalFromPremises⟩
    · exact certifyPremiseFreeStep context .supplyPotentialCalculation
        .potentialCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .derivePotentialReformulation
        [.potentialSetup, .potentialCalculation]
        .potentialReformulation (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.potentialSetup, .potentialCalculation]
          premises .potentialSetup .statisticalPotentialSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.potentialSetup, .potentialCalculation]
          premises .potentialCalculation .statisticalPotentialCalculation
            (by simp) (by rfl)
      exact atomClaim context .potentialReformulation
        .conventionalStatisticsReformulation (by rfl)
          (context.framework
            |>.nondynamical_statistical_potential_reexpresses_fractional_statistics
              setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds
          statisticalPotentialRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.fractionalStatistics, .quasiholeCharge, .adiabaticCycle,
          .quasiparticleStates]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact statisticsCertificate
    · exact quasiholeChargeCertificate
    · exact adiabaticCertificate
    · exact stateCertificate
  exact
    certifyRoute context .statisticalPotential
      statisticalPotentialRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem arbitrary_flux_tube_route_is_semantically_realized
    (context : SemanticContext T)
    (stateCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .quasiparticleStates)
    (adiabaticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .adiabaticCycle)
    (chargeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .quasiholeCharge)
    (localSetup : context.framework.PhysicalFluxTubeLocalSetup)
    (calculation : context.framework.PhysicalFluxTubeCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .arbitraryFluxTube := by
  have localInputsClaim :=
    atomClaim context .fluxLocalInputs .physicalFluxLocalInputs
      (by rfl) localSetup
  have calculationClaim :=
    atomClaim context .fluxCalculation .physicalFluxTubeCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        arbitraryFluxTubeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFluxLocalInputs, .deriveFluxSetup,
        .supplyFluxCalculation, .deriveFluxCharge]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateFluxLocalInputs
        .fluxLocalInputs (by decide) localInputsClaim
    · apply certifyPremiseAwareStep context .deriveFluxSetup
        [.quasiholeCharge, .fluxLocalInputs] .fluxSetup (by decide)
      intro premises
      have chargeFromPremises :=
        atomOfPremise context [.quasiholeCharge, .fluxLocalInputs]
          premises .quasiholeCharge .quasiholeFractionalCharge
            (by simp) (by rfl)
      have localInputsFromPremises :=
        atomOfPremise context [.quasiholeCharge, .fluxLocalInputs]
          premises .fluxLocalInputs .physicalFluxLocalInputs
            (by simp) (by rfl)
      exact atomClaim context .fluxSetup .physicalFluxTubeSetup
        (by rfl) ⟨chargeFromPremises, localInputsFromPremises⟩
    · exact certifyPremiseFreeStep context .supplyFluxCalculation
        .fluxCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveFluxCharge
        [.fluxSetup, .fluxCalculation] .fluxCharge (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.fluxSetup, .fluxCalculation]
          premises .fluxSetup .physicalFluxTubeSetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.fluxSetup, .fluxCalculation]
          premises .fluxCalculation .physicalFluxTubeCalculation
            (by simp) (by rfl)
      exact atomClaim context .fluxCharge .arbitraryFluxCharge (by rfl)
        (context.framework
          |>.arbitrary_flux_tube_accumulates_fractional_charge
            setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds arbitraryFluxTubeRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.quasiholeCharge, .adiabaticCycle, .quasiparticleStates]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact chargeCertificate
    · exact adiabaticCertificate
    · exact stateCertificate
  exact
    certifyRoute context .arbitraryFluxTube
      arbitraryFluxTubeRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem scope_route_is_semantically_realized
    (context : SemanticContext T)
    (assessment : context.framework.VariationalScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scope := by
  have assessmentClaim :=
    atomClaim context .scopeAssessment .variationalScopeAssessment
      (by rfl) assessment
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateScopeAssessment, .retainQualifiedScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .stateScopeAssessment
        .scopeAssessment (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context .retainQualifiedScope
        [.scopeAssessment] .scopeResult (by decide)
      intro premises
      have assessmentFromPremises :=
        atomOfPremise context [.scopeAssessment]
          premises .scopeAssessment .variationalScopeAssessment
            (by simp) (by rfl)
      exact atomClaim context .scopeResult .qualifiedPaperScope (by rfl)
        (context.framework
          |>.paper_scope_preserves_variational_qualification
            assessmentFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .scope scopeRoute (by rfl) dependencies
      stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (stateSetup : context.framework.QuantumHallStateSetup)
    (stateCalculation : context.framework.QuasiparticleStateCalculation)
    (adiabaticLocalSetup : context.framework.AdiabaticLocalSetup)
    (adiabaticCalculation : context.framework.AdiabaticTheoremCalculation)
    (quasiholeAdmissible :
      context.framework.admissibleExcitation
        context.framework.quasihole context.framework.bulkRegime)
    (densityCalculation : context.framework.DensityPhaseCalculation)
    (quasiholeCalculation : context.framework.QuasiholeChargeCalculation)
    (quasiparticleAdmissible :
      context.framework.admissibleExcitation
        context.framework.quasiparticle context.framework.bulkRegime)
    (quasiparticleCalculation :
      context.framework.QuasiparticleChargeCalculation)
    (twoQuasiholeConfiguration :
      context.framework.TwoQuasiholeConfigurationSetup)
    (statisticsCalculation : context.framework.TwoQuasiholePhaseCalculation)
    (classification : context.framework.StatisticsClassificationBridge)
    (nonintegral :
      context.framework.nonintegralFilling context.framework.filling)
    (nearby :
      context.framework.thirdQuasiholeNearby
        context.framework.movingQuasiholePosition
          context.framework.secondQuasiholeInside
            context.framework.secondQuasiholeOutside)
    (thirdAssessment : context.framework.ThirdQuasiholePathAssessment)
    (potentialCalculation :
      context.framework.StatisticalPotentialCalculation)
    (fluxLocalSetup : context.framework.PhysicalFluxTubeLocalSetup)
    (fluxCalculation : context.framework.PhysicalFluxTubeCalculation)
    (scopeAssessment : context.framework.VariationalScopeAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have states :=
    quasiparticle_states_route_is_semantically_realized
      context stateSetup stateCalculation
  have adiabatic :=
    adiabatic_cycle_route_is_semantically_realized
      context states adiabaticLocalSetup adiabaticCalculation
  have quasiholeCharge :=
    quasihole_charge_route_is_semantically_realized
      context states adiabatic quasiholeAdmissible
        densityCalculation quasiholeCalculation
  have quasiparticleCharge :=
    quasiparticle_charge_route_is_semantically_realized
      context states quasiparticleAdmissible quasiparticleCalculation
  have statistics :=
    fractional_statistics_route_is_semantically_realized
      context states adiabatic twoQuasiholeConfiguration
        statisticsCalculation classification nonintegral nearby
          thirdAssessment
  have potential :=
    statistical_potential_route_is_semantically_realized
      context states adiabatic quasiholeCharge statistics
        potentialCalculation
  have flux :=
    arbitrary_flux_tube_route_is_semantically_realized
      context states adiabatic quasiholeCharge fluxLocalSetup
        fluxCalculation
  have scope :=
    scope_route_is_semantically_realized context scopeAssessment
  change
    routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.quasiparticleStates, .adiabaticCycle, .quasiholeCharge,
        .quasiparticleCharge, .fractionalStatistics,
        .statisticalPotential, .arbitraryFluxTube, .scope]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact states
  · exact adiabatic
  · exact quasiholeCharge
  · exact quasiparticleCharge
  · exact statistics
  · exact potential
  · exact flux
  · exact scope

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.ArovasSchriefferWilczek1984
