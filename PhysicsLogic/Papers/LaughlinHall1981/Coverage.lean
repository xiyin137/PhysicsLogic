import PhysicsLogic.Papers.LaughlinHall1981
import PhysicsLogic.Papers.LaughlinHall1981.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Laughlin 1981

Every source-map atom receives proposition-valued paper-local semantics and
every declared route has a checked semantic realization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.LaughlinHall1981

open PhysicsLogic.Logic

structure SemanticContext (T : LaughlinTypes) where
  framework : HallTransportFramework T

namespace SemanticContext

variable {T : LaughlinTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .loopMobilityGapSetup => context.framework.LoopMobilityGapSetup
  | .currentPhaseRigidityCalculation =>
      context.framework.CurrentPhaseRigidityCalculation
  | .currentPhaseRigidityResult =>
      context.framework.EstablishedCurrentPhaseRigidity
  | .idealHamiltonianSetup =>
      context.framework.validity.validAt
          context.framework.selectedDescription context.framework.idealRegime ∧
        context.framework.idealEffectiveMassHamiltonianSelectedAt
          context.framework.fluxHamiltonianFamily context.framework.loopSystem
            context.framework.idealRegime
  | .idealStateCenterEnergySourceFormula =>
      context.framework.SelectedIdealStateCenterEnergyFormulaAt
  | .idealFluxTransferCalculation =>
      context.framework.IdealFluxTransferCalculation
  | .idealFluxTransferResult => context.framework.EstablishedIdealFluxTransfer
  | .mobilityGapAdiabaticFollowingCalculation =>
      context.framework.MobilityGapAdiabaticFollowingCalculation
  | .integratedChargeTransferCalculation =>
      context.framework.FluxIntegratedChargeTransferCalculation
  | .gaugeReturnIntegerTransferCalculation =>
      context.framework.GaugeReturnIntegerTransferCalculation
  | .chargeIndexCorrespondenceCalculation =>
      context.framework.ChargeIndexCorrespondenceCalculation
  | .quantizedChargeTransfer =>
      context.framework.toAdiabaticCycleTransportContext
        |>.EstablishedQuantizedAdiabaticCycleTransportAt
          context.framework.sharedTransportModel
  | .currentToConductanceBridge =>
      context.framework.integerTransferYieldsHallCurrentLawAt
          context.framework.transferredElectronNumber
            context.framework.electronChargeUnit
              context.framework.edgePotentialDrop
                context.framework.totalLoopCurrent context.framework.bulkRegime ∧
        context.framework.QuantizedTransferToHallConductanceCalculation
  | .protectedHallQuantizationBridge =>
      context.framework.hallQuantizationProtectionContext
        |>.ProtectedTransferBridge
  | .quantizedHallConductance =>
      context.framework.IntegerQuantizedHallResponseAt
        context.framework.hallConductance context.framework.bulkRegime
  | .edgeThermodynamicInputs =>
      context.framework.edgeGapCollapsesAt
          context.framework.loopSystem context.framework.edgeRegime ∧
        context.framework.injectedParticlesThermalizeAtLocalFermiLevelAt
            context.framework.loopSystem context.framework.edgeRegime ∧
          context.framework.isothermalFluxDerivativeMatchesBulkAdiabaticDerivativeAt
            context.framework.loopSystem context.framework.fluxHamiltonianFamily
              context.framework.edgeRegime
  | .edgeEquilibrationCalculation =>
      context.framework.EdgeEquilibrationCalculation
  | .edgeAssessment => context.framework.EstablishedEdgeAssessment
  | .fluxDependenceOpen =>
      context.framework.possibleFluxDependenceUnresolvedAt
        context.framework.loopSystem context.framework.bulkRegime
  | .ringStripSubstitutionOpen =>
      context.framework.ringToStripSubstitutionUnresolvedAt
        context.framework.loopSystem context.framework.stripSystem
          context.framework.bulkRegime
  | .tunnelingEffectsOpen =>
      context.framework.tunnelingEffectsUnresolvedAt
        context.framework.loopSystem context.framework.bulkRegime
  | .thermalActivationProposal =>
      context.framework.thermalActivationToMobilityEdgeProposedAt
          context.framework.loopSystem context.framework.finiteTemperatureRegime ∧
        context.framework.dominantThermalErrorClaimIsSpeculativeAt
          context.framework.loopSystem context.framework.finiteTemperatureRegime
  | .resistanceCorrectionCalculation =>
      context.framework.finiteNormalResistanceCalculatedAt
          context.framework.normalResistance
            context.framework.finiteTemperatureRegime ∧
        context.framework.hallResistanceCorrectionCalculatedAt
          context.framework.normalResistance
            context.framework.hallResistanceCorrection
              context.framework.finiteTemperatureRegime ∧
          context.framework.SelectedHallResistanceCorrectionFormulaAt
  | .qualifiedErrorAssessment => context.framework.QualifiedErrorAssessment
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

private theorem atomOfPremise
    (context : SemanticContext T)
    (premiseIds : List ClaimId)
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

theorem current_and_phase_rigidity_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.LoopMobilityGapSetup)
    (calculation : context.framework.CurrentPhaseRigidityCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .currentAndPhaseRigidity := by
  have setupClaim := atomClaim context .loopSetup .loopMobilityGapSetup
    (by rfl) setup
  have calculationClaim := atomClaim context .currentCalculation
    .currentPhaseRigidityCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom currentRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateLoopSetup, .calculateCurrentPhaseRigidity, .deriveCurrentResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateLoopSetup
        .loopSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateCurrentPhaseRigidity
        .currentCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveCurrentResult
        [.loopSetup, .currentCalculation] .currentResult (by decide)
      intro premises
      have selectedSetup := atomOfPremise context
        [.loopSetup, .currentCalculation] premises
          .loopSetup .loopMobilityGapSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.loopSetup, .currentCalculation] premises
          .currentCalculation .currentPhaseRigidityCalculation
            (by simp) (by rfl)
      exact atomClaim context .currentResult .currentPhaseRigidityResult
        (by rfl)
        (context.framework.loop_setup_establishes_current_phase_rigidity
          selectedSetup selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds currentRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .currentAndPhaseRigidity currentRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem ideal_flux_transfer_route_is_semantically_realized
    (context : SemanticContext T)
    (valid : context.framework.validity.validAt
      context.framework.selectedDescription context.framework.idealRegime)
    (hamiltonian : context.framework.idealEffectiveMassHamiltonianSelectedAt
      context.framework.fluxHamiltonianFamily context.framework.loopSystem
        context.framework.idealRegime)
    (formula : context.framework.SelectedIdealStateCenterEnergyFormulaAt)
    (calculation : context.framework.IdealFluxTransferCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .idealFluxTransfer := by
  have setup : context.interpretAtom .idealHamiltonianSetup :=
    ⟨valid, hamiltonian⟩
  have setupClaim := atomClaim context .idealSetup .idealHamiltonianSetup
    (by rfl) setup
  have formulaClaim := atomClaim context .idealStateCenterEnergyFormula
    .idealStateCenterEnergySourceFormula (by rfl) formula
  have calculationClaim := atomClaim context .idealCalculation
    .idealFluxTransferCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom idealRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateIdealSetup, .retainIdealStateCenterEnergySourceFormula,
        .calculateIdealFluxTransfer, .deriveIdealResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateIdealSetup
        .idealSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context
        .retainIdealStateCenterEnergySourceFormula
        .idealStateCenterEnergyFormula (by decide) formulaClaim
    · exact certifyPremiseFreeStep context .calculateIdealFluxTransfer
        .idealCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveIdealResult
        [.idealSetup, .idealStateCenterEnergyFormula, .idealCalculation]
          .idealResult (by decide)
      intro premises
      have selectedSetup := atomOfPremise context
        [.idealSetup, .idealStateCenterEnergyFormula, .idealCalculation]
          premises
          .idealSetup .idealHamiltonianSetup (by simp) (by rfl)
      have selectedFormula := atomOfPremise context
        [.idealSetup, .idealStateCenterEnergyFormula, .idealCalculation]
          premises .idealStateCenterEnergyFormula
            .idealStateCenterEnergySourceFormula (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.idealSetup, .idealStateCenterEnergyFormula, .idealCalculation]
          premises
          .idealCalculation .idealFluxTransferCalculation (by simp) (by rfl)
      exact atomClaim context .idealResult .idealFluxTransferResult (by rfl)
        (context.framework
          |>.ideal_hamiltonian_and_flux_calculation_establish_equation_11
            selectedSetup.1 selectedSetup.2 selectedFormula
              selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds idealRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .idealFluxTransfer idealRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem dirty_interacting_quantization_route_is_semantically_realized
    (context : SemanticContext T)
    (currentCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .currentAndPhaseRigidity)
    (idealCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .idealFluxTransfer)
    (following : context.framework.MobilityGapAdiabaticFollowingCalculation)
    (transport : context.framework.FluxIntegratedChargeTransferCalculation)
    (index : context.framework.GaugeReturnIntegerTransferCalculation)
    (correspondence : context.framework.ChargeIndexCorrespondenceCalculation)
    (currentLaw : context.framework.integerTransferYieldsHallCurrentLawAt
      context.framework.transferredElectronNumber
        context.framework.electronChargeUnit context.framework.edgePotentialDrop
          context.framework.totalLoopCurrent context.framework.bulkRegime)
    (conductanceBridge :
      context.framework.QuantizedTransferToHallConductanceCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .dirtyInteractingQuantization := by
  have followingClaim := atomClaim context .followingCalculation
    .mobilityGapAdiabaticFollowingCalculation (by rfl) following
  have transportClaim := atomClaim context .transportCalculation
    .integratedChargeTransferCalculation (by rfl) transport
  have indexClaim := atomClaim context .indexCalculation
    .gaugeReturnIntegerTransferCalculation (by rfl) index
  have correspondenceClaim := atomClaim context .correspondenceCalculation
    .chargeIndexCorrespondenceCalculation (by rfl) correspondence
  have bridgeClaim := atomClaim context .conductanceBridge
    .currentToConductanceBridge (by rfl) ⟨currentLaw, conductanceBridge⟩
  have stepsSound :
      argument.StepsSound context.interpretAtom dirtyRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateAdiabaticFollowing, .calculateIntegratedTransfer,
        .calculateIntegerTransfer, .calculateChargeCorrespondence,
        .deriveQuantizedTransfer, .supplyConductanceBridge,
        .realizeProtectedHallBridge, .deriveQuantizedConductance]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .calculateAdiabaticFollowing
        .followingCalculation (by decide) followingClaim
    · exact certifyPremiseFreeStep context .calculateIntegratedTransfer
        .transportCalculation (by decide) transportClaim
    · exact certifyPremiseFreeStep context .calculateIntegerTransfer
        .indexCalculation (by decide) indexClaim
    · exact certifyPremiseFreeStep context .calculateChargeCorrespondence
        .correspondenceCalculation (by decide) correspondenceClaim
    · apply certifyPremiseAwareStep context .deriveQuantizedTransfer
        [.loopSetup, .followingCalculation, .transportCalculation,
          .indexCalculation, .correspondenceCalculation]
          .quantizedTransfer (by decide)
      intro premises
      have selectedSetup := atomOfPremise context
        [.loopSetup, .followingCalculation, .transportCalculation,
          .indexCalculation, .correspondenceCalculation]
        premises .loopSetup .loopMobilityGapSetup (by simp) (by rfl)
      have selectedFollowing := atomOfPremise context
        [.loopSetup, .followingCalculation, .transportCalculation,
          .indexCalculation, .correspondenceCalculation]
        premises .followingCalculation .mobilityGapAdiabaticFollowingCalculation
          (by simp) (by rfl)
      have selectedTransport := atomOfPremise context
        [.loopSetup, .followingCalculation, .transportCalculation,
          .indexCalculation, .correspondenceCalculation]
        premises .transportCalculation .integratedChargeTransferCalculation
          (by simp) (by rfl)
      have selectedIndex := atomOfPremise context
        [.loopSetup, .followingCalculation, .transportCalculation,
          .indexCalculation, .correspondenceCalculation]
        premises .indexCalculation .gaugeReturnIntegerTransferCalculation
          (by simp) (by rfl)
      have selectedCorrespondence := atomOfPremise context
        [.loopSetup, .followingCalculation, .transportCalculation,
          .indexCalculation, .correspondenceCalculation]
        premises .correspondenceCalculation .chargeIndexCorrespondenceCalculation
          (by simp) (by rfl)
      exact atomClaim context .quantizedTransfer .quantizedChargeTransfer
        (by rfl)
        (context.framework
          |>.dirty_interacting_flux_cycle_establishes_quantized_charge_transfer
            selectedSetup selectedFollowing selectedTransport selectedIndex
              selectedCorrespondence)
    · exact certifyPremiseFreeStep context .supplyConductanceBridge
        .conductanceBridge (by decide) bridgeClaim
    · apply certifyPremiseAwareStep context .realizeProtectedHallBridge
        [.currentResult, .quantizedTransfer, .conductanceBridge]
          .protectedBridge (by decide)
      intro premises
      have selectedCurrent := atomOfPremise context
        [.currentResult, .quantizedTransfer, .conductanceBridge]
        premises .currentResult .currentPhaseRigidityResult
          (by simp) (by rfl)
      have selectedTransport := atomOfPremise context
        [.currentResult, .quantizedTransfer, .conductanceBridge]
        premises .quantizedTransfer .quantizedChargeTransfer
          (by simp) (by rfl)
      have selectedBridge := atomOfPremise context
        [.currentResult, .quantizedTransfer, .conductanceBridge]
        premises .conductanceBridge .currentToConductanceBridge
          (by simp) (by rfl)
      exact atomClaim context .protectedBridge
        .protectedHallQuantizationBridge (by rfl)
        (context.framework
          |>.dirty_interacting_calculations_realize_protected_hall_bridge
            selectedTransport selectedCurrent selectedBridge.1
              selectedBridge.2)
    · apply certifyPremiseAwareStep context .deriveQuantizedConductance
        [.idealSetup, .idealResult, .loopSetup, .protectedBridge]
          .quantizedConductance (by decide)
      intro premises
      have selectedIdealSetup := atomOfPremise context
        [.idealSetup, .idealResult, .loopSetup, .protectedBridge]
        premises .idealSetup .idealHamiltonianSetup (by simp) (by rfl)
      have selectedIdeal := atomOfPremise context
        [.idealSetup, .idealResult, .loopSetup, .protectedBridge]
        premises .idealResult .idealFluxTransferResult (by simp) (by rfl)
      have selectedBulkSetup := atomOfPremise context
        [.idealSetup, .idealResult, .loopSetup, .protectedBridge]
        premises .loopSetup .loopMobilityGapSetup (by simp) (by rfl)
      have selectedBridge := atomOfPremise context
        [.idealSetup, .idealResult, .loopSetup, .protectedBridge]
        premises .protectedBridge .protectedHallQuantizationBridge
          (by simp) (by rfl)
      exact atomClaim context .quantizedConductance
        .quantizedHallConductance (by rfl)
        (context.framework
          |>.ideal_and_bulk_setups_with_protected_bridge_establish_quantized_conductance
            selectedIdealSetup.1 selectedIdeal selectedBulkSetup
              selectedBridge)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds dirtyRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.currentAndPhaseRigidity, .idealFluxTransfer]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact currentCertificate
    · exact idealCertificate
  exact certifyRoute context .dirtyInteractingQuantization
    dirtyRoute (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem edge_equilibration_route_is_semantically_realized
    (context : SemanticContext T)
    (dirtyCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dirtyInteractingQuantization)
    (currentCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .currentAndPhaseRigidity)
    (idealCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .idealFluxTransfer)
    (edgeGap : context.framework.edgeGapCollapsesAt
      context.framework.loopSystem context.framework.edgeRegime)
    (thermalization :
      context.framework.injectedParticlesThermalizeAtLocalFermiLevelAt
        context.framework.loopSystem context.framework.edgeRegime)
    (derivatives :
      context.framework.isothermalFluxDerivativeMatchesBulkAdiabaticDerivativeAt
        context.framework.loopSystem context.framework.fluxHamiltonianFamily
          context.framework.edgeRegime)
    (calculation : context.framework.EdgeEquilibrationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .edgeEquilibration := by
  have inputsClaim := atomClaim context .edgeInputs .edgeThermodynamicInputs
    (by rfl) ⟨edgeGap, thermalization, derivatives⟩
  have calculationClaim := atomClaim context .edgeCalculation
    .edgeEquilibrationCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom edgeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateEdgeInputs, .calculateEdgeEquilibration, .deriveEdgeResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateEdgeInputs
        .edgeInputs (by decide) inputsClaim
    · exact certifyPremiseFreeStep context .calculateEdgeEquilibration
        .edgeCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveEdgeResult
        [.quantizedConductance, .edgeInputs, .edgeCalculation]
          .edgeResult (by decide)
      intro premises
      have selectedQuantized := atomOfPremise context
        [.quantizedConductance, .edgeInputs, .edgeCalculation]
        premises .quantizedConductance .quantizedHallConductance
          (by simp) (by rfl)
      have selectedInputs := atomOfPremise context
        [.quantizedConductance, .edgeInputs, .edgeCalculation]
        premises .edgeInputs .edgeThermodynamicInputs (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.quantizedConductance, .edgeInputs, .edgeCalculation]
        premises .edgeCalculation .edgeEquilibrationCalculation
          (by simp) (by rfl)
      exact atomClaim context .edgeResult .edgeAssessment (by rfl)
        (context.framework.edge_thermodynamics_preserves_bulk_quantization
          selectedQuantized selectedInputs.1 selectedInputs.2.1
            selectedInputs.2.2 selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds edgeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.dirtyInteractingQuantization, .currentAndPhaseRigidity,
        .idealFluxTransfer]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact dirtyCertificate
    · exact currentCertificate
    · exact idealCertificate
  exact certifyRoute context .edgeEquilibration edgeRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem qualified_error_route_is_semantically_realized
    (context : SemanticContext T)
    (fluxOpen : context.framework.possibleFluxDependenceUnresolvedAt
      context.framework.loopSystem context.framework.bulkRegime)
    (geometryOpen : context.framework.ringToStripSubstitutionUnresolvedAt
      context.framework.loopSystem context.framework.stripSystem
        context.framework.bulkRegime)
    (tunnelingOpen : context.framework.tunnelingEffectsUnresolvedAt
      context.framework.loopSystem context.framework.bulkRegime)
    (thermalProposal :
      context.framework.thermalActivationToMobilityEdgeProposedAt
        context.framework.loopSystem context.framework.finiteTemperatureRegime)
    (normalResistance : context.framework.finiteNormalResistanceCalculatedAt
      context.framework.normalResistance
        context.framework.finiteTemperatureRegime)
    (correction : context.framework.hallResistanceCorrectionCalculatedAt
      context.framework.normalResistance
        context.framework.hallResistanceCorrection
          context.framework.finiteTemperatureRegime)
    (correctionFormula :
      context.framework.SelectedHallResistanceCorrectionFormulaAt)
    (speculative : context.framework.dominantThermalErrorClaimIsSpeculativeAt
      context.framework.loopSystem context.framework.finiteTemperatureRegime) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedErrors := by
  have fluxClaim := atomClaim context .fluxOpen .fluxDependenceOpen
    (by rfl) fluxOpen
  have geometryClaim := atomClaim context .geometryOpen
    .ringStripSubstitutionOpen (by rfl) geometryOpen
  have tunnelingClaim := atomClaim context .tunnelingOpen .tunnelingEffectsOpen
    (by rfl) tunnelingOpen
  have thermalClaim := atomClaim context .thermalProposal
    .thermalActivationProposal (by rfl) ⟨thermalProposal, speculative⟩
  have correctionClaim := atomClaim context .correctionCalculation
    .resistanceCorrectionCalculation (by rfl)
      ⟨normalResistance, correction, correctionFormula⟩
  have stepsSound :
      argument.StepsSound context.interpretAtom errorRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.retainFluxOpen, .retainGeometryOpen, .retainTunnelingOpen,
        .stateThermalProposal, .calculateResistanceCorrection,
        .deriveErrorResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .retainFluxOpen
        .fluxOpen (by decide) fluxClaim
    · exact certifyPremiseFreeStep context .retainGeometryOpen
        .geometryOpen (by decide) geometryClaim
    · exact certifyPremiseFreeStep context .retainTunnelingOpen
        .tunnelingOpen (by decide) tunnelingClaim
    · exact certifyPremiseFreeStep context .stateThermalProposal
        .thermalProposal (by decide) thermalClaim
    · exact certifyPremiseFreeStep context .calculateResistanceCorrection
        .correctionCalculation (by decide) correctionClaim
    · apply certifyPremiseAwareStep context .deriveErrorResult
        [.fluxOpen, .geometryOpen, .tunnelingOpen, .thermalProposal,
          .correctionCalculation] .errorResult (by decide)
      intro premises
      have selectedFlux := atomOfPremise context
        [.fluxOpen, .geometryOpen, .tunnelingOpen, .thermalProposal,
          .correctionCalculation]
        premises .fluxOpen .fluxDependenceOpen (by simp) (by rfl)
      have selectedGeometry := atomOfPremise context
        [.fluxOpen, .geometryOpen, .tunnelingOpen, .thermalProposal,
          .correctionCalculation]
        premises .geometryOpen .ringStripSubstitutionOpen (by simp) (by rfl)
      have selectedTunneling := atomOfPremise context
        [.fluxOpen, .geometryOpen, .tunnelingOpen, .thermalProposal,
          .correctionCalculation]
        premises .tunnelingOpen .tunnelingEffectsOpen (by simp) (by rfl)
      have selectedThermal := atomOfPremise context
        [.fluxOpen, .geometryOpen, .tunnelingOpen, .thermalProposal,
          .correctionCalculation]
        premises .thermalProposal .thermalActivationProposal
          (by simp) (by rfl)
      have selectedCorrection := atomOfPremise context
        [.fluxOpen, .geometryOpen, .tunnelingOpen, .thermalProposal,
          .correctionCalculation]
        premises .correctionCalculation .resistanceCorrectionCalculation
          (by simp) (by rfl)
      exact atomClaim context .errorResult .qualifiedErrorAssessment
        (by rfl)
        ⟨selectedFlux, selectedGeometry, selectedTunneling,
          selectedThermal.1, selectedCorrection.1, selectedCorrection.2,
          selectedThermal.2⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds errorRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .qualifiedErrors errorRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem complete_paper_route_is_semantically_realized
    (context : SemanticContext T)
    (currentCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .currentAndPhaseRigidity)
    (idealCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .idealFluxTransfer)
    (dirtyCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dirtyInteractingQuantization)
    (edgeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .edgeEquilibration)
    (errorCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .qualifiedErrors) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completePaper := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom [.deriveCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareStep context .deriveCompleteResult
      [.currentResult, .idealResult, .quantizedTransfer,
        .quantizedConductance, .edgeResult, .errorResult]
        .completeResult (by decide)
    intro premises
    have selectedCurrent := atomOfPremise context
      [.currentResult, .idealResult, .quantizedTransfer,
        .quantizedConductance, .edgeResult, .errorResult]
      premises .currentResult .currentPhaseRigidityResult (by simp) (by rfl)
    have selectedIdeal := atomOfPremise context
      [.currentResult, .idealResult, .quantizedTransfer,
        .quantizedConductance, .edgeResult, .errorResult]
      premises .idealResult .idealFluxTransferResult (by simp) (by rfl)
    have selectedTransport := atomOfPremise context
      [.currentResult, .idealResult, .quantizedTransfer,
        .quantizedConductance, .edgeResult, .errorResult]
      premises .quantizedTransfer .quantizedChargeTransfer
        (by simp) (by rfl)
    have selectedConductance := atomOfPremise context
      [.currentResult, .idealResult, .quantizedTransfer,
        .quantizedConductance, .edgeResult, .errorResult]
      premises .quantizedConductance .quantizedHallConductance
        (by simp) (by rfl)
    have selectedEdge := atomOfPremise context
      [.currentResult, .idealResult, .quantizedTransfer,
        .quantizedConductance, .edgeResult, .errorResult]
      premises .edgeResult .edgeAssessment (by simp) (by rfl)
    have selectedErrors := atomOfPremise context
      [.currentResult, .idealResult, .quantizedTransfer,
        .quantizedConductance, .edgeResult, .errorResult]
      premises .errorResult .qualifiedErrorAssessment (by simp) (by rfl)
    exact atomClaim context .completeResult .completePaperResult (by rfl)
      (context.framework.independent_routes_establish_complete_laughlin_result
        selectedCurrent selectedIdeal selectedTransport selectedConductance
          selectedEdge selectedErrors)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.currentAndPhaseRigidity, .idealFluxTransfer,
        .dirtyInteractingQuantization, .edgeEquilibration, .qualifiedErrors]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact currentCertificate
    · exact idealCertificate
    · exact dirtyCertificate
    · exact edgeCertificate
    · exact errorCertificate
  exact certifyRoute context .completePaper completeRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (loopSetup : context.framework.LoopMobilityGapSetup)
    (currentCalculation : context.framework.CurrentPhaseRigidityCalculation)
    (idealValid : context.framework.validity.validAt
      context.framework.selectedDescription context.framework.idealRegime)
    (idealHamiltonian :
      context.framework.idealEffectiveMassHamiltonianSelectedAt
        context.framework.fluxHamiltonianFamily context.framework.loopSystem
          context.framework.idealRegime)
    (idealFormula : context.framework.SelectedIdealStateCenterEnergyFormulaAt)
    (idealCalculation : context.framework.IdealFluxTransferCalculation)
    (following : context.framework.MobilityGapAdiabaticFollowingCalculation)
    (transport : context.framework.FluxIntegratedChargeTransferCalculation)
    (index : context.framework.GaugeReturnIntegerTransferCalculation)
    (correspondence : context.framework.ChargeIndexCorrespondenceCalculation)
    (currentLaw : context.framework.integerTransferYieldsHallCurrentLawAt
      context.framework.transferredElectronNumber
        context.framework.electronChargeUnit context.framework.edgePotentialDrop
          context.framework.totalLoopCurrent context.framework.bulkRegime)
    (conductanceBridge :
      context.framework.QuantizedTransferToHallConductanceCalculation)
    (edgeGap : context.framework.edgeGapCollapsesAt
      context.framework.loopSystem context.framework.edgeRegime)
    (thermalization :
      context.framework.injectedParticlesThermalizeAtLocalFermiLevelAt
        context.framework.loopSystem context.framework.edgeRegime)
    (derivatives :
      context.framework.isothermalFluxDerivativeMatchesBulkAdiabaticDerivativeAt
        context.framework.loopSystem context.framework.fluxHamiltonianFamily
          context.framework.edgeRegime)
    (edgeCalculation : context.framework.EdgeEquilibrationCalculation)
    (fluxOpen : context.framework.possibleFluxDependenceUnresolvedAt
      context.framework.loopSystem context.framework.bulkRegime)
    (geometryOpen : context.framework.ringToStripSubstitutionUnresolvedAt
      context.framework.loopSystem context.framework.stripSystem
        context.framework.bulkRegime)
    (tunnelingOpen : context.framework.tunnelingEffectsUnresolvedAt
      context.framework.loopSystem context.framework.bulkRegime)
    (thermalProposal :
      context.framework.thermalActivationToMobilityEdgeProposedAt
        context.framework.loopSystem context.framework.finiteTemperatureRegime)
    (normalResistance : context.framework.finiteNormalResistanceCalculatedAt
      context.framework.normalResistance
        context.framework.finiteTemperatureRegime)
    (correction : context.framework.hallResistanceCorrectionCalculatedAt
      context.framework.normalResistance
        context.framework.hallResistanceCorrection
          context.framework.finiteTemperatureRegime)
    (correctionFormula :
      context.framework.SelectedHallResistanceCorrectionFormulaAt)
    (speculative : context.framework.dominantThermalErrorClaimIsSpeculativeAt
      context.framework.loopSystem context.framework.finiteTemperatureRegime) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have currentCertificate :=
    current_and_phase_rigidity_route_is_semantically_realized
      context loopSetup currentCalculation
  have idealCertificate :=
    ideal_flux_transfer_route_is_semantically_realized
      context idealValid idealHamiltonian idealFormula idealCalculation
  have dirtyCertificate :=
    dirty_interacting_quantization_route_is_semantically_realized
      context currentCertificate idealCertificate following transport index
        correspondence currentLaw conductanceBridge
  have edgeCertificate :=
    edge_equilibration_route_is_semantically_realized
      context dirtyCertificate currentCertificate idealCertificate edgeGap
        thermalization derivatives edgeCalculation
  have errorCertificate :=
    qualified_error_route_is_semantically_realized
      context fluxOpen geometryOpen tunnelingOpen thermalProposal
        normalResistance correction correctionFormula speculative
  have completeCertificate :=
    complete_paper_route_is_semantically_realized
      context currentCertificate idealCertificate dirtyCertificate
        edgeCertificate errorCertificate
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.currentAndPhaseRigidity, .idealFluxTransfer,
      .dirtyInteractingQuantization, .edgeEquilibration,
      .qualifiedErrors, .completePaper]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact currentCertificate
  · exact idealCertificate
  · exact dirtyCertificate
  · exact edgeCertificate
  · exact errorCertificate
  · exact completeCertificate

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (loopSetup : context.framework.LoopMobilityGapSetup)
    (currentCalculation : context.framework.CurrentPhaseRigidityCalculation)
    (idealValid : context.framework.validity.validAt
      context.framework.selectedDescription context.framework.idealRegime)
    (idealHamiltonian :
      context.framework.idealEffectiveMassHamiltonianSelectedAt
        context.framework.fluxHamiltonianFamily context.framework.loopSystem
          context.framework.idealRegime)
    (idealFormula : context.framework.SelectedIdealStateCenterEnergyFormulaAt)
    (idealCalculation : context.framework.IdealFluxTransferCalculation)
    (following : context.framework.MobilityGapAdiabaticFollowingCalculation)
    (transport : context.framework.FluxIntegratedChargeTransferCalculation)
    (index : context.framework.GaugeReturnIntegerTransferCalculation)
    (correspondence : context.framework.ChargeIndexCorrespondenceCalculation)
    (currentLaw : context.framework.integerTransferYieldsHallCurrentLawAt
      context.framework.transferredElectronNumber
        context.framework.electronChargeUnit context.framework.edgePotentialDrop
          context.framework.totalLoopCurrent context.framework.bulkRegime)
    (conductanceBridge :
      context.framework.QuantizedTransferToHallConductanceCalculation)
    (edgeGap : context.framework.edgeGapCollapsesAt
      context.framework.loopSystem context.framework.edgeRegime)
    (thermalization :
      context.framework.injectedParticlesThermalizeAtLocalFermiLevelAt
        context.framework.loopSystem context.framework.edgeRegime)
    (derivatives :
      context.framework.isothermalFluxDerivativeMatchesBulkAdiabaticDerivativeAt
        context.framework.loopSystem context.framework.fluxHamiltonianFamily
          context.framework.edgeRegime)
    (edgeCalculation : context.framework.EdgeEquilibrationCalculation)
    (fluxOpen : context.framework.possibleFluxDependenceUnresolvedAt
      context.framework.loopSystem context.framework.bulkRegime)
    (geometryOpen : context.framework.ringToStripSubstitutionUnresolvedAt
      context.framework.loopSystem context.framework.stripSystem
        context.framework.bulkRegime)
    (tunnelingOpen : context.framework.tunnelingEffectsUnresolvedAt
      context.framework.loopSystem context.framework.bulkRegime)
    (thermalProposal :
      context.framework.thermalActivationToMobilityEdgeProposedAt
        context.framework.loopSystem context.framework.finiteTemperatureRegime)
    (normalResistance : context.framework.finiteNormalResistanceCalculatedAt
      context.framework.normalResistance
        context.framework.finiteTemperatureRegime)
    (correction : context.framework.hallResistanceCorrectionCalculatedAt
      context.framework.normalResistance
        context.framework.hallResistanceCorrection
          context.framework.finiteTemperatureRegime)
    (correctionFormula :
      context.framework.SelectedHallResistanceCorrectionFormulaAt)
    (speculative : context.framework.dominantThermalErrorClaimIsSpeculativeAt
      context.framework.loopSystem context.framework.finiteTemperatureRegime) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds :=
  all_routes_are_semantically_realizable context loopSetup currentCalculation
    idealValid idealHamiltonian idealFormula idealCalculation following
      transport index correspondence currentLaw conductanceBridge edgeGap
        thermalization derivatives edgeCalculation fluxOpen geometryOpen
          tunnelingOpen thermalProposal normalResistance correction
            correctionFormula speculative

end SemanticContext

end PhysicsLogic.Papers.LaughlinHall1981
