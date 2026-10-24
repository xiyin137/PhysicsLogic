import PhysicsLogic.Papers.Laughlin1983
import PhysicsLogic.Papers.Laughlin1983.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Laughlin 1983

Every source-map atom is interpreted in paper-local quantum Hall semantics,
and every declared route has a checked semantic realization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Laughlin1983

open PhysicsLogic.Logic
open PhysicsLogic.Framework

universe u

structure SemanticContext (T : LaughlinTypes) where
  framework : QuantumHallFramework T

namespace SemanticContext

variable {T : LaughlinTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .trialStateSetup =>
      context.framework.TrialStateSetup
  | .trialStateCalculation =>
      context.framework.TrialStateCalculation
  | .monomialPairFactor =>
      context.framework.pairFactorIsMonomialOfDegree
        context.framework.selectedPairFactor context.framework.exponent
  | .jastrowStateIdentity =>
      context.framework.selectedGroundState =
        context.framework.jastrowState context.framework.exponent
  | .equationSixWavefunction =>
      context.framework.selectedEquationSixWavefunctionValueAt
  | .antisymmetricFillingCandidate =>
      context.framework.fermionicAntisymmetric
          context.framework.selectedGroundState ∧
        context.framework.stateAtFillingDenominator
            context.framework.selectedGroundState
              context.framework.exponent ∧
          context.framework.variationalGroundStateCandidate
            context.framework.selectedGroundState
              context.framework.electronGas
  | .finiteSystemEvidenceSetup =>
      context.framework.FiniteSystemEvidenceSetup
  | .smallSystemCalculation =>
      context.framework.SmallSystemDiagonalizationCalculation
  | .plasmaEnergyEvidenceSetup =>
      context.framework.PlasmaEnergyEvidenceSetup
  | .plasmaEnergyCalculation =>
      context.framework.PlasmaEnergySupportCalculation
  | .independentEvidenceSetup =>
      context.framework.independentEvidence
          context.framework.smallSystemEvidence
            context.framework.plasmaEnergyEvidence ∧
        context.framework.smallSystemEvidence ≠
          context.framework.plasmaEnergyEvidence
  | .robustVariationalSupport =>
      context.framework.toRobustEvidenceContext.RobustlySupports
        context.framework.selectedGroundState
          context.framework.finiteSystemRegime
  | .plasmaAnalogyCalculation =>
      context.framework.PlasmaAnalogyCalculation
  | .boltzmannPlasmaMapping =>
      context.framework.PlasmaMappingResult
  | .plasmaFluidAssessment =>
      context.framework.PlasmaFluidAssessment
  | .plasmaFluidPhase =>
      context.framework.plasmaInFluidPhase
        context.framework.selectedPlasma
  | .plasmaQuantumBridge =>
      context.framework.PlasmaToQuantumFluidBridge
  | .uniformQuantumFluid =>
      context.framework.electronicDensityUniform
          context.framework.selectedGroundState ∧
        context.framework.electronicFluidState
          context.framework.selectedGroundState
  | .fluxInsertionSetup =>
      context.framework.FluxInsertionSetup
  | .fluxInsertionCalculation =>
      context.framework.FluxInsertionCalculation
  | .quasiholeAndPhantomInsertion =>
      context.framework.quasiholeState =
          context.framework.quasiholeDeformation
            context.framework.selectedGroundState
              context.framework.insertionPoint ∧
        context.framework.fluxInsertionActsOnEveryOrbital
            context.framework.insertedFlux
              context.framework.selectedGroundState
                context.framework.quasiholeState ∧
          context.framework.excitationRepresentedBy
              context.framework.quasihole
                context.framework.quasiholeState ∧
            context.framework.phantomChargeInsertedAt
              context.framework.selectedPlasma
                context.framework.insertionPoint
  | .completeScreening =>
      context.framework.plasmaCompletelyScreensAt
        context.framework.selectedPlasma context.framework.insertionPoint
  | .screeningChargeCalculation =>
      context.framework.ScreeningFractionalChargeCalculation
  | .screeningFractionalCharge =>
      context.framework.FractionalChargeSectorAt
        context.framework.quasihole context.framework.bulkRegime
  | .stateCountingInputs =>
      context.framework.admissibleExcitation
          context.framework.quasihole context.framework.bulkRegime ∧
        context.framework.fluxInsertionMovesFluidByOneOrbital
          context.framework.insertedFlux context.framework.selectedGroundState
  | .stateCountingSetup =>
      context.framework.admissibleExcitation
          context.framework.quasihole context.framework.bulkRegime ∧
        context.framework.stateAtFillingDenominator
            context.framework.selectedGroundState
              context.framework.exponent ∧
          context.framework.fluxInsertionMovesFluidByOneOrbital
            context.framework.insertedFlux
              context.framework.selectedGroundState
  | .stateCountingCalculation =>
      context.framework.StateCountingFractionalChargeCalculation
  | .countingFractionalCharge =>
      context.framework.FractionalChargeSectorAt
        context.framework.quasihole context.framework.bulkRegime
  | .quasielectronApproximationSetup =>
      context.framework.QuasielectronApproximationSetup
  | .quasielectronChargeCalculation =>
      context.framework.QuasielectronFractionalChargeCalculation
  | .quasielectronFractionalCharge =>
      context.framework.FractionalChargeSectorAt
        context.framework.quasielelectron context.framework.bulkRegime
  | .chargeRouteAgreement =>
      ∃ screeningCharge countingCharge,
        ((context.framework.excitationChargeContext
          context.framework.quasihole context.framework.bulkRegime)
          |>.OccupiesChargeSectorAt
            context.framework.quasihole screeningCharge
              context.framework.bulkRegime) ∧
          ((context.framework.excitationChargeContext
            context.framework.quasihole context.framework.bulkRegime)
            |>.OccupiesChargeSectorAt
              context.framework.quasihole countingCharge
                context.framework.bulkRegime) ∧
            screeningCharge = countingCharge ∧
              (context.framework.exponent : Real) * screeningCharge =
                context.framework.electronChargeMagnitude
  | .excitationAlgebraSetup =>
      context.framework.ExcitationAlgebraSetup
  | .excitationAlgebraCalculation =>
      context.framework.ExcitationAlgebraCalculation
  | .stateSpaceGeneration =>
      context.framework.operatorsGenerateEntireStateSpace
          context.framework.selectedCreationOperator ∧
        context.framework.independentParticleCreationOperator
          context.framework.selectedCreationOperator
  | .compressionInputs =>
      context.framework.compressionEquivalentToExcitationInjection
          context.framework.selectedGroundState ∧
        context.framework.finiteExcitationCreationEnergy
          context.framework.quasihole
  | .compressionAndGapSetup =>
      context.framework.electronicFluidState
          context.framework.selectedGroundState ∧
        context.framework.compressionEquivalentToExcitationInjection
            context.framework.selectedGroundState ∧
          context.framework.finiteExcitationCreationEnergy
            context.framework.quasihole
  | .incompressibilityTransportCalculation =>
      context.framework.IncompressibilityTransportCalculation
  | .gappedCompressionAndLosslessTransport =>
      context.framework.incompressibleQuantumFluid
          context.framework.selectedGroundState ∧
        context.framework.longWavelengthCompressionModeGapped
            context.framework.selectedGroundState ∧
          context.framework.zeroTemperatureResistiveLossAbsent
          context.framework.selectedGroundState
  | .chargePreservedUnderLocalization =>
      context.framework.ChargeMagnitudePreservedUnderLocalization
  | .localizedAdmissibility =>
      context.framework.admissibleExcitation
        context.framework.quasihole context.framework.localizedBandRegime
  | .localizedFractionalCharge =>
      context.framework.FractionalChargeSectorAt
        context.framework.quasihole context.framework.localizedBandRegime
  | .impurityLocalization =>
      context.framework.impurityBandLocalizesExtraExcitations
        context.framework.localizedBandRegime
  | .gaugeChargeConductanceRelation =>
      context.framework.gaugeInvarianceRelatesChargeAndConductance
        context.framework.localizedBandRegime
  | .hallPlateauCalculation =>
      context.framework.HallPlateauCalculation
  | .fractionalHallPlateau =>
      context.framework.smallDensityVariationLeavesConductanceFixed
          context.framework.localizedBandRegime ∧
        (context.framework.exponent : Real) *
            context.framework.hallConductance =
          context.framework.conductanceQuantum
  | .paperScopeAssessment =>
      context.framework.PaperScopeAssessment
  | .qualifiedScope =>
      context.framework.quasielelectronRepresentationApproximate
          context.framework.quasielelectronState ∧
        ¬context.framework.exactCrystallizationPointDetermined
            context.framework.electronGas ∧
          ¬context.framework.arbitraryDisorderPreservesHallEffect
            context.framework.electronGas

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

/--
The Boltzmann-plasma source atom retains Laughlin's literal equations
(7)-(8) rather than only the abstract OCP mapping predicates.
-/
theorem
    boltzmann_plasma_mapping_atom_retains_equations_seven_and_eight
    (context : SemanticContext T)
    (mapping : context.interpretAtom .boltzmannPlasmaMapping) :
    context.framework.EquationsSevenAndEightPlasmaFormulaAt := by
  change context.framework.PlasmaMappingResult at mapping
  exact
    context.framework
      |>.plasma_mapping_result_retains_equations_seven_and_eight mapping

private theorem atomClaim
    (context : SemanticContext T) (id : ClaimId) (atom : Atom)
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

theorem trial_state_construction_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.TrialStateSetup)
    (calculation : context.framework.TrialStateCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .trialStateConstruction := by
  have setupClaim := atomClaim context .trialSetup .trialStateSetup
    (by rfl) setup
  have calculationClaim := atomClaim context .trialCalculation
    .trialStateCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom trialStateRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateTrialSetup, .supplyTrialCalculation, .deriveMonomialFactor,
        .deriveJastrowIdentity, .deriveEquationSixWavefunction,
        .deriveAntisymmetricFilling]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateTrialSetup
        .trialSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyTrialCalculation
        .trialCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveMonomialFactor
        [.trialSetup, .trialCalculation] .monomialFactor
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.trialSetup, .trialCalculation] premises .trialSetup
          .trialStateSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.trialSetup, .trialCalculation] premises .trialCalculation
          .trialStateCalculation (by simp) (by rfl)
      exact atomClaim context .monomialFactor .monomialPairFactor
        (by rfl) (calculationFromPremises setupFromPremises).1
    · apply certifyPremiseAwareStep context .deriveJastrowIdentity
        [.trialSetup, .trialCalculation] .jastrowIdentity
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.trialSetup, .trialCalculation] premises .trialSetup
          .trialStateSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.trialSetup, .trialCalculation] premises .trialCalculation
          .trialStateCalculation (by simp) (by rfl)
      exact atomClaim context .jastrowIdentity .jastrowStateIdentity
        (by rfl) (calculationFromPremises setupFromPremises).2.1
    · apply certifyPremiseAwareStep context .deriveEquationSixWavefunction
        [.trialSetup, .trialCalculation] .wavefunctionFormula
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.trialSetup, .trialCalculation] premises .trialSetup
          .trialStateSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.trialSetup, .trialCalculation] premises .trialCalculation
          .trialStateCalculation (by simp) (by rfl)
      exact atomClaim context .wavefunctionFormula .equationSixWavefunction
        (by rfl) (calculationFromPremises setupFromPremises).2.2.1
    · apply certifyPremiseAwareStep context .deriveAntisymmetricFilling
        [.trialSetup, .trialCalculation] .antisymmetricFilling
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.trialSetup, .trialCalculation] premises .trialSetup
          .trialStateSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.trialSetup, .trialCalculation] premises .trialCalculation
          .trialStateCalculation (by simp) (by rfl)
      have result := calculationFromPremises setupFromPremises
      exact atomClaim context .antisymmetricFilling
        .antisymmetricFillingCandidate (by rfl)
          ⟨result.2.2.2.1, result.2.2.2.2.1,
            result.2.2.2.2.2⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds trialStateRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .trialStateConstruction trialStateRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem variational_support_route_is_semantically_realized
    (context : SemanticContext T)
    (finiteSetup : context.framework.FiniteSystemEvidenceSetup)
    (energySetup : context.framework.PlasmaEnergyEvidenceSetup)
    (finiteCalculation :
      context.framework.SmallSystemDiagonalizationCalculation)
    (energyCalculation :
      context.framework.PlasmaEnergySupportCalculation)
    (independent :
      context.framework.independentEvidence
        context.framework.smallSystemEvidence
          context.framework.plasmaEnergyEvidence)
    (distinct :
      context.framework.smallSystemEvidence ≠
        context.framework.plasmaEnergyEvidence) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .variationalSupport := by
  have finiteSetupClaim := atomClaim context .finiteEvidence
    .finiteSystemEvidenceSetup (by rfl) finiteSetup
  have finiteCalculationClaim := atomClaim context
    .diagonalizationCalculation .smallSystemCalculation
      (by rfl) finiteCalculation
  have energySetupClaim := atomClaim context .energyEvidence
    .plasmaEnergyEvidenceSetup (by rfl) energySetup
  have energyCalculationClaim := atomClaim context .energyCalculation
    .plasmaEnergyCalculation (by rfl) energyCalculation
  have evidenceClaim := atomClaim context .evidenceIndependence
    .independentEvidenceSetup (by rfl) ⟨independent, distinct⟩
  have stepsSound :
      argument.StepsSound
        context.interpretAtom variationalSupportRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFiniteEvidence, .supplyDiagonalizationCalculation,
        .stateEnergyEvidence, .supplyEnergyCalculation,
        .stateEvidenceIndependence,
        .deriveRobustSupport]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateFiniteEvidence
        .finiteEvidence (by decide) finiteSetupClaim
    · exact certifyPremiseFreeStep context
        .supplyDiagonalizationCalculation .diagonalizationCalculation
          (by decide) finiteCalculationClaim
    · exact certifyPremiseFreeStep context .stateEnergyEvidence
        .energyEvidence (by decide) energySetupClaim
    · exact certifyPremiseFreeStep context .supplyEnergyCalculation
        .energyCalculation (by decide) energyCalculationClaim
    · exact certifyPremiseFreeStep context .stateEvidenceIndependence
        .evidenceIndependence (by decide) evidenceClaim
    · apply certifyPremiseAwareStep context .deriveRobustSupport
        [.finiteEvidence, .diagonalizationCalculation, .energyEvidence,
          .energyCalculation, .evidenceIndependence]
          .robustSupport (by decide)
      intro premises
      have finiteSetupFromPremises := atomOfPremise context
        [.finiteEvidence, .diagonalizationCalculation, .energyEvidence,
          .energyCalculation, .evidenceIndependence]
          premises .finiteEvidence .finiteSystemEvidenceSetup
            (by simp) (by rfl)
      have finiteCalculationFromPremises := atomOfPremise context
        [.finiteEvidence, .diagonalizationCalculation, .energyEvidence,
          .energyCalculation, .evidenceIndependence]
          premises .diagonalizationCalculation .smallSystemCalculation
            (by simp) (by rfl)
      have energySetupFromPremises := atomOfPremise context
        [.finiteEvidence, .diagonalizationCalculation, .energyEvidence,
          .energyCalculation, .evidenceIndependence]
          premises .energyEvidence .plasmaEnergyEvidenceSetup
            (by simp) (by rfl)
      have energyCalculationFromPremises := atomOfPremise context
        [.finiteEvidence, .diagonalizationCalculation, .energyEvidence,
          .energyCalculation, .evidenceIndependence]
          premises .energyCalculation .plasmaEnergyCalculation
            (by simp) (by rfl)
      have evidenceFromPremises := atomOfPremise context
        [.finiteEvidence, .diagonalizationCalculation, .energyEvidence,
          .energyCalculation, .evidenceIndependence]
          premises .evidenceIndependence .independentEvidenceSetup
            (by simp) (by rfl)
      exact atomClaim context .robustSupport .robustVariationalSupport
        (by rfl)
        (context.framework
          |>.independent_diagonalization_and_energy_routes_robustly_support_trial_state
            finiteSetupFromPremises energySetupFromPremises
              finiteCalculationFromPremises energyCalculationFromPremises
                evidenceFromPremises.1 evidenceFromPremises.2)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds variationalSupportRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .variationalSupport variationalSupportRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem plasma_fluid_route_is_semantically_realized
    (context : SemanticContext T)
    (trialCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .trialStateConstruction)
    (analogy : context.framework.PlasmaAnalogyCalculation)
    (fluidAssessment : context.framework.PlasmaFluidAssessment)
    (bridge : context.framework.PlasmaToQuantumFluidBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .plasmaFluid := by
  have calculationClaim := atomClaim context .plasmaCalculation
    .plasmaAnalogyCalculation (by rfl) analogy
  have assessmentClaim := atomClaim context .fluidAssessment
    .plasmaFluidAssessment (by rfl) fluidAssessment
  have bridgeClaim := atomClaim context .quantumBridge
    .plasmaQuantumBridge (by rfl) bridge
  have stepsSound :
      argument.StepsSound context.interpretAtom plasmaFluidRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyPlasmaCalculation, .derivePlasmaMapping,
        .supplyFluidAssessment, .deriveFluidPhase, .stateQuantumBridge,
        .deriveUniformQuantumFluid]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyPlasmaCalculation
        .plasmaCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .derivePlasmaMapping
        [.jastrowIdentity, .wavefunctionFormula, .plasmaCalculation]
          .plasmaMapping
          (by decide)
      intro premises
      have identityFromPremises := atomOfPremise context
        [.jastrowIdentity, .wavefunctionFormula, .plasmaCalculation]
          premises .jastrowIdentity .jastrowStateIdentity
            (by simp) (by rfl)
      have wavefunctionFromPremises := atomOfPremise context
        [.jastrowIdentity, .wavefunctionFormula, .plasmaCalculation]
          premises .wavefunctionFormula .equationSixWavefunction
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.jastrowIdentity, .wavefunctionFormula, .plasmaCalculation]
          premises .plasmaCalculation .plasmaAnalogyCalculation
            (by simp) (by rfl)
      exact atomClaim context .plasmaMapping .boltzmannPlasmaMapping
        (by rfl)
        (calculationFromPremises identityFromPremises
          wavefunctionFromPremises)
    · exact certifyPremiseFreeStep context .supplyFluidAssessment
        .fluidAssessment (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context .deriveFluidPhase
        [.plasmaMapping, .fluidAssessment] .fluidPhase
          (by decide)
      intro premises
      have mappingFromPremises := atomOfPremise context
        [.plasmaMapping, .fluidAssessment] premises .plasmaMapping
          .boltzmannPlasmaMapping (by simp) (by rfl)
      have assessmentFromPremises := atomOfPremise context
        [.plasmaMapping, .fluidAssessment] premises .fluidAssessment
          .plasmaFluidAssessment (by simp) (by rfl)
      exact atomClaim context .fluidPhase .plasmaFluidPhase
        (by rfl)
        (assessmentFromPremises mappingFromPremises.2.1
          mappingFromPremises.2.2.1)
    · exact certifyPremiseFreeStep context .stateQuantumBridge
        .quantumBridge (by decide) bridgeClaim
    · apply certifyPremiseAwareStep context .deriveUniformQuantumFluid
        [.plasmaMapping, .fluidPhase, .quantumBridge]
          .quantumFluid (by decide)
      intro premises
      have mappingFromPremises := atomOfPremise context
        [.plasmaMapping, .fluidPhase, .quantumBridge]
          premises .plasmaMapping .boltzmannPlasmaMapping
            (by simp) (by rfl)
      have fluidFromPremises := atomOfPremise context
        [.plasmaMapping, .fluidPhase, .quantumBridge]
          premises .fluidPhase .plasmaFluidPhase (by simp) (by rfl)
      have bridgeFromPremises := atomOfPremise context
        [.plasmaMapping, .fluidPhase, .quantumBridge]
          premises .quantumBridge .plasmaQuantumBridge (by simp) (by rfl)
      exact atomClaim context .quantumFluid .uniformQuantumFluid
        (by rfl)
        (bridgeFromPremises mappingFromPremises.1
          mappingFromPremises.2.2.2.1 fluidFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds plasmaFluidRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.trialStateConstruction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact trialCertificate
  exact certifyRoute context .plasmaFluid plasmaFluidRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem screening_fractional_charge_route_is_semantically_realized
    (context : SemanticContext T)
    (trialCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .trialStateConstruction)
    (plasmaCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .plasmaFluid)
    (fluxSetup : context.framework.FluxInsertionSetup)
    (fluxCalculation : context.framework.FluxInsertionCalculation)
    (screening :
      context.framework.plasmaCompletelyScreensAt
        context.framework.selectedPlasma context.framework.insertionPoint)
    (chargeCalculation :
      context.framework.ScreeningFractionalChargeCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .screeningFractionalCharge := by
  have setupClaim := atomClaim context .fluxSetup .fluxInsertionSetup
    (by rfl) fluxSetup
  have calculationClaim := atomClaim context .fluxCalculation
    .fluxInsertionCalculation (by rfl) fluxCalculation
  have screeningClaim := atomClaim context .screening .completeScreening
    (by rfl) screening
  have chargeCalculationClaim := atomClaim context .screeningCalculation
    .screeningChargeCalculation (by rfl) chargeCalculation
  have stepsSound :
      argument.StepsSound
        context.interpretAtom screeningChargeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFluxSetup, .supplyFluxCalculation,
        .deriveQuasiholeInsertion, .stateCompleteScreening,
        .supplyScreeningCalculation, .deriveScreeningCharge]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateFluxSetup
        .fluxSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyFluxCalculation
        .fluxCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveQuasiholeInsertion
        [.fluxSetup, .fluxCalculation] .quasiholeInsertion
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.fluxSetup, .fluxCalculation] premises .fluxSetup
          .fluxInsertionSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.fluxSetup, .fluxCalculation] premises .fluxCalculation
          .fluxInsertionCalculation (by simp) (by rfl)
      exact atomClaim context .quasiholeInsertion
        .quasiholeAndPhantomInsertion (by rfl)
        (calculationFromPremises setupFromPremises)
    · exact certifyPremiseFreeStep context .stateCompleteScreening
        .screening (by decide) screeningClaim
    · exact certifyPremiseFreeStep context .supplyScreeningCalculation
        .screeningCalculation (by decide) chargeCalculationClaim
    · apply certifyPremiseAwareStep context .deriveScreeningCharge
        [.fluxSetup, .plasmaMapping, .quasiholeInsertion, .screening,
          .screeningCalculation] .screeningCharge
            (by decide)
      intro premises
      have fluxSetupFromPremises := atomOfPremise context
        [.fluxSetup, .plasmaMapping, .quasiholeInsertion, .screening,
          .screeningCalculation]
          premises .fluxSetup .fluxInsertionSetup (by simp) (by rfl)
      have mappingFromPremises := atomOfPremise context
        [.fluxSetup, .plasmaMapping, .quasiholeInsertion, .screening,
          .screeningCalculation]
          premises .plasmaMapping .boltzmannPlasmaMapping
            (by simp) (by rfl)
      have insertionFromPremises := atomOfPremise context
        [.fluxSetup, .plasmaMapping, .quasiholeInsertion, .screening,
          .screeningCalculation]
          premises .quasiholeInsertion .quasiholeAndPhantomInsertion
            (by simp) (by rfl)
      have screeningFromPremises := atomOfPremise context
        [.fluxSetup, .plasmaMapping, .quasiholeInsertion, .screening,
          .screeningCalculation]
          premises .screening .completeScreening (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.fluxSetup, .plasmaMapping, .quasiholeInsertion, .screening,
          .screeningCalculation]
          premises .screeningCalculation .screeningChargeCalculation
            (by simp) (by rfl)
      have chargeEquation :=
        calculationFromPremises mappingFromPremises.1
          mappingFromPremises.2.1 mappingFromPremises.2.2.1
            insertionFromPremises.2.2.2 screeningFromPremises
              insertionFromPremises.2.2.1
      have established :=
        context.framework.admissible_excitation_establishes_charge_assignment
          fluxSetupFromPremises.2
      have sector :=
        ChargeAssignmentContext.established_assignment_occupies_selected_charge_sector
          (context.framework.excitationChargeContext
            context.framework.quasihole context.framework.bulkRegime)
          established
      exact atomClaim context .screeningCharge .screeningFractionalCharge
        (by rfl)
        ⟨context.framework.chargeMagnitudeAt
            context.framework.quasihole context.framework.bulkRegime,
          by simpa [QuantumHallFramework.excitationChargeModel,
            QuantumHallFramework.excitationChargeContext,
            ChargeAssignmentContext.selectedModel,
            ChargeAssignmentContext.modelAt,
            ChargeAssignmentContext.ofFunction]
            using sector,
          chargeEquation⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds screeningChargeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.plasmaFluid, .trialStateConstruction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact plasmaCertificate
    · exact trialCertificate
  exact certifyRoute context .screeningFractionalCharge
    screeningChargeRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem counting_fractional_charge_route_is_semantically_realized
    (context : SemanticContext T)
    (trialCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .trialStateConstruction)
    (admissible :
      context.framework.admissibleExcitation
        context.framework.quasihole context.framework.bulkRegime)
    (orbitalShift :
      context.framework.fluxInsertionMovesFluidByOneOrbital
        context.framework.insertedFlux context.framework.selectedGroundState)
    (calculation :
      context.framework.StateCountingFractionalChargeCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .countingFractionalCharge := by
  have inputsClaim := atomClaim context .countingInputs
    .stateCountingInputs (by rfl) ⟨admissible, orbitalShift⟩
  have calculationClaim := atomClaim context .countingCalculation
    .stateCountingCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound
        context.interpretAtom countingChargeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCountingInputs, .stateCountingSetup,
        .supplyCountingCalculation,
        .deriveCountingCharge]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateCountingInputs
        .countingInputs (by decide) inputsClaim
    · apply certifyPremiseAwareStep context .stateCountingSetup
        [.antisymmetricFilling, .countingInputs] .countingSetup
          (by decide)
      intro premises
      have fillingFromPremises := atomOfPremise context
        [.antisymmetricFilling, .countingInputs]
          premises .antisymmetricFilling .antisymmetricFillingCandidate
            (by simp) (by rfl)
      have inputsFromPremises := atomOfPremise context
        [.antisymmetricFilling, .countingInputs]
          premises .countingInputs .stateCountingInputs (by simp) (by rfl)
      exact atomClaim context .countingSetup .stateCountingSetup
        (by rfl)
        ⟨inputsFromPremises.1, fillingFromPremises.2.1,
          inputsFromPremises.2⟩
    · exact certifyPremiseFreeStep context .supplyCountingCalculation
        .countingCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveCountingCharge
        [.countingSetup, .countingCalculation] .countingCharge
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.countingSetup, .countingCalculation] premises .countingSetup
          .stateCountingSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.countingSetup, .countingCalculation]
          premises .countingCalculation .stateCountingCalculation
            (by simp) (by rfl)
      exact atomClaim context .countingCharge .countingFractionalCharge
        (by rfl)
        (context.framework
          |>.state_counting_independently_establishes_quasihole_fractional_charge
            setupFromPremises.1 setupFromPremises.2.1
              setupFromPremises.2.2 calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds countingChargeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.trialStateConstruction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact trialCertificate
  exact certifyRoute context .countingFractionalCharge countingChargeRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem quasielectron_approximation_route_is_semantically_realized
    (context : SemanticContext T)
    (trialCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .trialStateConstruction)
    (plasmaCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .plasmaFluid)
    (screeningCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .screeningFractionalCharge)
    (setup : context.framework.QuasielectronApproximationSetup)
    (calculation :
      context.framework.QuasielectronFractionalChargeCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .quasielectronApproximation := by
  have setupClaim := atomClaim context .quasielectronSetup
    .quasielectronApproximationSetup (by rfl) setup
  have calculationClaim := atomClaim context .quasielectronCalculation
    .quasielectronChargeCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom quasielectronRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateQuasielectronSetup, .supplyQuasielectronCalculation,
        .deriveQuasielectronCharge]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateQuasielectronSetup
        .quasielectronSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyQuasielectronCalculation
        .quasielectronCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveQuasielectronCharge
        [.plasmaMapping, .antisymmetricFilling, .quasielectronSetup,
          .screening, .quasielectronCalculation] .quasielectronCharge
            (by decide)
      intro premises
      have mappingFromPremises := atomOfPremise context
        [.plasmaMapping, .antisymmetricFilling, .quasielectronSetup,
          .screening, .quasielectronCalculation]
          premises .plasmaMapping .boltzmannPlasmaMapping
            (by simp) (by rfl)
      have fillingFromPremises := atomOfPremise context
        [.plasmaMapping, .antisymmetricFilling, .quasielectronSetup,
          .screening, .quasielectronCalculation]
          premises .antisymmetricFilling .antisymmetricFillingCandidate
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.plasmaMapping, .antisymmetricFilling, .quasielectronSetup,
          .screening, .quasielectronCalculation]
          premises .quasielectronSetup .quasielectronApproximationSetup
            (by simp) (by rfl)
      have screeningFromPremises := atomOfPremise context
        [.plasmaMapping, .antisymmetricFilling, .quasielectronSetup,
          .screening, .quasielectronCalculation]
          premises .screening .completeScreening (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.plasmaMapping, .antisymmetricFilling, .quasielectronSetup,
          .screening, .quasielectronCalculation]
          premises .quasielectronCalculation .quasielectronChargeCalculation
            (by simp) (by rfl)
      exact atomClaim context .quasielectronCharge
        .quasielectronFractionalCharge (by rfl)
        (context.framework
          |>.approximate_quasielectron_route_establishes_scoped_fractional_charge_sector
            mappingFromPremises screeningFromPremises
              fillingFromPremises.2.1 setupFromPremises
                calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds quasielectronRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.trialStateConstruction, .screeningFractionalCharge,
        .plasmaFluid]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact trialCertificate
    · exact screeningCertificate
    · exact plasmaCertificate
  exact certifyRoute context .quasielectronApproximation quasielectronRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem excitation_algebra_route_is_semantically_realized
    (context : SemanticContext T)
    (trialCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .trialStateConstruction)
    (setup : context.framework.ExcitationAlgebraSetup)
    (calculation : context.framework.ExcitationAlgebraCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .excitationAlgebra := by
  have setupClaim := atomClaim context .algebraSetup
    .excitationAlgebraSetup (by rfl) setup
  have calculationClaim := atomClaim context .algebraCalculation
    .excitationAlgebraCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound
        context.interpretAtom excitationAlgebraRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateAlgebraSetup, .supplyAlgebraCalculation,
        .deriveStateSpaceGeneration]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateAlgebraSetup
        .algebraSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyAlgebraCalculation
        .algebraCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveStateSpaceGeneration
        [.jastrowIdentity, .algebraSetup, .algebraCalculation]
          .stateSpaceGeneration
          (by decide)
      intro premises
      have identityFromPremises := atomOfPremise context
        [.jastrowIdentity, .algebraSetup, .algebraCalculation]
          premises .jastrowIdentity .jastrowStateIdentity
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.jastrowIdentity, .algebraSetup, .algebraCalculation]
          premises .algebraSetup .excitationAlgebraSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.jastrowIdentity, .algebraSetup, .algebraCalculation]
          premises .algebraCalculation .excitationAlgebraCalculation
            (by simp) (by rfl)
      exact atomClaim context .stateSpaceGeneration .stateSpaceGeneration
        (by rfl)
        (context.framework
          |>.symmetric_operator_algebra_generates_the_fermionic_state_space
            identityFromPremises setupFromPremises
              calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds excitationAlgebraRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.trialStateConstruction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact trialCertificate
  exact certifyRoute context .excitationAlgebra excitationAlgebraRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem transport_hall_and_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (trialCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .trialStateConstruction)
    (plasmaCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .plasmaFluid)
    (screeningCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .screeningFractionalCharge)
    (countingCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .countingFractionalCharge)
    (compression :
      context.framework.compressionEquivalentToExcitationInjection
        context.framework.selectedGroundState)
    (finiteEnergy :
      context.framework.finiteExcitationCreationEnergy
        context.framework.quasihole)
    (transportCalculation :
      context.framework.IncompressibilityTransportCalculation)
    (localizedAdmissible :
      context.framework.admissibleExcitation
        context.framework.quasihole
          context.framework.localizedBandRegime)
    (preserves :
      context.framework.ChargeMagnitudePreservedUnderLocalization)
    (localization :
      context.framework.impurityBandLocalizesExtraExcitations
        context.framework.localizedBandRegime)
    (gaugeRelation :
      context.framework.gaugeInvarianceRelatesChargeAndConductance
        context.framework.localizedBandRegime)
    (hallCalculation : context.framework.HallPlateauCalculation)
    (scope : context.framework.PaperScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .transportHallAndScope := by
  have compressionInputsClaim := atomClaim context .compressionInputs
    .compressionInputs (by rfl) ⟨compression, finiteEnergy⟩
  have transportCalculationClaim := atomClaim context .transportCalculation
    .incompressibilityTransportCalculation (by rfl) transportCalculation
  have preservationClaim := atomClaim context .chargePreservation
    .chargePreservedUnderLocalization (by rfl) preserves
  have localizedAdmissibilityClaim := atomClaim context
    .localizedAdmissibility .localizedAdmissibility
      (by rfl) localizedAdmissible
  have localizationClaim := atomClaim context .localization
    .impurityLocalization (by rfl) localization
  have gaugeClaim := atomClaim context .gaugeRelation
    .gaugeChargeConductanceRelation (by rfl) gaugeRelation
  have hallCalculationClaim := atomClaim context .hallCalculation
    .hallPlateauCalculation (by rfl) hallCalculation
  have scopeClaim := atomClaim context .scopeAssessment
    .paperScopeAssessment (by rfl) scope
  have stepsSound :
      argument.StepsSound
        context.interpretAtom transportHallScopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.deriveChargeAgreement, .stateCompressionInputs,
        .stateCompressionSetup,
        .supplyTransportCalculation, .deriveTransportConclusion,
        .stateChargePreservation, .stateLocalizedAdmissibility,
        .stateLocalizedCharge,
        .stateImpurityLocalization,
        .stateGaugeRelation, .supplyHallCalculation, .deriveHallPlateau,
        .statePaperScope, .retainQualifiedScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .deriveChargeAgreement
        [.screeningCharge, .countingCharge] .chargeAgreement
          (by decide)
      intro premises
      have screeningFromPremises := atomOfPremise context
        [.screeningCharge, .countingCharge] premises .screeningCharge
          .screeningFractionalCharge (by simp) (by rfl)
      have countingFromPremises := atomOfPremise context
        [.screeningCharge, .countingCharge] premises .countingCharge
          .countingFractionalCharge (by simp) (by rfl)
      exact atomClaim context .chargeAgreement .chargeRouteAgreement
        (by rfl)
        (context.framework
          |>.two_charge_routes_agree_on_the_selected_quasihole
            screeningFromPremises countingFromPremises)
    · exact certifyPremiseFreeStep context .stateCompressionInputs
        .compressionInputs (by decide) compressionInputsClaim
    · apply certifyPremiseAwareStep context .stateCompressionSetup
        [.quantumFluid, .compressionInputs] .compressionSetup
          (by decide)
      intro premises
      have fluidFromPremises := atomOfPremise context
        [.quantumFluid, .compressionInputs] premises .quantumFluid
          .uniformQuantumFluid (by simp) (by rfl)
      have inputsFromPremises := atomOfPremise context
        [.quantumFluid, .compressionInputs] premises .compressionInputs
          .compressionInputs (by simp) (by rfl)
      exact atomClaim context .compressionSetup .compressionAndGapSetup
        (by rfl)
        ⟨fluidFromPremises.2, inputsFromPremises.1,
          inputsFromPremises.2⟩
    · exact certifyPremiseFreeStep context .supplyTransportCalculation
        .transportCalculation (by decide) transportCalculationClaim
    · apply certifyPremiseAwareStep context .deriveTransportConclusion
        [.compressionSetup, .transportCalculation]
          .transportConclusion (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.compressionSetup, .transportCalculation] premises .compressionSetup
          .compressionAndGapSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.compressionSetup, .transportCalculation]
          premises .transportCalculation .incompressibilityTransportCalculation
            (by simp) (by rfl)
      exact atomClaim context .transportConclusion
        .gappedCompressionAndLosslessTransport (by rfl)
        (calculationFromPremises setupFromPremises.1
          setupFromPremises.2.1 setupFromPremises.2.2)
    · exact certifyPremiseFreeStep context .stateChargePreservation
        .chargePreservation (by decide) preservationClaim
    · exact certifyPremiseFreeStep context .stateLocalizedAdmissibility
        .localizedAdmissibility (by decide) localizedAdmissibilityClaim
    · apply certifyPremiseAwareStep context .stateLocalizedCharge
        [.screeningCharge, .localizedAdmissibility, .chargePreservation]
          .localizedCharge (by decide)
      intro premises
      have screeningFromPremises := atomOfPremise context
        [.screeningCharge, .localizedAdmissibility, .chargePreservation]
          premises .screeningCharge .screeningFractionalCharge
            (by simp) (by rfl)
      have admissibleFromPremises := atomOfPremise context
        [.screeningCharge, .localizedAdmissibility, .chargePreservation]
          premises .localizedAdmissibility .localizedAdmissibility
            (by simp) (by rfl)
      have preservationFromPremises := atomOfPremise context
        [.screeningCharge, .localizedAdmissibility, .chargePreservation]
          premises .chargePreservation .chargePreservedUnderLocalization
            (by simp) (by rfl)
      exact atomClaim context .localizedCharge .localizedFractionalCharge
        (by rfl)
        (context.framework
          |>.localization_transports_the_quasihole_fractional_charge_sector
            screeningFromPremises admissibleFromPremises
              preservationFromPremises)
    · exact certifyPremiseFreeStep context .stateImpurityLocalization
        .localization (by decide) localizationClaim
    · exact certifyPremiseFreeStep context .stateGaugeRelation
        .gaugeRelation (by decide) gaugeClaim
    · exact certifyPremiseFreeStep context .supplyHallCalculation
        .hallCalculation (by decide) hallCalculationClaim
    · apply certifyPremiseAwareStep context .deriveHallPlateau
        [.localizedCharge, .localization, .gaugeRelation,
          .hallCalculation] .hallPlateau (by decide)
      intro premises
      have chargeFromPremises := atomOfPremise context
        [.localizedCharge, .localization, .gaugeRelation,
          .hallCalculation]
          premises .localizedCharge .localizedFractionalCharge
            (by simp) (by rfl)
      have localizationFromPremises := atomOfPremise context
        [.localizedCharge, .localization, .gaugeRelation,
          .hallCalculation]
          premises .localization .impurityLocalization (by simp) (by rfl)
      have gaugeFromPremises := atomOfPremise context
        [.localizedCharge, .localization, .gaugeRelation,
          .hallCalculation]
          premises .gaugeRelation .gaugeChargeConductanceRelation
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.localizedCharge, .localization, .gaugeRelation,
          .hallCalculation]
          premises .hallCalculation .hallPlateauCalculation
            (by simp) (by rfl)
      exact atomClaim context .hallPlateau .fractionalHallPlateau
        (by rfl)
        (calculationFromPremises chargeFromPremises
          localizationFromPremises gaugeFromPremises)
    · exact certifyPremiseFreeStep context .statePaperScope
        .scopeAssessment (by decide) scopeClaim
    · apply certifyPremiseAwareStep context .retainQualifiedScope
        [.scopeAssessment] .scopeConclusion
          (by decide)
      intro premises
      have scopeFromPremises := atomOfPremise context
        [.scopeAssessment] premises .scopeAssessment
          .paperScopeAssessment (by simp) (by rfl)
      exact atomClaim context .scopeConclusion .qualifiedScope
        (by rfl)
        ⟨scopeFromPremises.2.1, scopeFromPremises.2.2.1,
          scopeFromPremises.2.2.2⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds transportHallScopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.plasmaFluid, .screeningFractionalCharge,
        .countingFractionalCharge, .trialStateConstruction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact plasmaCertificate
    · exact screeningCertificate
    · exact countingCertificate
    · exact trialCertificate
  exact certifyRoute context .transportHallAndScope transportHallScopeRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (trialSetup : context.framework.TrialStateSetup)
    (trialCalculation : context.framework.TrialStateCalculation)
    (finiteSetup : context.framework.FiniteSystemEvidenceSetup)
    (energySetup : context.framework.PlasmaEnergyEvidenceSetup)
    (finiteCalculation :
      context.framework.SmallSystemDiagonalizationCalculation)
    (energyCalculation :
      context.framework.PlasmaEnergySupportCalculation)
    (independent :
      context.framework.independentEvidence
        context.framework.smallSystemEvidence
          context.framework.plasmaEnergyEvidence)
    (distinct :
      context.framework.smallSystemEvidence ≠
        context.framework.plasmaEnergyEvidence)
    (analogy : context.framework.PlasmaAnalogyCalculation)
    (fluidAssessment : context.framework.PlasmaFluidAssessment)
    (bridge : context.framework.PlasmaToQuantumFluidBridge)
    (fluxSetup : context.framework.FluxInsertionSetup)
    (fluxCalculation : context.framework.FluxInsertionCalculation)
    (screening :
      context.framework.plasmaCompletelyScreensAt
        context.framework.selectedPlasma context.framework.insertionPoint)
    (screeningCalculation :
      context.framework.ScreeningFractionalChargeCalculation)
    (countingAdmissible :
      context.framework.admissibleExcitation
        context.framework.quasihole context.framework.bulkRegime)
    (orbitalShift :
      context.framework.fluxInsertionMovesFluidByOneOrbital
        context.framework.insertedFlux context.framework.selectedGroundState)
    (countingCalculation :
      context.framework.StateCountingFractionalChargeCalculation)
    (quasielectronSetup :
      context.framework.QuasielectronApproximationSetup)
    (quasielectronCalculation :
      context.framework.QuasielectronFractionalChargeCalculation)
    (algebraSetup : context.framework.ExcitationAlgebraSetup)
    (algebraCalculation : context.framework.ExcitationAlgebraCalculation)
    (compression :
      context.framework.compressionEquivalentToExcitationInjection
        context.framework.selectedGroundState)
    (finiteEnergy :
      context.framework.finiteExcitationCreationEnergy
        context.framework.quasihole)
    (transportCalculation :
      context.framework.IncompressibilityTransportCalculation)
    (localizedAdmissible :
      context.framework.admissibleExcitation
        context.framework.quasihole context.framework.localizedBandRegime)
    (preserves :
      context.framework.ChargeMagnitudePreservedUnderLocalization)
    (localization :
      context.framework.impurityBandLocalizesExtraExcitations
        context.framework.localizedBandRegime)
    (gaugeRelation :
      context.framework.gaugeInvarianceRelatesChargeAndConductance
        context.framework.localizedBandRegime)
    (hallCalculation : context.framework.HallPlateauCalculation)
    (scope : context.framework.PaperScopeAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have trialCertificate :=
    trial_state_construction_route_is_semantically_realized context
      trialSetup trialCalculation
  have supportCertificate :=
    variational_support_route_is_semantically_realized context finiteSetup
      energySetup finiteCalculation energyCalculation independent distinct
  have plasmaCertificate :=
    plasma_fluid_route_is_semantically_realized context trialCertificate
      analogy fluidAssessment bridge
  have screeningCertificate :=
    screening_fractional_charge_route_is_semantically_realized context
      trialCertificate plasmaCertificate fluxSetup fluxCalculation screening
        screeningCalculation
  have countingCertificate :=
    counting_fractional_charge_route_is_semantically_realized context
      trialCertificate countingAdmissible orbitalShift countingCalculation
  have quasielectronCertificate :=
    quasielectron_approximation_route_is_semantically_realized context
      trialCertificate plasmaCertificate screeningCertificate
        quasielectronSetup quasielectronCalculation
  have algebraCertificate :=
    excitation_algebra_route_is_semantically_realized context
      trialCertificate algebraSetup algebraCalculation
  have transportCertificate :=
    transport_hall_and_scope_route_is_semantically_realized context
      trialCertificate plasmaCertificate screeningCertificate
        countingCertificate compression finiteEnergy transportCalculation
          localizedAdmissible preserves localization gaugeRelation
            hallCalculation scope
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.trialStateConstruction, .variationalSupport, .plasmaFluid,
      .screeningFractionalCharge, .countingFractionalCharge,
      .quasielectronApproximation, .excitationAlgebra,
      .transportHallAndScope]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact trialCertificate
  · exact supportCertificate
  · exact plasmaCertificate
  · exact screeningCertificate
  · exact countingCertificate
  · exact quasielectronCertificate
  · exact algebraCertificate
  · exact transportCertificate

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (trialSetup : context.framework.TrialStateSetup)
    (trialCalculation : context.framework.TrialStateCalculation)
    (finiteSetup : context.framework.FiniteSystemEvidenceSetup)
    (energySetup : context.framework.PlasmaEnergyEvidenceSetup)
    (finiteCalculation :
      context.framework.SmallSystemDiagonalizationCalculation)
    (energyCalculation :
      context.framework.PlasmaEnergySupportCalculation)
    (independent :
      context.framework.independentEvidence
        context.framework.smallSystemEvidence
          context.framework.plasmaEnergyEvidence)
    (distinct :
      context.framework.smallSystemEvidence ≠
        context.framework.plasmaEnergyEvidence)
    (analogy : context.framework.PlasmaAnalogyCalculation)
    (fluidAssessment : context.framework.PlasmaFluidAssessment)
    (bridge : context.framework.PlasmaToQuantumFluidBridge)
    (fluxSetup : context.framework.FluxInsertionSetup)
    (fluxCalculation : context.framework.FluxInsertionCalculation)
    (screening :
      context.framework.plasmaCompletelyScreensAt
        context.framework.selectedPlasma context.framework.insertionPoint)
    (screeningCalculation :
      context.framework.ScreeningFractionalChargeCalculation)
    (countingAdmissible :
      context.framework.admissibleExcitation
        context.framework.quasihole context.framework.bulkRegime)
    (orbitalShift :
      context.framework.fluxInsertionMovesFluidByOneOrbital
        context.framework.insertedFlux context.framework.selectedGroundState)
    (countingCalculation :
      context.framework.StateCountingFractionalChargeCalculation)
    (quasielectronSetup :
      context.framework.QuasielectronApproximationSetup)
    (quasielectronCalculation :
      context.framework.QuasielectronFractionalChargeCalculation)
    (algebraSetup : context.framework.ExcitationAlgebraSetup)
    (algebraCalculation : context.framework.ExcitationAlgebraCalculation)
    (compression :
      context.framework.compressionEquivalentToExcitationInjection
        context.framework.selectedGroundState)
    (finiteEnergy :
      context.framework.finiteExcitationCreationEnergy
        context.framework.quasihole)
    (transportCalculation :
      context.framework.IncompressibilityTransportCalculation)
    (localizedAdmissible :
      context.framework.admissibleExcitation
        context.framework.quasihole context.framework.localizedBandRegime)
    (preserves :
      context.framework.ChargeMagnitudePreservedUnderLocalization)
    (localization :
      context.framework.impurityBandLocalizesExtraExcitations
        context.framework.localizedBandRegime)
    (gaugeRelation :
      context.framework.gaugeInvarianceRelatesChargeAndConductance
        context.framework.localizedBandRegime)
    (hallCalculation : context.framework.HallPlateauCalculation)
    (scope : context.framework.PaperScopeAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds :=
  all_routes_are_semantically_realizable context trialSetup trialCalculation
    finiteSetup energySetup finiteCalculation energyCalculation independent
      distinct analogy fluidAssessment bridge fluxSetup fluxCalculation
        screening screeningCalculation countingAdmissible orbitalShift
          countingCalculation quasielectronSetup quasielectronCalculation
            algebraSetup algebraCalculation compression finiteEnergy
              transportCalculation localizedAdmissible preserves localization
                gaugeRelation hallCalculation scope

end SemanticContext

end PhysicsLogic.Papers.Laughlin1983
