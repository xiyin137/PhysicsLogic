import PhysicsLogic.Papers.Anderson1963
import PhysicsLogic.Papers.Anderson1963.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Anderson 1963

Every source-map atom is interpreted using paper-local matter, gauge-field,
mode, and spectrum semantics. The semantic certificates preserve the
distinction between the uncoupled matter spectrum and the final interacting
physical spectrum, including the separate bare-response criterion that reaches
zero mass only in the former.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Anderson1963

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : AndersonTypes) where
  framework : PlasmonFramework T

namespace SemanticContext

variable {T : AndersonTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .uncoupledMatterBrokenSetup =>
      context.framework.UncoupledMatterBrokenSetup
  | .uncoupledGoldstoneCalculation =>
      context.framework.UncoupledGoldstoneCalculation
  | .sharedUncoupledSpectrumBridge =>
      context.framework.brokenSymmetrySpectrumModel
        |>.GoldstoneSpectrumBridgeAt
  | .gaplessModeInUncoupledMatterSpectrum =>
      context.framework.UncoupledGoldstoneResult

  | .plasmaResponseSetup =>
      context.framework.PlasmaResponseSetup
  | .plasmaResponseCalculation =>
      context.framework.PlasmaResponseCalculation
  | .plasmaPoleFormula =>
      context.framework.EquationsFourSevenAndEightPlasmaPoleFormulaAt
          context.framework.electronPlasma ∧
        context.framework.SelectedOriginalConductorResponseAt ∧
          OriginalSpectralRenormalizationReadout.RetainsOriginalSaturationRenormalizationAndSurfaceCharge
              context.framework.originalSpectralRenormalizationReadout
  | .finiteFrequencyPole =>
      context.framework.responsePoleAtFiniteFrequency
          context.framework.electronPlasma ∧
        OriginalConductorResponseReadout.HasOriginalGappedGaugeSectorAndGaplessNormalMatter
            context.framework.originalConductorResponseReadout
  | .noTransversePropagationBelowThreshold =>
      context.framework.transversePropagationAbsentBelowPlasmaFrequency
        context.framework.electronPlasma
  | .longitudinalAndTransverseModes =>
      context.framework.longitudinalPlasmonExists
          context.framework.electronPlasma context.framework.plasmonMode ∧
        context.framework.transversePlasmaModesExist
            context.framework.electronPlasma ∧
          context.framework.threeModesShareLongWavelengthFrequency
              context.framework.electronPlasma ∧
            OriginalConductorResponseReadout.HasOriginalThreeModesAndDistinctFiniteMomentumDispersions
                context.framework.originalConductorResponseReadout

  | .gaugeInvariantPlasmaLocalSetup =>
      context.framework.GaugeInvariantPlasmaLocalSetup
  | .gaugeInvariantPlasmaSetup =>
      context.framework.GaugeInvariantPlasmaSetup
  | .observableGaugeInvariance =>
      context.framework.observableGaugeInvariancePreserved
        context.framework.electronPlasma
  | .chargeConservation =>
      context.framework.chargeConservationPreserved
        context.framework.electronPlasma
  | .gaugeInvariantFiniteFrequencySpectrum =>
      context.framework.EquationsFourSevenAndEightPlasmaPoleFormulaAt
          context.framework.electronPlasma ∧
        context.framework.observableGaugeInvariancePreserved
            context.framework.electronPlasma ∧
          context.framework.chargeConservationPreserved
            context.framework.electronPlasma ∧
            context.framework.responsePoleAtFiniteFrequency
              context.framework.electronPlasma ∧
              context.framework.transversePropagationAbsentBelowPlasmaFrequency
                  context.framework.electronPlasma ∧
                OriginalConductorResponseReadout.HasOriginalGappedGaugeSectorAndGaplessNormalMatter
                    context.framework.originalConductorResponseReadout

  | .undressedMatterResponseSetup =>
      context.framework.UndressedMatterResponseSetup
  | .undressedResponseSpectrumCriterion =>
      context.framework.UndressedResponseSpectrumCriterion
  | .undressedSpectrumExtendsToZeroMass =>
      context.framework.undressedMatterSpectrumExtendsToZeroMass
        context.framework.uncoupledMatterSpectrum
          context.framework.superconductor

  | .superconductingConversionLocalSetup =>
      context.framework.SuperconductingConversionLocalSetup
  | .superconductingConversionSetup =>
      context.framework.SuperconductingConversionSetup
  | .coulombModeConversionCalculation =>
      context.framework.CoulombModeConversionCalculation
  | .sharedModeConversionBridge =>
      context.framework.toBrokenSymmetryModeConversionContext
        |>.ModeConversionCalculationAt
          context.framework.selectedMatterSymmetry
            context.framework.superconductingPhase
              context.framework.uncoupledGoldstoneMode
                context.framework.plasmonMode
                  context.framework.uncoupledMatterSpectrum
                    context.framework.interactingPhysicalSpectrum
                      context.framework.electromagneticField
                        context.framework.superconductor
  | .finiteMassPlasmonInPhysicalSpectrum =>
      context.framework.modeConvertedToFiniteFrequencyPlasmon
          context.framework.uncoupledGoldstoneMode
            context.framework.plasmonMode context.framework.superconductor ∧
        context.framework.finiteMassMode context.framework.plasmonMode ∧
          context.framework.modeInSpectrum context.framework.plasmonMode
            context.framework.interactingPhysicalSpectrum
  | .uncoupledGoldstoneAbsentFromPhysicalSpectrum =>
      ¬context.framework.modeInSpectrum
        context.framework.uncoupledGoldstoneMode
          context.framework.interactingPhysicalSpectrum
  | .noZeroMassPhysicalExcitations =>
      context.framework.physicalSpectrumHasNoZeroMassExcitations
          context.framework.interactingPhysicalSpectrum ∧
        context.framework.SelectedOriginalNormalSuperconductingSpectrumComparisonAt
  | .undressedPhysicalSpectrumContrast =>
      context.framework.undressedMatterSpectrumExtendsToZeroMass
          context.framework.uncoupledMatterSpectrum
            context.framework.superconductor ∧
        context.framework.physicalSpectrumHasNoZeroMassExcitations
            context.framework.interactingPhysicalSpectrum ∧
          context.framework.SelectedOriginalNormalSuperconductingSpectrumComparisonAt

  | .representationNoninvariance =>
      context.framework.representationStateNotGaugeInvariant
        context.framework.superconductingVacuum
  | .observableResponseGaugeInvariant =>
      context.framework.observableGaugeInvariancePreserved
        context.framework.superconductor
  | .representationGaugeDistinction =>
      context.framework.RepresentationGaugeDistinction

  | .relativisticAnalogyLocalSetup =>
      context.framework.RelativisticAnalogyLocalSetup
  | .relativisticAnalogySetup =>
      context.framework.RelativisticAnalogySetup
  | .relativisticAnalogyInterpretation =>
      context.framework.RelativisticAnalogyInterpretation
  | .massiveVectorAnalogy =>
      context.framework.massiveVectorBosonAnalogy
        context.framework.electronPlasma
  | .nonrelativisticQualification =>
      context.framework.nonrelativisticExample
          context.framework.electronPlasma ∧
        context.framework.longitudinalTransverseDispersionsInequivalent
          context.framework.electronPlasma

  | .programScope =>
      context.framework.ProgramScope
  | .nonAbelianExtensionUnanalyzed =>
      ¬context.framework.nonAbelianGaugeGroupsAnalyzedFor
        context.framework.electromagneticField
  | .baryonConservationModelUnestablished =>
      ¬context.framework.baryonConservationModelEstablishedFor
        context.framework.electromagneticField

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

theorem uncoupled_matter_setup_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.UncoupledMatterBrokenSetup) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .uncoupledMatterSetup := by
  have setupClaim :=
    atomClaim context .matterSetup .uncoupledMatterBrokenSetup
      (by rfl) setup
  have stepsSound :
      argument.StepsSound context.interpretAtom matterSetupRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMatterSetup]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    exact certifyPremiseFreeStep context .stateMatterSetup
      .matterSetup (by decide) setupClaim
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds matterSetupRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .uncoupledMatterSetup matterSetupRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem uncoupled_goldstone_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds uncoupledGoldstoneRoute))
    (calculation : context.framework.UncoupledGoldstoneCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .uncoupledGoldstone := by
  have calculationClaim :=
    atomClaim context .goldstoneCalculation
      .uncoupledGoldstoneCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        uncoupledGoldstoneRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyGoldstoneCalculation, .realizeUncoupledBridge,
        .deriveUncoupledGaplessMode]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyGoldstoneCalculation
        .goldstoneCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .realizeUncoupledBridge
        [.matterSetup, .goldstoneCalculation] .uncoupledBridge
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.matterSetup, .goldstoneCalculation] premises
          .matterSetup .uncoupledMatterBrokenSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.matterSetup, .goldstoneCalculation] premises
          .goldstoneCalculation .uncoupledGoldstoneCalculation
            (by simp) (by rfl)
      exact atomClaim context .uncoupledBridge
        .sharedUncoupledSpectrumBridge (by rfl)
        (context.framework
          |>.uncoupled_goldstone_calculation_realizes_shared_spectral_bridge
            setupFromPremises.2.2.2.2.2.2 calculationFromPremises)
    · apply certifyPremiseAwareStep context .deriveUncoupledGaplessMode
        [.matterSetup, .goldstoneCalculation] .uncoupledGapless
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.matterSetup, .goldstoneCalculation] premises
          .matterSetup .uncoupledMatterBrokenSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.matterSetup, .goldstoneCalculation] premises
          .goldstoneCalculation .uncoupledGoldstoneCalculation
            (by simp) (by rfl)
      exact atomClaim context .uncoupledGapless
        .gaplessModeInUncoupledMatterSpectrum (by rfl)
        (context.framework
          |>.uncoupled_goldstone_calculation_establishes_specific_mode
            setupFromPremises calculationFromPremises)
  exact certifyRoute context .uncoupledGoldstone uncoupledGoldstoneRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem plasma_response_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.PlasmaResponseSetup)
    (calculation : context.framework.PlasmaResponseCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .plasmaResponse := by
  have setupClaim :=
    atomClaim context .responseSetup .plasmaResponseSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .responseCalculation .plasmaResponseCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        plasmaResponseRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateResponseSetup, .supplyResponseCalculation,
        .retainPlasmaPoleFormula, .deriveFinitePole,
        .deriveLowFrequencyExclusion,
        .deriveThreeModeResponse]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateResponseSetup
        .responseSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyResponseCalculation
        .responseCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .retainPlasmaPoleFormula
        [.responseSetup, .responseCalculation] .responseFormula
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.responseSetup, .responseCalculation] premises
          .responseSetup .plasmaResponseSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.responseSetup, .responseCalculation] premises
          .responseCalculation .plasmaResponseCalculation
            (by simp) (by rfl)
      exact atomClaim context .responseFormula .plasmaPoleFormula
        (by rfl)
        ⟨context.framework
            |>.plasma_response_calculation_retains_equations_four_seven_and_eight
              setupFromPremises calculationFromPremises,
          context.framework
            |>.normal_plasma_response_retains_original_screened_conductor_values
              setupFromPremises calculationFromPremises,
          context.framework
            |>.normal_plasma_response_retains_saturated_spectral_weight_and_surface_charge
              setupFromPremises calculationFromPremises⟩
    · apply certifyPremiseAwareStep context .deriveFinitePole
        [.responseSetup, .responseCalculation] .finitePole
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.responseSetup, .responseCalculation] premises
          .responseSetup .plasmaResponseSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.responseSetup, .responseCalculation] premises
          .responseCalculation .plasmaResponseCalculation
            (by simp) (by rfl)
      have result :=
        context.framework
          |>.self_consistent_plasma_response_has_finite_frequency_modes
            setupFromPremises calculationFromPremises
      exact atomClaim context .finitePole .finiteFrequencyPole
        (by rfl)
          ⟨result.1,
            context.framework
              |>.normal_plasma_response_retains_gapless_matter_beneath_gapped_gauge_modes
                setupFromPremises calculationFromPremises⟩
    · apply certifyPremiseAwareStep context .deriveLowFrequencyExclusion
        [.responseSetup, .responseCalculation] .lowFrequencyExclusion
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.responseSetup, .responseCalculation] premises
          .responseSetup .plasmaResponseSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.responseSetup, .responseCalculation] premises
          .responseCalculation .plasmaResponseCalculation
            (by simp) (by rfl)
      have result :=
        context.framework
          |>.self_consistent_plasma_response_has_finite_frequency_modes
            setupFromPremises calculationFromPremises
      exact atomClaim context .lowFrequencyExclusion
        .noTransversePropagationBelowThreshold (by rfl) result.2.1
    · apply certifyPremiseAwareStep context .deriveThreeModeResponse
        [.responseSetup, .responseCalculation] .threeModeResponse
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.responseSetup, .responseCalculation] premises
          .responseSetup .plasmaResponseSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.responseSetup, .responseCalculation] premises
          .responseCalculation .plasmaResponseCalculation
            (by simp) (by rfl)
      have result :=
        context.framework
          |>.self_consistent_plasma_response_has_finite_frequency_modes
            setupFromPremises calculationFromPremises
      exact atomClaim context .threeModeResponse
        .longitudinalAndTransverseModes (by rfl)
          ⟨result.2.2.1, result.2.2.2.1, result.2.2.2.2,
            (context.framework
              |>.normal_plasma_response_retains_original_screened_conductor_values
                setupFromPremises calculationFromPremises).1.2.2⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds plasmaResponseRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .plasmaResponse plasmaResponseRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem gauge_invariant_mass_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds gaugeInvariantMassRoute))
    (localSetup : context.framework.GaugeInvariantPlasmaLocalSetup) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .gaugeInvariantMass := by
  have localSetupClaim :=
    atomClaim context .gaugeLocalSetup
      .gaugeInvariantPlasmaLocalSetup (by rfl) localSetup
  have stepsSound :
      argument.StepsSound context.interpretAtom
        gaugeInvariantMassRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateGaugeLocalSetup, .stateGaugeSetup, .retainGaugeInvariance,
        .retainChargeConservation, .deriveInvariantMassiveResponse]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateGaugeLocalSetup
        .gaugeLocalSetup (by decide) localSetupClaim
    · apply certifyPremiseAwareStep context .stateGaugeSetup
        [.responseSetup, .gaugeLocalSetup] .gaugeSetup (by decide)
      intro premises
      have responseSetupFromPremises := atomOfPremise context
        [.responseSetup, .gaugeLocalSetup] premises
          .responseSetup .plasmaResponseSetup (by simp) (by rfl)
      have localSetupFromPremises := atomOfPremise context
        [.responseSetup, .gaugeLocalSetup] premises
          .gaugeLocalSetup .gaugeInvariantPlasmaLocalSetup
            (by simp) (by rfl)
      exact atomClaim context .gaugeSetup .gaugeInvariantPlasmaSetup
        (by rfl)
        ⟨responseSetupFromPremises, localSetupFromPremises.1,
          localSetupFromPremises.2⟩
    · apply certifyPremiseAwareStep context .retainGaugeInvariance
        [.gaugeSetup] .gaugeInvariance (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.gaugeSetup] premises .gaugeSetup .gaugeInvariantPlasmaSetup
          (by simp) (by rfl)
      exact atomClaim context .gaugeInvariance
        .observableGaugeInvariance (by rfl) setupFromPremises.2.1
    · apply certifyPremiseAwareStep context .retainChargeConservation
        [.gaugeSetup] .chargeConservation (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.gaugeSetup] premises .gaugeSetup .gaugeInvariantPlasmaSetup
          (by simp) (by rfl)
      exact atomClaim context .chargeConservation .chargeConservation
        (by rfl) setupFromPremises.2.2
    · apply certifyPremiseAwareStep context .deriveInvariantMassiveResponse
        [.responseFormula, .finitePole, .lowFrequencyExclusion,
          .gaugeInvariance, .chargeConservation]
          .invariantMassiveResponse (by decide)
      intro premises
      have formulaFromPremises := atomOfPremise context
        [.responseFormula, .finitePole, .lowFrequencyExclusion,
          .gaugeInvariance, .chargeConservation] premises
          .responseFormula .plasmaPoleFormula (by simp) (by rfl)
      have finitePoleFromPremises := atomOfPremise context
        [.responseFormula, .finitePole, .lowFrequencyExclusion,
          .gaugeInvariance, .chargeConservation] premises
          .finitePole .finiteFrequencyPole (by simp) (by rfl)
      have exclusionFromPremises := atomOfPremise context
        [.responseFormula, .finitePole, .lowFrequencyExclusion,
          .gaugeInvariance, .chargeConservation] premises
          .lowFrequencyExclusion .noTransversePropagationBelowThreshold
            (by simp) (by rfl)
      have gaugeFromPremises := atomOfPremise context
        [.responseFormula, .finitePole, .lowFrequencyExclusion,
          .gaugeInvariance, .chargeConservation] premises
          .gaugeInvariance .observableGaugeInvariance
            (by simp) (by rfl)
      have conservationFromPremises := atomOfPremise context
        [.responseFormula, .finitePole, .lowFrequencyExclusion,
          .gaugeInvariance, .chargeConservation] premises
          .chargeConservation .chargeConservation (by simp) (by rfl)
      exact atomClaim context .invariantMassiveResponse
        .gaugeInvariantFiniteFrequencySpectrum (by rfl)
          ⟨formulaFromPremises.1, gaugeFromPremises,
            conservationFromPremises, finitePoleFromPremises.1,
            exclusionFromPremises, finitePoleFromPremises.2⟩
  exact certifyRoute context .gaugeInvariantMass gaugeInvariantMassRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem undressed_spectrum_criterion_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.UndressedMatterResponseSetup)
    (criterion : context.framework.UndressedResponseSpectrumCriterion) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .undressedSpectrumCriterion := by
  have setupClaim :=
    atomClaim context .undressedResponseSetup
      .undressedMatterResponseSetup (by rfl) setup
  have criterionClaim :=
    atomClaim context .undressedCriterion
      .undressedResponseSpectrumCriterion (by rfl) criterion
  have stepsSound :
      argument.StepsSound context.interpretAtom
        undressedSpectrumCriterionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateUndressedResponseSetup,
        .supplyUndressedSpectrumCriterion,
        .deriveUndressedZeroMassSupport]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateUndressedResponseSetup
        .undressedResponseSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context
        .supplyUndressedSpectrumCriterion .undressedCriterion
          (by decide) criterionClaim
    · apply certifyPremiseAwareStep context
        .deriveUndressedZeroMassSupport
        [.undressedResponseSetup, .undressedCriterion]
          .undressedZeroMassSupport (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.undressedResponseSetup, .undressedCriterion] premises
          .undressedResponseSetup .undressedMatterResponseSetup
            (by simp) (by rfl)
      have criterionFromPremises := atomOfPremise context
        [.undressedResponseSetup, .undressedCriterion] premises
          .undressedCriterion .undressedResponseSpectrumCriterion
            (by simp) (by rfl)
      exact atomClaim context .undressedZeroMassSupport
        .undressedSpectrumExtendsToZeroMass (by rfl)
        (context.framework
          |>.bare_response_pole_places_zero_mass_support_in_undressed_spectrum
            setupFromPremises criterionFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds undressedSpectrumCriterionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .undressedSpectrumCriterion
    undressedSpectrumCriterionRoute (by rfl) dependencies stepsSound
      (by decide) (by decide) (by decide)

theorem superconducting_conversion_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds superconductingConversionRoute))
    (localSetup : context.framework.SuperconductingConversionLocalSetup)
    (calculation : context.framework.CoulombModeConversionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .superconductingConversion := by
  have localSetupClaim :=
    atomClaim context .conversionLocalSetup
      .superconductingConversionLocalSetup (by rfl) localSetup
  have calculationClaim :=
    atomClaim context .conversionCalculation
      .coulombModeConversionCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        superconductingConversionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateConversionLocalSetup, .stateConversionSetup,
        .supplyConversionCalculation,
        .realizeConversionBridge, .deriveFinitePlasmon,
        .removeOriginalModeFromPhysicalSpectrum,
        .deriveNoMasslessPhysicalSpectrum,
        .retainUndressedPhysicalSpectrumContrast]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateConversionLocalSetup
        .conversionLocalSetup (by decide) localSetupClaim
    · apply certifyPremiseAwareStep context .stateConversionSetup
        [.uncoupledGapless, .conversionLocalSetup]
          .conversionSetup (by decide)
      intro premises
      have selectedGaplessFromPremises := atomOfPremise context
        [.uncoupledGapless, .conversionLocalSetup] premises
          .uncoupledGapless .gaplessModeInUncoupledMatterSpectrum
            (by simp) (by rfl)
      have localSetupFromPremises := atomOfPremise context
        [.uncoupledGapless, .conversionLocalSetup] premises
          .conversionLocalSetup .superconductingConversionLocalSetup
            (by simp) (by rfl)
      have modeSetup :
          context.framework.toBrokenSymmetryModeConversionContext
            |>.ModeConversionSetupAt
              context.framework.selectedMatterSymmetry
                context.framework.superconductingPhase
                  context.framework.uncoupledGoldstoneMode
                    context.framework.uncoupledMatterSpectrum
                      context.framework.interactingPhysicalSpectrum
                        context.framework.electromagneticField
                          context.framework.superconductor :=
        ⟨selectedGaplessFromPremises, localSetupFromPremises.1,
          ⟨localSetupFromPremises.2.1,
            localSetupFromPremises.2.2.1⟩,
          localSetupFromPremises.2.2.2.1⟩
      exact atomClaim context .conversionSetup
        .superconductingConversionSetup (by rfl)
        ⟨modeSetup, localSetupFromPremises.2.2.2.2⟩
    · exact certifyPremiseFreeStep context .supplyConversionCalculation
        .conversionCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .realizeConversionBridge
        [.conversionSetup, .conversionCalculation] .conversionBridge
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.conversionSetup, .conversionCalculation] premises
          .conversionSetup .superconductingConversionSetup
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.conversionSetup, .conversionCalculation] premises
          .conversionCalculation .coulombModeConversionCalculation
            (by simp) (by rfl)
      exact atomClaim context .conversionBridge
        .sharedModeConversionBridge (by rfl)
        (context.framework
          |>.superconducting_calculation_realizes_shared_mode_conversion_calculation
            setupFromPremises.2 calculationFromPremises)
    · apply certifyPremiseAwareStep context .deriveFinitePlasmon
        [.conversionSetup, .conversionBridge]
          .finitePlasmon (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.conversionSetup, .conversionBridge] premises
          .conversionSetup .superconductingConversionSetup
            (by simp) (by rfl)
      have bridgeFromPremises := atomOfPremise context
        [.conversionSetup, .conversionBridge] premises
          .conversionBridge .sharedModeConversionBridge
            (by simp) (by rfl)
      have bridgeResult := bridgeFromPremises setupFromPremises.1
      exact atomClaim context .finitePlasmon
        .finiteMassPlasmonInPhysicalSpectrum (by rfl)
          ⟨bridgeResult.1, bridgeResult.2.1, bridgeResult.2.2.1⟩
    · apply certifyPremiseAwareStep context
        .removeOriginalModeFromPhysicalSpectrum
        [.conversionSetup, .conversionCalculation]
          .originalModeAbsent (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.conversionSetup, .conversionCalculation] premises
          .conversionSetup .superconductingConversionSetup
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.conversionSetup, .conversionCalculation] premises
          .conversionCalculation .coulombModeConversionCalculation
            (by simp) (by rfl)
      have result := calculationFromPremises setupFromPremises
      exact atomClaim context .originalModeAbsent
        .uncoupledGoldstoneAbsentFromPhysicalSpectrum
          (by rfl) result.2.2.2.1
    · apply certifyPremiseAwareStep context
        .deriveNoMasslessPhysicalSpectrum
        [.conversionSetup, .conversionCalculation]
          .noMasslessPhysicalSpectrum (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.conversionSetup, .conversionCalculation] premises
          .conversionSetup .superconductingConversionSetup
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.conversionSetup, .conversionCalculation] premises
          .conversionCalculation .coulombModeConversionCalculation
            (by simp) (by rfl)
      have result := calculationFromPremises setupFromPremises
      exact atomClaim context .noMasslessPhysicalSpectrum
        .noZeroMassPhysicalExcitations (by rfl) result.2.2.2.2
    · apply certifyPremiseAwareStep context
        .retainUndressedPhysicalSpectrumContrast
          [.undressedZeroMassSupport, .noMasslessPhysicalSpectrum]
            .undressedPhysicalContrast (by decide)
      intro premises
      have undressedSupportFromPremises := atomOfPremise context
        [.undressedZeroMassSupport, .noMasslessPhysicalSpectrum]
          premises .undressedZeroMassSupport
            .undressedSpectrumExtendsToZeroMass (by simp) (by rfl)
      have noMasslessFromPremises := atomOfPremise context
        [.undressedZeroMassSupport, .noMasslessPhysicalSpectrum]
          premises .noMasslessPhysicalSpectrum
            .noZeroMassPhysicalExcitations (by simp) (by rfl)
      exact atomClaim context .undressedPhysicalContrast
        .undressedPhysicalSpectrumContrast (by rfl)
          ⟨undressedSupportFromPremises, noMasslessFromPremises.1,
            noMasslessFromPremises.2⟩
  exact certifyRoute context .superconductingConversion
    superconductingConversionRoute (by rfl) dependencies stepsSound
      (by decide) (by decide) (by decide)

theorem representation_and_gauge_route_is_semantically_realized
    (context : SemanticContext T)
    (representationNoninvariant :
      context.framework.representationStateNotGaugeInvariant
        context.framework.superconductingVacuum)
    (observableInvariant :
      context.framework.observableGaugeInvariancePreserved
        context.framework.superconductor) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .representationAndGauge := by
  have representationClaim :=
    atomClaim context .representationNoninvariance
      .representationNoninvariance (by rfl) representationNoninvariant
  have observableClaim :=
    atomClaim context .observableGaugeInvariance
      .observableResponseGaugeInvariant (by rfl) observableInvariant
  have stepsSound :
      argument.StepsSound context.interpretAtom
        representationAndGaugeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateRepresentationNoninvariance,
        .stateObservableGaugeInvariance,
        .distinguishRepresentationFromObservables]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context
        .stateRepresentationNoninvariance .representationNoninvariance
          (by decide) representationClaim
    · exact certifyPremiseFreeStep context
        .stateObservableGaugeInvariance .observableGaugeInvariance
          (by decide) observableClaim
    · apply certifyPremiseAwareStep context
        .distinguishRepresentationFromObservables
        [.representationNoninvariance, .observableGaugeInvariance]
          .gaugeDistinction (by decide)
      intro premises
      have representationFromPremises := atomOfPremise context
        [.representationNoninvariance, .observableGaugeInvariance]
          premises .representationNoninvariance .representationNoninvariance
            (by simp) (by rfl)
      have observableFromPremises := atomOfPremise context
        [.representationNoninvariance, .observableGaugeInvariance]
          premises .observableGaugeInvariance
            .observableResponseGaugeInvariant (by simp) (by rfl)
      exact atomClaim context .gaugeDistinction
        .representationGaugeDistinction (by rfl)
        (context.framework
          |>.representation_noninvariance_can_coexist_with_gauge_invariant_response
            representationFromPremises observableFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds representationAndGaugeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .representationAndGauge
    representationAndGaugeRoute (by rfl) dependencies stepsSound
      (by decide) (by decide) (by decide)

theorem relativistic_analogy_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds relativisticAnalogyRoute))
    (localSetup : context.framework.RelativisticAnalogyLocalSetup)
    (interpretation :
      context.framework.RelativisticAnalogyInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .relativisticAnalogy := by
  have localSetupClaim :=
    atomClaim context .analogyLocalSetup
      .relativisticAnalogyLocalSetup (by rfl) localSetup
  have interpretationClaim :=
    atomClaim context .analogyInterpretation
      .relativisticAnalogyInterpretation (by rfl) interpretation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        relativisticAnalogyRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateAnalogyLocalSetup, .stateAnalogySetup,
        .stateAnalogyInterpretation,
        .inferMassiveVectorAnalogy,
        .retainNonrelativisticQualification]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateAnalogyLocalSetup
        .analogyLocalSetup (by decide) localSetupClaim
    · apply certifyPremiseAwareStep context .stateAnalogySetup
        [.finitePole, .threeModeResponse, .analogyLocalSetup]
          .analogySetup (by decide)
      intro premises
      have finitePoleFromPremises := atomOfPremise context
        [.finitePole, .threeModeResponse, .analogyLocalSetup]
          premises .finitePole .finiteFrequencyPole (by simp) (by rfl)
      have threeModesFromPremises := atomOfPremise context
        [.finitePole, .threeModeResponse, .analogyLocalSetup]
          premises .threeModeResponse .longitudinalAndTransverseModes
            (by simp) (by rfl)
      have localSetupFromPremises := atomOfPremise context
        [.finitePole, .threeModeResponse, .analogyLocalSetup]
          premises .analogyLocalSetup .relativisticAnalogyLocalSetup
            (by simp) (by rfl)
      exact atomClaim context .analogySetup .relativisticAnalogySetup
        (by rfl)
          ⟨localSetupFromPremises.1, localSetupFromPremises.2,
            finitePoleFromPremises.1, threeModesFromPremises.2.2.1⟩
    · exact certifyPremiseFreeStep context .stateAnalogyInterpretation
        .analogyInterpretation (by decide) interpretationClaim
    · apply certifyPremiseAwareStep context .inferMassiveVectorAnalogy
        [.analogySetup, .analogyInterpretation]
          .vectorAnalogy (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.analogySetup, .analogyInterpretation] premises
          .analogySetup .relativisticAnalogySetup (by simp) (by rfl)
      have interpretationFromPremises := atomOfPremise context
        [.analogySetup, .analogyInterpretation] premises
          .analogyInterpretation .relativisticAnalogyInterpretation
            (by simp) (by rfl)
      exact atomClaim context .vectorAnalogy .massiveVectorAnalogy
        (by rfl)
        (context.framework
          |>.plasma_supports_qualified_massive_vector_analogy
            setupFromPremises interpretationFromPremises).1
    · apply certifyPremiseAwareStep context
        .retainNonrelativisticQualification
        [.analogySetup] .analogyQualification (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.analogySetup] premises .analogySetup
          .relativisticAnalogySetup (by simp) (by rfl)
      exact atomClaim context .analogyQualification
        .nonrelativisticQualification (by rfl)
          ⟨setupFromPremises.1, setupFromPremises.2.1⟩
  exact certifyRoute context .relativisticAnalogy relativisticAnalogyRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem program_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (scope : context.framework.ProgramScope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .programScope := by
  have scopeClaim :=
    atomClaim context .scope .programScope (by rfl) scope
  have stepsSound :
      argument.StepsSound context.interpretAtom
        programScopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateProgramScope, .retainNonAbelianScope, .retainBaryonScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateProgramScope
        .scope (by decide) scopeClaim
    · apply certifyPremiseAwareStep context .retainNonAbelianScope
        [.scope] .nonAbelianScope (by decide)
      intro premises
      have scopeFromPremises := atomOfPremise context
        [.scope] premises .scope .programScope (by simp) (by rfl)
      exact atomClaim context .nonAbelianScope
        .nonAbelianExtensionUnanalyzed (by rfl) scopeFromPremises.2.1
    · apply certifyPremiseAwareStep context .retainBaryonScope
        [.scope] .baryonScope (by decide)
      intro premises
      have scopeFromPremises := atomOfPremise context
        [.scope] premises .scope .programScope (by simp) (by rfl)
      exact atomClaim context .baryonScope
        .baryonConservationModelUnestablished (by rfl)
          scopeFromPremises.2.2
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds programScopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .programScope programScopeRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (matterSetup : context.framework.UncoupledMatterBrokenSetup)
    (goldstoneCalculation :
      context.framework.UncoupledGoldstoneCalculation)
    (plasmaSetup : context.framework.PlasmaResponseSetup)
    (plasmaCalculation : context.framework.PlasmaResponseCalculation)
    (gaugeLocalSetup :
      context.framework.GaugeInvariantPlasmaLocalSetup)
    (undressedSetup :
      context.framework.UndressedMatterResponseSetup)
    (undressedCriterion :
      context.framework.UndressedResponseSpectrumCriterion)
    (conversionLocalSetup :
      context.framework.SuperconductingConversionLocalSetup)
    (conversionCalculation :
      context.framework.CoulombModeConversionCalculation)
    (representationNoninvariant :
      context.framework.representationStateNotGaugeInvariant
        context.framework.superconductingVacuum)
    (observableInvariant :
      context.framework.observableGaugeInvariancePreserved
        context.framework.superconductor)
    (analogyLocalSetup :
      context.framework.RelativisticAnalogyLocalSetup)
    (analogyInterpretation :
      context.framework.RelativisticAnalogyInterpretation)
    (programScope : context.framework.ProgramScope) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have matterCertificate :=
    uncoupled_matter_setup_route_is_semantically_realized
      context matterSetup
  have goldstoneDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds uncoupledGoldstoneRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.uncoupledMatterSetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact matterCertificate
  have goldstoneCertificate :=
    uncoupled_goldstone_route_is_semantically_realized
      context goldstoneDependencies goldstoneCalculation
  have plasmaCertificate :=
    plasma_response_route_is_semantically_realized
      context plasmaSetup plasmaCalculation
  have gaugeDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds gaugeInvariantMassRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.plasmaResponse]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact plasmaCertificate
  have gaugeCertificate :=
    gauge_invariant_mass_route_is_semantically_realized
      context gaugeDependencies gaugeLocalSetup
  have criterionCertificate :=
    undressed_spectrum_criterion_route_is_semantically_realized
      context undressedSetup undressedCriterion
  have conversionDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds superconductingConversionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.uncoupledGoldstone, .undressedSpectrumCriterion,
        .uncoupledMatterSetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact goldstoneCertificate
    · exact criterionCertificate
    · exact matterCertificate
  have conversionCertificate :=
    superconducting_conversion_route_is_semantically_realized
      context conversionDependencies conversionLocalSetup conversionCalculation
  have representationCertificate :=
    representation_and_gauge_route_is_semantically_realized
      context representationNoninvariant observableInvariant
  have analogyDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds relativisticAnalogyRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.plasmaResponse]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact plasmaCertificate
  have analogyCertificate :=
    relativistic_analogy_route_is_semantically_realized
      context analogyDependencies analogyLocalSetup analogyInterpretation
  have scopeCertificate :=
    program_scope_route_is_semantically_realized context programScope
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.uncoupledMatterSetup, .uncoupledGoldstone, .plasmaResponse,
      .gaugeInvariantMass, .undressedSpectrumCriterion,
      .superconductingConversion, .representationAndGauge,
      .relativisticAnalogy, .programScope]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact matterCertificate
  · exact goldstoneCertificate
  · exact plasmaCertificate
  · exact gaugeCertificate
  · exact criterionCertificate
  · exact conversionCertificate
  · exact representationCertificate
  · exact analogyCertificate
  · exact scopeCertificate

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (matterSetup : context.framework.UncoupledMatterBrokenSetup)
    (goldstoneCalculation :
      context.framework.UncoupledGoldstoneCalculation)
    (plasmaSetup : context.framework.PlasmaResponseSetup)
    (plasmaCalculation : context.framework.PlasmaResponseCalculation)
    (gaugeLocalSetup :
      context.framework.GaugeInvariantPlasmaLocalSetup)
    (undressedSetup :
      context.framework.UndressedMatterResponseSetup)
    (undressedCriterion :
      context.framework.UndressedResponseSpectrumCriterion)
    (conversionLocalSetup :
      context.framework.SuperconductingConversionLocalSetup)
    (conversionCalculation :
      context.framework.CoulombModeConversionCalculation)
    (representationNoninvariant :
      context.framework.representationStateNotGaugeInvariant
        context.framework.superconductingVacuum)
    (observableInvariant :
      context.framework.observableGaugeInvariancePreserved
        context.framework.superconductor)
    (analogyLocalSetup :
      context.framework.RelativisticAnalogyLocalSetup)
    (analogyInterpretation :
      context.framework.RelativisticAnalogyInterpretation)
    (programScope : context.framework.ProgramScope) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds :=
  all_routes_are_semantically_realizable context matterSetup
    goldstoneCalculation plasmaSetup plasmaCalculation gaugeLocalSetup
      undressedSetup undressedCriterion conversionLocalSetup
        conversionCalculation representationNoninvariant observableInvariant
          analogyLocalSetup analogyInterpretation programScope

end SemanticContext

end PhysicsLogic.Papers.Anderson1963
