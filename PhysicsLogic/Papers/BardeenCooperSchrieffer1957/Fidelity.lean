import PhysicsLogic.Papers.BardeenCooperSchrieffer1957.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for the Original BCS Superconductivity Paper

The independently reviewed ledgers distinguish selected opposite-momentum
pairing, a variationally lower state, metastable persistent-current premises,
the self-consistent spectral gap and its interpretive bridge, thermal gap
closure, equilibrium and coherence evidence, the printed long-wavelength
response formulas, Meissner interpretation, penetration agreement, and the
paper's explicitly open transport and strong-coupling extensions.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.BardeenCooperSchrieffer1957

open PhysicsLogic.Logic
open PhysicsLogic.Framework

namespace Fidelity

def attractivePairChannelDependencySteps : List StepId :=
  [.derivePairChannel, .stateAttractionSetup, .supplyAttractionCalculation]

def pairedVariationalGroundStateDependencySteps : List StepId :=
  [.deriveLowerPairedState, .assembleGroundSetup, .derivePairChannel,
    .stateAttractionSetup, .supplyAttractionCalculation,
    .stateGroundLocalSetup, .supplyGroundCalculation]

def qualifiedPersistentCurrentDependencySteps : List StepId :=
  [.deriveQualifiedPersistentCurrent, .deriveCollectiveCurrentBarrier,
    .assemblePersistentCurrentSetup, .derivePairChannel,
    .stateAttractionSetup, .supplyAttractionCalculation,
    .statePersistentCurrentLocalSetup, .supplyPersistentCurrentCalculation,
    .stateMacroscopicRearrangementRarity, .statePersistentCurrentBridge]

def selfConsistentGapSolutionDependencySteps : List StepId :=
  [.deriveGapSolution, .assembleGapSetup, .deriveLowerPairedState,
    .assembleGroundSetup, .derivePairChannel, .stateAttractionSetup,
    .supplyAttractionCalculation, .stateGroundLocalSetup,
    .supplyGroundCalculation, .stateGapLocalSetup, .supplyGapCalculation]

def finiteQuasiparticleGapDependencySteps : List StepId :=
  [.deriveFiniteGap, .deriveGapSolution, .assembleGapSetup,
    .deriveLowerPairedState, .assembleGroundSetup, .derivePairChannel,
    .stateAttractionSetup, .supplyAttractionCalculation,
    .stateGroundLocalSetup, .supplyGroundCalculation, .stateGapLocalSetup,
    .supplyGapCalculation, .stateGapBridge]

def finiteTemperatureTransitionDependencySteps : List StepId :=
  [.deriveTransition, .assembleTemperatureSetup, .deriveFiniteGap,
    .deriveGapSolution, .assembleGapSetup, .deriveLowerPairedState,
    .assembleGroundSetup, .derivePairChannel, .stateAttractionSetup,
    .supplyAttractionCalculation, .stateGroundLocalSetup,
    .supplyGroundCalculation, .stateGapLocalSetup, .supplyGapCalculation,
    .stateGapBridge, .stateTemperatureLocalSetup,
    .supplyTemperatureCalculation]

def criticalGapLimitingExplanationDependencySteps : List StepId :=
  [.deriveGapLimitingExplanation, .assembleGapSetup,
    .deriveLowerPairedState, .assembleGroundSetup, .derivePairChannel,
    .stateAttractionSetup, .supplyAttractionCalculation,
    .stateGroundLocalSetup, .supplyGroundCalculation, .stateGapLocalSetup,
    .supplyGapCalculation, .stateGapBridge, .assembleTemperatureSetup,
    .deriveFiniteGap, .deriveGapSolution, .stateTemperatureLocalSetup,
    .supplyTemperatureCalculation, .supplyTemperatureFamilyLimit]

def equilibriumAgreementDependencySteps : List StepId :=
  [.deriveEquilibriumAgreement, .deriveThermoRelations,
    .assembleThermoSetup, .deriveGapSolution, .assembleGapSetup,
    .deriveLowerPairedState, .assembleGroundSetup, .derivePairChannel,
    .stateAttractionSetup, .supplyAttractionCalculation,
    .stateGroundLocalSetup, .supplyGroundCalculation, .stateGapLocalSetup,
    .supplyGapCalculation, .deriveTransition, .assembleTemperatureSetup,
    .deriveFiniteGap, .stateGapBridge, .stateTemperatureLocalSetup,
    .supplyTemperatureCalculation, .supplyThermoCalculation,
    .stateEquilibriumBridge]

def coherenceAgreementDependencySteps : List StepId :=
  [.deriveCoherenceAgreement, .deriveCoherenceResults,
    .assembleCoherenceSetup, .deriveFiniteGap, .deriveGapSolution,
    .assembleGapSetup, .deriveLowerPairedState, .assembleGroundSetup,
    .derivePairChannel, .stateAttractionSetup, .supplyAttractionCalculation,
    .stateGroundLocalSetup, .supplyGroundCalculation, .stateGapLocalSetup,
    .supplyGapCalculation, .stateGapBridge, .stateCoherenceLocalSetup,
    .supplyCoherenceCalculation, .stateCoherenceBridge]

def longWavelengthResponseFormulaDependencySteps : List StepId :=
  [.retainResponseFormulaPackage, .deriveResponseResults,
    .assembleResponseSetup, .deriveCoherenceResults,
    .assembleCoherenceSetup, .deriveFiniteGap, .deriveGapSolution,
    .assembleGapSetup, .deriveLowerPairedState, .assembleGroundSetup,
    .derivePairChannel, .stateAttractionSetup, .supplyAttractionCalculation,
    .stateGroundLocalSetup, .supplyGroundCalculation, .stateGapLocalSetup,
    .supplyGapCalculation, .stateGapBridge, .stateCoherenceLocalSetup,
    .supplyCoherenceCalculation, .stateResponseLocalSetup,
    .supplyResponseCalculation, .stateMeissnerBridge]

def meissnerAndNonlocalResponseDependencySteps : List StepId :=
  [.deriveResponseResults, .assembleResponseSetup, .deriveCoherenceResults,
    .assembleCoherenceSetup, .deriveFiniteGap, .deriveGapSolution,
    .assembleGapSetup, .deriveLowerPairedState, .assembleGroundSetup,
    .derivePairChannel, .stateAttractionSetup, .supplyAttractionCalculation,
    .stateGroundLocalSetup, .supplyGroundCalculation, .stateGapLocalSetup,
    .supplyGapCalculation, .stateGapBridge, .stateCoherenceLocalSetup,
    .supplyCoherenceCalculation, .stateResponseLocalSetup,
    .supplyResponseCalculation, .stateMeissnerBridge]

def penetrationAgreementDependencySteps : List StepId :=
  [.derivePenetrationAgreement, .deriveResponseResults,
    .assembleResponseSetup, .deriveCoherenceResults,
    .assembleCoherenceSetup, .deriveFiniteGap, .deriveGapSolution,
    .assembleGapSetup, .deriveLowerPairedState, .assembleGroundSetup,
    .derivePairChannel, .stateAttractionSetup, .supplyAttractionCalculation,
    .stateGroundLocalSetup, .supplyGroundCalculation, .stateGapLocalSetup,
    .supplyGapCalculation, .stateGapBridge, .stateCoherenceLocalSetup,
    .supplyCoherenceCalculation, .stateResponseLocalSetup,
    .supplyResponseCalculation, .stateMeissnerBridge,
    .statePenetrationBridge]

def unresolvedExtensionsDependencySteps : List StepId :=
  [.retainOpenExtensions, .stateApproximationScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .pairChannel,
     expectedSteps := attractivePairChannelDependencySteps },
   { claim := .lowerPairedState,
     expectedSteps := pairedVariationalGroundStateDependencySteps },
   { claim := .persistentConclusion,
     expectedSteps := qualifiedPersistentCurrentDependencySteps },
   { claim := .gapSolution,
     expectedSteps := selfConsistentGapSolutionDependencySteps },
   { claim := .finiteGap,
     expectedSteps := finiteQuasiparticleGapDependencySteps },
   { claim := .transition,
     expectedSteps := finiteTemperatureTransitionDependencySteps },
   { claim := .limitingExplanation,
     expectedSteps := criticalGapLimitingExplanationDependencySteps },
   { claim := .equilibriumAgreement,
     expectedSteps := equilibriumAgreementDependencySteps },
   { claim := .coherenceAgreement,
     expectedSteps := coherenceAgreementDependencySteps },
   { claim := .responseFormula,
     expectedSteps := longWavelengthResponseFormulaDependencySteps },
   { claim := .responseResults,
     expectedSteps := meissnerAndNonlocalResponseDependencySteps },
   { claim := .penetrationAgreement,
     expectedSteps := penetrationAgreementDependencySteps },
   { claim := .openExtensions,
     expectedSteps := unresolvedExtensionsDependencySteps },
   { claim := .thermoRelations,
     expectedSteps :=
       [.deriveThermoRelations, .assembleThermoSetup, .deriveGapSolution, .assembleGapSetup,
        .deriveLowerPairedState, .assembleGroundSetup, .derivePairChannel,
        .stateAttractionSetup, .supplyAttractionCalculation, .stateGroundLocalSetup,
        .supplyGroundCalculation, .stateGapLocalSetup, .supplyGapCalculation,
        .deriveTransition, .assembleTemperatureSetup, .deriveFiniteGap, .stateGapBridge,
        .stateTemperatureLocalSetup, .supplyTemperatureCalculation, .supplyThermoCalculation] },
   { claim := .coherenceResults,
     expectedSteps :=
       [.deriveCoherenceResults, .assembleCoherenceSetup, .deriveFiniteGap,
        .deriveGapSolution, .assembleGapSetup, .deriveLowerPairedState,
        .assembleGroundSetup, .derivePairChannel, .stateAttractionSetup,
        .supplyAttractionCalculation, .stateGroundLocalSetup, .supplyGroundCalculation,
        .stateGapLocalSetup, .supplyGapCalculation, .stateGapBridge,
        .stateCoherenceLocalSetup, .supplyCoherenceCalculation] }
  ]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .pairChannel,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .lowerPairedState,
     expectedStatuses :=
       [.paperDerivation, .controlledApproximation, .physicalPrinciple] },
   { claim := .persistentConclusion,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple,
         .authorExpectation, .interpretiveInference] },
   { claim := .gapSolution,
     expectedStatuses :=
       [.paperDerivation, .controlledApproximation, .physicalPrinciple] },
   { claim := .finiteGap,
     expectedStatuses :=
       [.paperDerivation, .controlledApproximation, .physicalPrinciple] },
   { claim := .transition,
     expectedStatuses :=
       [.paperDerivation, .controlledApproximation, .physicalPrinciple] },
   { claim := .limitingExplanation,
     expectedStatuses :=
       [.paperDerivation, .controlledApproximation, .physicalPrinciple] },
   { claim := .equilibriumAgreement,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple,
         .controlledApproximation, .interpretiveInference] },
   { claim := .coherenceAgreement,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple,
         .controlledApproximation, .interpretiveInference] },
   { claim := .responseFormula,
     expectedStatuses :=
       [.paperDerivation, .controlledApproximation, .physicalPrinciple] },
   { claim := .responseResults,
     expectedStatuses :=
       [.paperDerivation, .controlledApproximation, .physicalPrinciple] },
   { claim := .penetrationAgreement,
     expectedStatuses :=
       [.paperDerivation, .controlledApproximation,
         .physicalPrinciple, .interpretiveInference] },
   { claim := .openExtensions,
     expectedStatuses := [.openObligation] },
   { claim := .thermoRelations,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .coherenceResults,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .controlledApproximation] }
  ]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .attractivePairing, expectedRoutes := [] },
   { route := .pairedGroundState, expectedRoutes := [.attractivePairing] },
   { route := .persistentCurrent,
     expectedRoutes := [.attractivePairing] },
   { route := .zeroTemperatureGap,
     expectedRoutes := [.pairedGroundState] },
   { route := .finiteTemperatureTransition,
     expectedRoutes := [.zeroTemperatureGap] },
   { route := .thermodynamics,
     expectedRoutes := [.finiteTemperatureTransition] },
   { route := .coherenceFactors,
     expectedRoutes := [.zeroTemperatureGap] },
   { route := .electromagneticResponse,
     expectedRoutes := [.coherenceFactors] },
   { route := .approximationBoundary, expectedRoutes := [] }]

inductive BoundaryId where
  | namedMeissnerResponseNotPrintedResponseFormulas
  | namedGapNotEquationTwoForty
  | namedDispersionNotEquationTwoFifty
  | namedPairBreakingNotEquationTwoFortyNine
  | namedThresholdNotPairExcitationMinimumWithoutDispersion
  | lowerVariationalEnergyNotFiniteSpectralGap
  | netAttractionNotSelectedPairChannel
  | positiveSubcriticalGapNotCriticalClosure
  | endpointGapNotCriticalSquareRootProfile
  | endpointGapNotContinuousCriticalClosure
  | squareRootProfileNotExactFiniteTemperatureValue
  | positiveStationaryPointNotFreeEnergyMinimum
  | gapFamilyMinimumNotAllVariationalStates
  | continuousEquilibriumNotPositiveHeatJump
  | finiteShellNotExactInfiniteLimitHeatJump
  | printedGapCoefficientNotExactPrintedSlope
  | opposingCurrentNotMagneticFieldExpulsion
  | fixedMomentumBarrierNotRareRearrangement
  | fixedMomentumBarrierNotPersistentCurrent
  | equilibriumAgreementNotCompletedTransportTheory
  | phononMassScalingNotFixedElectronicPairingFactor
  | phononMassScalingNotTransitionTemperatureIsotopeScaling
  | finiteTemperatureGapNotZeroTemperatureGap
  | matchingGapValueNotActualLondonDerivative
  | transverseLondonLimitNotLongitudinalGaugeRestoration
  | finiteWavevectorOppositionNotLondonLimit
deriving DecidableEq, Repr

open SuperconductivityFramework.Countermodels
open LongWavelengthMeissnerFormulaReadout.Countermodels
open Thermal.Controls

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedMeissnerResponseNotPrintedResponseFormulas =>
      PaperFidelity.Separates
        (NamedLongWavelengthMeissnerOutputAt
          wrongNamedLongWavelengthMeissnerFormulaReadout)
        wrongNamedLongWavelengthMeissnerFormulaReadout.SourceFormulaAt
  | .namedGapNotEquationTwoForty =>
      PaperFidelity.Separates
        namedGapWithoutEquationTwoForty.NamedNontrivialGap
        namedGapWithoutEquationTwoForty.EquationTwoFortyGapValue
  | .namedDispersionNotEquationTwoFifty =>
      PaperFidelity.Separates
        namedDispersionWithoutEquationTwoFifty.NamedQuasiparticleDispersion
        namedDispersionWithoutEquationTwoFifty.EquationTwoFiftyDispersionValue
  | .namedPairBreakingNotEquationTwoFortyNine =>
      PaperFidelity.Separates
        namedThresholdWithoutEquationTwoFortyNine.NamedPairBreakingThreshold
        namedThresholdWithoutEquationTwoFortyNine.EquationTwoFortyNineThresholdValue
  | .namedThresholdNotPairExcitationMinimumWithoutDispersion =>
      PaperFidelity.Separates
        (namedPositiveQuasiparticleBelowClaimedThreshold.NamedQuasiparticleDispersion ∧
          namedPositiveQuasiparticleBelowClaimedThreshold.EquationTwoFortyNineThresholdValue)
        namedPositiveQuasiparticleBelowClaimedThreshold.PairThresholdBoundsTwoQuasiparticles
  | .lowerVariationalEnergyNotFiniteSpectralGap =>
      PaperFidelity.Separates
        lowerEnergyWithoutGap.LowersNormalStateEnergy
        lowerEnergyWithoutGap.FiniteQuasiparticleGap
  | .netAttractionNotSelectedPairChannel =>
      PaperFidelity.Separates
        netAttractionWithoutSelectedPairChannel.NetAttraction
        netAttractionWithoutSelectedPairChannel.SelectedPairChannel
  | .positiveSubcriticalGapNotCriticalClosure =>
      PaperFidelity.Separates
        (0 < constantGap.gap (1 / 2))
        (constantGap.gap constantGap.criticalTemperature = 0)
  | .endpointGapNotCriticalSquareRootProfile =>
      PaperFidelity.Separates
        (endpointGap.gap endpointGap.criticalTemperature = 0)
        endpointGap.HasSquareRootLeadingProfile
  | .endpointGapNotContinuousCriticalClosure =>
      PaperFidelity.Separates
        (endpointGap.gap endpointGap.criticalTemperature = 0)
        (Filter.Tendsto endpointGap.gap endpointGap.criticalApproach (nhds 0))
  | .squareRootProfileNotExactFiniteTemperatureValue =>
      PaperFidelity.Separates
        (correctedProfile.HasSquareRootLeadingProfile ∧ correctedProfile.PrintedGapCoefficientControlledAt)
        (correctedProfile.gap (3 / 4) = correctedProfile.printedGapPrediction (3 / 4))
  | .positiveStationaryPointNotFreeEnergyMinimum =>
      PaperFidelity.Separates
        (HasDerivAt (unstableTrial.freeEnergy (1 / 2)) 0 1)
        (unstableTrial.FreeEnergyMinimumAt (1 / 2) 1)
  | .gapFamilyMinimumNotAllVariationalStates =>
      PaperFidelity.Separates
        (incompleteTrialFamily.FreeEnergyMinimumAt (1 / 2) 0 ∧
          competitorEnergy false = incompleteTrialFamily.freeEnergy (1 / 2) 0)
        (∀ state : Bool, competitorEnergy false <= competitorEnergy state)
  | .continuousEquilibriumNotPositiveHeatJump =>
      PaperFidelity.Separates
        ((∀ temperature, temperature < 1 -> 0 < higherOrderTrial.gap temperature ∧
            higherOrderTrial.FreeEnergyMinimumAt temperature (higherOrderTrial.gap temperature)) ∧
          higherOrderTrial.gap higherOrderTrial.criticalTemperature = 0 ∧
          Filter.Tendsto higherOrderTrial.gap higherOrderTrial.criticalApproach (nhds 0) ∧
          Filter.Tendsto (fun temperature => higherOrderTrial.pairedFreeEnergy temperature - higherOrderTrial.normalFreeEnergy temperature)
            higherOrderTrial.criticalApproach (nhds 0) ∧
          Filter.Tendsto (fun temperature => higherOrderTrial.pairedEntropy temperature - higherOrderTrial.normalEntropy temperature)
            higherOrderTrial.criticalApproach (nhds 0))
        (∃ jump, 0 < jump ∧ Filter.Tendsto higherOrderTrial.heatDifference higherOrderTrial.criticalApproach (nhds jump))
  | .finiteShellNotExactInfiniteLimitHeatJump =>
      PaperFidelity.Separates
        (finiteJumpTrial.PhysicalDomainAt ∧ finiteJumpTrial.SecondOrderCriticalPointAt)
        (finiteJumpTrial.criticalHeatJump = finiteJumpTrial.leadingCriticalHeatJump)
  | .printedGapCoefficientNotExactPrintedSlope =>
      PaperFidelity.Separates
        (∀ temperature, printedLeadingCurve.gap temperature = printedLeadingCurve.printedGapPrediction temperature)
        printedLeadingCurve.CriticalGapSlopeAt
  | .opposingCurrentNotMagneticFieldExpulsion =>
      PaperFidelity.Separates
        opposingCurrentWithoutFieldExpulsion.OpposingCurrent
        opposingCurrentWithoutFieldExpulsion.FieldExpelled
  | .fixedMomentumBarrierNotRareRearrangement =>
      PaperFidelity.Separates
        barrierWithoutPersistence.FixedMomentumBarrier
        barrierWithoutPersistence.MacroscopicRearrangementRare
  | .fixedMomentumBarrierNotPersistentCurrent =>
      PaperFidelity.Separates
        barrierWithoutPersistence.FixedMomentumBarrier
        barrierWithoutPersistence.PersistentCurrent
  | .equilibriumAgreementNotCompletedTransportTheory =>
      PaperFidelity.Separates
        equilibriumAgreementWithoutTransport.EquilibriumAgreement
        equilibriumAgreementWithoutTransport.TransportCalculationCompleted
  | .phononMassScalingNotFixedElectronicPairingFactor =>
      PaperFidelity.Separates
        (phononScalingWithChangedElectronicFactor.PhononMassScaling ∧
          phononScalingWithChangedElectronicFactor.EquationThreeTwentyNineValues)
        phononScalingWithChangedElectronicFactor.ElectronicPairingFactorFixed
  | .phononMassScalingNotTransitionTemperatureIsotopeScaling =>
      PaperFidelity.Separates
        (phononScalingWithChangedElectronicFactor.PhononMassScaling ∧
          phononScalingWithChangedElectronicFactor.EquationThreeTwentyNineValues)
        phononScalingWithChangedElectronicFactor.TransitionTemperatureMassScaling
  | .finiteTemperatureGapNotZeroTemperatureGap =>
      PaperFidelity.Separates
        (ActualResponseControls.responseReadout.SourceFormulaAt ∧
          Filter.Tendsto ActualResponseControls.gapCurve Filter.atTop (nhds 1))
        (ActualResponseControls.responseReadout.gapMagnitudeValue = 1)
  | .matchingGapValueNotActualLondonDerivative =>
      PaperFidelity.Separates
        (ActualResponseControls.frozenGapReadout.FormulaDomainAt ∧
          ActualResponseControls.frozenGapReadout.gapAtInverseTemperature
            ActualResponseControls.frozenGapReadout.inverseTemperatureValue =
              ActualResponseControls.frozenGapReadout.gapMagnitudeValue ∧
          ActualResponseControls.frozenGapReadout.toSpatialResponseFamily.NonvacuousTransverseLondonLimitAt
              ActualResponseControls.frozenGapReadout.londonStiffness)
        ActualResponseControls.frozenGapReadout.EquationFiveTwentyFiveLondonConstantFormulaAt
  | .transverseLondonLimitNotLongitudinalGaugeRestoration =>
      PaperFidelity.Separates
        (ActualResponseControls.responseReadout.toSpatialResponseFamily.NonvacuousTransverseLondonLimitAt
          ActualResponseControls.responseReadout.londonStiffness)
        (SpatialCurrentResponse.GaugeInvariantAt
          (ActualResponseControls.responseReadout.toSpatialResponseFamily.kernelAt 1)
          ActualResponseControls.direction)
  | .finiteWavevectorOppositionNotLondonLimit =>
      PaperFidelity.Separates
        (∀ radius : Real, 0 < radius ->
          SpatialCurrentResponse.GaugeInvariantAt
            (ActualResponseControls.normalResponseFamily.kernelAt radius)
            (radius • ActualResponseControls.direction) ∧
          (ActualResponseControls.normalResponseFamily.modeAt radius).NonvacuousTransverseResponseAt)
        (∃ stiffness : Real,
          ActualResponseControls.normalResponseFamily.NonvacuousTransverseLondonLimitAt stiffness)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 22000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedMeissnerResponseNotPrintedResponseFormulas =>
      exact named_long_wavelength_response_does_not_supply_printed_formulas
  | namedGapNotEquationTwoForty =>
      exact named_nontrivial_gap_does_not_supply_equation_two_forty_formula
  | namedDispersionNotEquationTwoFifty =>
      exact named_dispersion_does_not_supply_equation_two_fifty_formula
  | namedPairBreakingNotEquationTwoFortyNine =>
      exact named_pair_breaking_does_not_supply_equation_two_forty_nine_threshold
  | namedThresholdNotPairExcitationMinimumWithoutDispersion =>
      exact named_threshold_does_not_exclude_subgap_pair_excitations
  | lowerVariationalEnergyNotFiniteSpectralGap =>
      exact lower_variational_energy_does_not_by_itself_establish_a_gap
  | netAttractionNotSelectedPairChannel =>
      obtain ⟨attraction, _amplitude, _momentum, _spin, notSelected⟩ :=
        net_attraction_alone_does_not_supply_selected_pair_channel
      exact ⟨attraction, notSelected⟩
  | positiveSubcriticalGapNotCriticalClosure =>
      exact a_positive_subcritical_gap_does_not_force_a_zero_critical_endpoint
  | endpointGapNotCriticalSquareRootProfile =>
      exact a_zero_endpoint_does_not_supply_a_square_root_leading_profile
  | endpointGapNotContinuousCriticalClosure =>
      have result := a_zero_endpoint_does_not_force_the_actual_gap_to_close_continuously
      exact ⟨result.1, result.2.2⟩
  | squareRootProfileNotExactFiniteTemperatureValue =>
      obtain ⟨profile, estimate, difference⟩ :=
        a_genuine_leading_profile_does_not_make_the_selected_finite_temperature_formula_exact
      refine ⟨⟨profile, estimate⟩, ?_⟩
      intro exactValue
      rw [exactValue, sub_self] at difference
      norm_num at difference
  | positiveStationaryPointNotFreeEnergyMinimum =>
      exact a_positive_stationary_point_need_not_minimize_the_actual_free_energy
  | gapFamilyMinimumNotAllVariationalStates =>
      obtain ⟨minimum, represented, notGlobal, _notReduced⟩ :=
        a_gap_family_minimum_does_not_cover_an_unrepresented_lower_energy_state
      exact ⟨⟨minimum, represented⟩, notGlobal⟩
  | continuousEquilibriumNotPositiveHeatJump =>
      exact ⟨⟨the_higher_order_trial_selects_both_equilibrium_branches.1,
          the_higher_order_trial_closes_its_gap_and_matches_free_energy_and_entropy⟩,
        equilibrium_gap_closure_and_entropy_matching_do_not_force_a_positive_heat_jump.2⟩
  | finiteShellNotExactInfiniteLimitHeatJump =>
      have domain := the_trial_data_have_a_physical_thermal_domain (Real.tanh 1 / 2)
      have result := finiteJumpTrial.retaining_a_finite_shell_does_not_give_the_exact_infinite_limit_heat_jump
        domain (the_trial_squared_gap_derivative_is_computed _)
      exact ⟨⟨domain, actual_trial_thermodynamics_realizes_a_finite_heat_jump_transition⟩, ne_of_lt result.2.1⟩
  | printedGapCoefficientNotExactPrintedSlope =>
      have result := the_printed_coefficients_are_not_jointly_exact_for_the_printed_curve
      exact ⟨result.1, result.2.2⟩
  | opposingCurrentNotMagneticFieldExpulsion =>
      exact opposing_current_relation_requires_field_expulsion_bridge
  | fixedMomentumBarrierNotRareRearrangement =>
      obtain ⟨barrier, notRare, _decay, _notPersistent⟩ :=
        fixed_pair_momentum_barrier_does_not_by_itself_establish_persistence
      exact ⟨barrier, notRare⟩
  | fixedMomentumBarrierNotPersistentCurrent =>
      obtain ⟨barrier, _notRare, _decay, notPersistent⟩ :=
        fixed_pair_momentum_barrier_does_not_by_itself_establish_persistence
      exact ⟨barrier, notPersistent⟩
  | equilibriumAgreementNotCompletedTransportTheory =>
      exact empirical_agreement_does_not_complete_transport_theory
  | phononMassScalingNotFixedElectronicPairingFactor =>
      obtain ⟨phonon, equation, notFixed, _notScaling⟩ :=
        phonon_mass_scaling_without_fixed_electronic_factor_does_not_supply_isotope_scaling
      exact ⟨⟨phonon, equation⟩, notFixed⟩
  | phononMassScalingNotTransitionTemperatureIsotopeScaling =>
      obtain ⟨phonon, equation, _notFixed, notScaling⟩ :=
        phonon_mass_scaling_without_fixed_electronic_factor_does_not_supply_isotope_scaling
      exact ⟨⟨phonon, equation⟩, notScaling⟩
  | finiteTemperatureGapNotZeroTemperatureGap =>
      obtain ⟨formula, limit, distinct⟩ :=
        ActualResponseControls.finite_temperature_gap_is_not_the_zero_temperature_gap
      exact ⟨⟨formula, limit⟩, distinct⟩
  | matchingGapValueNotActualLondonDerivative =>
      obtain ⟨domain, selected, response, notFormula⟩ :=
        ActualResponseControls.matching_gap_value_does_not_supply_the_london_derivative_formula
      exact ⟨⟨domain, selected, response⟩, notFormula⟩
  | transverseLondonLimitNotLongitudinalGaugeRestoration =>
      exact ActualResponseControls.london_limit_does_not_establish_longitudinal_gauge_restoration
  | finiteWavevectorOppositionNotLondonLimit =>
      obtain ⟨opposes, notLondon⟩ :=
        ActualResponseControls.finite_wavevector_opposition_does_not_supply_a_london_limit
      refine ⟨?_, ?_⟩
      · intro radius positive
        exact ⟨ActualResponseControls.normal_response_is_gauge_invariant_at_finite_wavevector radius,
          opposes radius positive⟩
      · rintro ⟨stiffness, response⟩
        exact notLondon stiffness response

theorem fidelity_certificate
    {T : BCSTypes}
    (context : SemanticContext T)
    (pairing : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .attractivePairing)
    (ground : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .pairedGroundState)
    (persistent : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .persistentCurrent)
    (gap : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .zeroTemperatureGap)
    (transition : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteTemperatureTransition)
    (thermodynamics : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .thermodynamics)
    (coherence : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .coherenceFactors)
    (response : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .electromagneticResponse)
    (scope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .approximationBoundary) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | attractivePairing => exact pairing
  | pairedGroundState => exact ground
  | persistentCurrent => exact persistent
  | zeroTemperatureGap => exact gap
  | finiteTemperatureTransition => exact transition
  | thermodynamics => exact thermodynamics
  | coherenceFactors => exact coherence
  | electromagneticResponse => exact response
  | approximationBoundary => exact scope

end Fidelity

end PhysicsLogic.Papers.BardeenCooperSchrieffer1957
