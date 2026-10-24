import PhysicsLogic.Papers.ForsterNelsonStephen1977.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for ForsterNelsonStephen1977

All original source claims preserve the selected momentum-shell velocity correlation, distinct model-A/B/C infrared behaviors, model-C hydrodynamic universality, the Galilean Ward identity, and perturbative and ultraviolet scope.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.ForsterNelsonStephen1977

open PhysicsLogic.Logic

namespace Fidelity

open EquationThreeNineFormulaReadout.Countermodels
open DynamicRGFramework.Countermodels
open RenormalizedVelocityResponse

def velocityScalingDependencySteps : List StepId :=
  [.establishVelocityScaling, .stateModelASetup, .supplyShellCalculation]

def modelAResultsDependencySteps : List StepId :=
  [.deriveModelAResults, .establishVelocityScaling, .stateModelASetup,
   .supplyShellCalculation, .supplyModelACalculation]

def modelBResultsDependencySteps : List StepId :=
  [.deriveModelBResults, .stateModelBForcing, .supplyModelBCalculation]

def modelCUniversalityDependencySteps : List StepId :=
  [.deriveModelCUniversality, .stateModelCFiniteBand, .supplyModelCFlowCalculation,
   .stateClassBridge]

def hydrodynamicReductionDependencySteps : List StepId :=
  [.deriveHydrodynamicReduction, .stateModelASetup, .deriveModelCUniversality,
   .stateModelCFiniteBand, .supplyModelCFlowCalculation, .stateClassBridge]

def allOrderResultDependencySteps : List StepId :=
  [.deriveAllOrderResult, .stateGalileanInvariance, .supplySymmetryCalculation]

def qualifiedScopeDependencySteps : List StepId :=
  [.retainQualifiedScope, .stateScopeAssessment]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .modelASetup, expectedSteps := [.stateModelASetup] },
   { claim := .shellCalculation, expectedSteps := [.supplyShellCalculation] },
   { claim := .velocityScaling, expectedSteps := velocityScalingDependencySteps },
   { claim := .modelACalculation, expectedSteps := [.supplyModelACalculation] },
   { claim := .modelAResults, expectedSteps := modelAResultsDependencySteps },
   { claim := .modelBForcing, expectedSteps := [.stateModelBForcing] },
   { claim := .modelBCalculation, expectedSteps := [.supplyModelBCalculation] },
   { claim := .modelBResults, expectedSteps := modelBResultsDependencySteps },
   { claim := .modelCFiniteBand, expectedSteps := [.stateModelCFiniteBand] },
   { claim := .modelCFlowCalculation, expectedSteps := [.supplyModelCFlowCalculation] },
   { claim := .classBridge, expectedSteps := [.stateClassBridge] },
   { claim := .modelCUniversality, expectedSteps := modelCUniversalityDependencySteps },
   { claim := .hydrodynamicReduction, expectedSteps := hydrodynamicReductionDependencySteps },
   { claim := .broadFiniteBandExpectation, expectedSteps := [.retainBroadFiniteBandExpectation] },
   { claim := .galileanInvariance, expectedSteps := [.stateGalileanInvariance] },
   { claim := .symmetryCalculation, expectedSteps := [.supplySymmetryCalculation] },
   { claim := .allOrderResult, expectedSteps := allOrderResultDependencySteps },
   { claim := .scopeAssessment, expectedSteps := [.stateScopeAssessment] },
   { claim := .qualifiedScope, expectedSteps := qualifiedScopeDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .modelASetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .shellCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .velocityScaling,
     expectedStatuses := [.controlledApproximation, .physicalPrinciple] },
   { claim := .modelACalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .modelAResults,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .physicalPrinciple] },
   { claim := .modelBForcing,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .modelBCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .modelBResults,
     expectedStatuses := [.controlledApproximation, .physicalPrinciple] },
   { claim := .modelCFiniteBand,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .modelCFlowCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .classBridge,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .modelCUniversality,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .hydrodynamicReduction,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .broadFiniteBandExpectation,
     expectedStatuses := [.authorExpectation] },
   { claim := .galileanInvariance,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .symmetryCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .allOrderResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .scopeAssessment,
     expectedStatuses := [.openObligation] },
   { claim := .qualifiedScope,
     expectedStatuses := [.openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .dynamicRGConstruction, expectedRoutes := [] },
   { route := .modelAInfrared, expectedRoutes := [.dynamicRGConstruction] },
   { route := .modelBInfrared, expectedRoutes := [] },
   { route := .modelCUniversality, expectedRoutes := [] },
   { route := .hydrodynamicSlowModes, expectedRoutes := [.dynamicRGConstruction, .modelCUniversality] },
   { route := .galileanWardIdentity, expectedRoutes := [] },
   { route := .scope, expectedRoutes := [] }]

inductive BoundaryId where
  | namedVelocityScalingNotPrintedEquationThreeNine
  | predictionMatchingNotControlledRGScaling
  | vacuousScalingBridgeNotControlledRoute
  | controlledShellStepNotVelocityScaling
  | selectedVelocitySectorNotAllObservables
  | oneControlledScaleNotAllScales
  | nonzeroWaveVectorNotCrossProjector
  | crossProjectorNotPositiveSpectralAmplitude
  | positiveSpectralAmplitudeNotCrossCorrelation
  | crossCorrelationAmplitudeNotProjectorSign
  | positiveShellNotDistinctFrequencyRescaling
  | distinctRescalingsNotRunningCoupling
  | runningCouplingNotNonzeroCorrelation
  | vanishingModelAZeroModeNotQuadraticForcing
  | nonzeroModelBZeroModeNotVanishingModelA
  | vanishingModelCZeroModeNotFinitePulse
  | finitePulseNotVanishingZeroMode
  | finitePulseNotPositiveLowerCutoff
  | lowerCutoffNotInfraredScaleSeparation
  | finitePulseNotGeneratedQuadraticForce
  | generatedQuadraticForceNotShellDepth
  | quadraticForcingNotFluctuationDissipation
  | constantModelBForcingNotModelCPulse
  | modelACriticalDimensionNotModelBThreshold
  | aboveModelAThresholdNotBelowModelBThreshold
  | modelAExponentNotModelBExponent
  | modelBExponentNotModelAExponent
  | modelACriticalDimensionNotEquilibriumSpectrum
  | modelAAllOrderProtectionNotModelBAllOrderProof
  | positiveModelBOrderNotAllOrderProof
  | infraredScaleSeparationNotUltravioletControl
  | selectedModelCFlowNotAllFiniteBandUniversality
  | firstShellPointNotSecondShellDomain
  | updatedOneLoopFlowNotBareCouplingReset
  | realSpectrumNotComplexResponse
  | zeroWaveResponseNotViscosity
  | velocityRescalingNotForceReexpression
  | fixedResponseNotNoiseSpectrum
  | retainedRemainderNotLeadingTruncation
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedVelocityScalingNotPrintedEquationThreeNine =>
      PaperFidelity.Separates
        (NamedVelocityCorrelationScalingAt wrongNamedVelocityCorrelationScaling)
        (wrongNamedVelocityCorrelationScaling.SourceFormulaAt)
  | .predictionMatchingNotControlledRGScaling =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.CoarseGrainedScalingContext.Countermodels.uncontrolledMatching.SectorScalingAt () () () (fun _ => True))
        (PhysicsLogic.Framework.CoarseGrainedScalingContext.Countermodels.uncontrolledMatching.EstablishedSectorScalingAt () () () (fun _ => True))
  | .vacuousScalingBridgeNotControlledRoute =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.CoarseGrainedScalingContext.Countermodels.uncontrolledMatching.ScalingBridgeAt () () () (fun _ => True))
        (PhysicsLogic.Framework.CoarseGrainedScalingContext.Countermodels.uncontrolledMatching.ScalingRouteApplicableAt () () () (fun _ => True))
  | .controlledShellStepNotVelocityScaling =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.CoarseGrainedScalingContext.Countermodels.controlledWithoutPredictionMatching.ScalingStepApplicableAt () () ())
        (PhysicsLogic.Framework.CoarseGrainedScalingContext.Countermodels.controlledWithoutPredictionMatching.ScalingBridgeAt () () () (fun _ => True))
  | .selectedVelocitySectorNotAllObservables =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.CoarseGrainedScalingContext.Countermodels.selectedSectorOnly.EstablishedSectorScalingAt () () () (fun observable => observable))
        (PhysicsLogic.Framework.CoarseGrainedScalingContext.Countermodels.selectedSectorOnly.EstablishedSectorScalingAt () () () (fun _ => True))
  | .oneControlledScaleNotAllScales =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.CoarseGrainedScalingContext.Countermodels.selectedScaleOnly.EstablishedSectorScalingAt () true () (fun _ => True))
        (PhysicsLogic.Framework.CoarseGrainedScalingContext.Countermodels.selectedScaleOnly.EstablishedSectorScalingAt () false () (fun _ => True))
  | .nonzeroWaveVectorNotCrossProjector =>
      PaperFidelity.Separates
        (HasNonzeroFirstWaveComponentAt
          nonzeroWaveWithoutPrintedCrossProjector)
        (HasPrintedNegativeCrossProjectorAt
          nonzeroWaveWithoutPrintedCrossProjector)
  | .crossProjectorNotPositiveSpectralAmplitude =>
      PaperFidelity.Separates
        (HasPrintedNegativeCrossProjectorAt
          printedCrossProjectorWithoutPositiveSpectralAmplitude)
        (HasPositiveSpectralAmplitudeAt
          printedCrossProjectorWithoutPositiveSpectralAmplitude)
  | .positiveSpectralAmplitudeNotCrossCorrelation =>
      PaperFidelity.Separates
        (HasPositiveSpectralAmplitudeAt
          positiveAmplitudeWithoutPrintedCrossCorrelation)
        (HasPrintedCrossCorrelationAt
          positiveAmplitudeWithoutPrintedCrossCorrelation)
  | .crossCorrelationAmplitudeNotProjectorSign =>
      PaperFidelity.Separates
        (HasPrintedCrossCorrelationAt
          printedCrossCorrelationWithWrongProjectorSign)
        (HasNegativeCrossCorrelationAt
          printedCrossCorrelationWithWrongProjectorSign)
  | .positiveShellNotDistinctFrequencyRescaling =>
      PaperFidelity.Separates
        (HasPositiveShellParameterAt
          positiveShellWithoutDistinctFrequencyRescaling)
        (HasDistinctWaveAndFrequencyRescalingsAt
          positiveShellWithoutDistinctFrequencyRescaling)
  | .distinctRescalingsNotRunningCoupling =>
      PaperFidelity.Separates
        (HasDistinctWaveAndFrequencyRescalingsAt
          distinctRescalingsWithoutRunningCoupling)
        (HasDistinctBareAndRunningCouplingsAt
          distinctRescalingsWithoutRunningCoupling)
  | .runningCouplingNotNonzeroCorrelation =>
      PaperFidelity.Separates
        (HasDistinctBareAndRunningCouplingsAt
          runningCouplingWithoutNonzeroCorrelation)
        (HasNonzeroSelectedBareCorrelationAt
          runningCouplingWithoutNonzeroCorrelation)
  | .vanishingModelAZeroModeNotQuadraticForcing =>
      PaperFidelity.Separates
        (HasVanishingModelAZeroModeAt
          vanishingModelAZeroModeWithoutQuadraticSpectrum)
        (HasPrintedModelAInfraredQuadraticForcingAt
          vanishingModelAZeroModeWithoutQuadraticSpectrum)
  | .nonzeroModelBZeroModeNotVanishingModelA =>
      PaperFidelity.Separates
        (HasNonzeroModelBZeroModeAt
          nonzeroModelBWithoutVanishingModelA)
        (HasVanishingModelAZeroModeAt
          nonzeroModelBWithoutVanishingModelA)
  | .vanishingModelCZeroModeNotFinitePulse =>
      PaperFidelity.Separates
        (HasVanishingModelCZeroModeAt
          vanishingModelCZeroModeWithoutFiniteBandPulse)
        (HasNonzeroModelCFiniteBandPulseAt
          vanishingModelCZeroModeWithoutFiniteBandPulse)
  | .finitePulseNotVanishingZeroMode =>
      PaperFidelity.Separates
        (HasNonzeroModelCFiniteBandPulseAt
          finiteBandPulseWithoutVanishingZeroMode)
        (HasVanishingModelCZeroModeAt
          finiteBandPulseWithoutVanishingZeroMode)
  | .finitePulseNotPositiveLowerCutoff =>
      PaperFidelity.Separates
        (HasNonzeroModelCFiniteBandPulseAt
          finiteBandPulseWithoutPositiveLowerCutoff)
        (HasPositiveFiniteBandLowerCutoffAt
          finiteBandPulseWithoutPositiveLowerCutoff)
  | .lowerCutoffNotInfraredScaleSeparation =>
      PaperFidelity.Separates
        (HasPositiveFiniteBandLowerCutoffAt
          positiveLowerCutoffWithoutInfraredSeparation)
        (HasInfraredWaveNumberBelowFiniteBandAt
          positiveLowerCutoffWithoutInfraredSeparation)
  | .finitePulseNotGeneratedQuadraticForce =>
      PaperFidelity.Separates
        (HasNonzeroModelCFiniteBandPulseAt
          finiteBandPulseWithoutGeneratedQuadraticForce)
        (HasPrintedGeneratedInfraredQuadraticForcingAt
          finiteBandPulseWithoutGeneratedQuadraticForce)
  | .generatedQuadraticForceNotShellDepth =>
      PaperFidelity.Separates
        (HasPrintedGeneratedInfraredQuadraticForcingAt
          generatedQuadraticForceWithoutShellEliminationDepth)
        (HasPrintedFiniteShellEliminationDepthAt
          generatedQuadraticForceWithoutShellEliminationDepth)
  | .quadraticForcingNotFluctuationDissipation =>
      PaperFidelity.Separates
        (HasPrintedModelAInfraredQuadraticForcingAt
          quadraticModelAWithoutFluctuationDissipation)
        (HasPrintedModelAFluctuationDissipationAt
          quadraticModelAWithoutFluctuationDissipation)
  | .constantModelBForcingNotModelCPulse =>
      PaperFidelity.Separates
        (HasPrintedModelBInfraredConstantForcingAt
          vanishingModelCZeroModeWithoutFiniteBandPulse)
        (HasNonzeroModelCFiniteBandPulseAt
          vanishingModelCZeroModeWithoutFiniteBandPulse)
  | .modelACriticalDimensionNotModelBThreshold =>
      PaperFidelity.Separates
        (HasModelACriticalDimensionTwoAt
          modelACriticalDimensionWithoutModelBThreshold)
        (HasModelBCriticalDimensionFourAt
          modelACriticalDimensionWithoutModelBThreshold)
  | .aboveModelAThresholdNotBelowModelBThreshold =>
      PaperFidelity.Separates
        (HasPhysicalDimensionAboveModelAThresholdAt
          modelACriticalDimensionWithoutModelBThreshold)
        (HasPhysicalDimensionBelowModelBThresholdAt
          modelACriticalDimensionWithoutModelBThreshold)
  | .modelAExponentNotModelBExponent =>
      PaperFidelity.Separates
        (HasModelADynamicExponentTwoAt
          modelAExponentWithoutModelBAnomalousExponent)
        (HasPrintedModelBDynamicExponentAt
          modelAExponentWithoutModelBAnomalousExponent)
  | .modelBExponentNotModelAExponent =>
      PaperFidelity.Separates
        (HasPrintedModelBDynamicExponentAt
          modelBExponentWithoutModelAHydrodynamicExponent)
        (HasModelADynamicExponentTwoAt
          modelBExponentWithoutModelAHydrodynamicExponent)
  | .modelACriticalDimensionNotEquilibriumSpectrum =>
      PaperFidelity.Separates
        (HasModelACriticalDimensionTwoAt
          modelACriticalDimensionWithoutEquilibriumSpectrum)
        (HasPrintedModelAEquilibriumSpectrumAt
          modelACriticalDimensionWithoutEquilibriumSpectrum)
  | .modelAAllOrderProtectionNotModelBAllOrderProof =>
      PaperFidelity.Separates
        (HasModelAHigherOrderProtectionAt
          InfraredCriticalDimensionReadout.physicalThreeDimensionalDistinctCriticalRegimes)
        (HasModelBAllRequiredPerturbativeOrdersAt
          InfraredCriticalDimensionReadout.physicalThreeDimensionalDistinctCriticalRegimes)
  | .positiveModelBOrderNotAllOrderProof =>
      PaperFidelity.Separates
        (HasPositiveModelBPerturbativeOrderAt
          InfraredCriticalDimensionReadout.physicalThreeDimensionalDistinctCriticalRegimes)
        (HasModelBAllRequiredPerturbativeOrdersAt
          InfraredCriticalDimensionReadout.physicalThreeDimensionalDistinctCriticalRegimes)
  | .infraredScaleSeparationNotUltravioletControl =>
      PaperFidelity.Separates
        (HasInfraredUltravioletScaleSeparationAt
          InfraredCriticalDimensionReadout.physicalThreeDimensionalDistinctCriticalRegimes)
        (HasUltravioletInsideControlledInfraredWindowAt
          InfraredCriticalDimensionReadout.physicalThreeDimensionalDistinctCriticalRegimes)
  | .selectedModelCFlowNotAllFiniteBandUniversality =>
      PaperFidelity.Separates
        (HasSelectedFiniteBandUniversalityAt
          selectedFiniteBandWithoutAlternativeUniversality)
        (HasAlternativeFiniteBandUniversalityAt
          selectedFiniteBandWithoutAlternativeUniversality)
  | .firstShellPointNotSecondShellDomain =>
      PaperFidelity.Separates
        (EquationThreeNineFormulaReadout.gaussianShellReadout.SourceFormulaAt ∧
          EquationThreeNineFormulaReadout.gaussianShellReadout.PointDomainAt (3 / 8) 0)
        (EquationThreeNineFormulaReadout.gaussianShellReadout.TwoStepDomainAt
          EquationThreeNineFormulaReadout.gaussianShellReadout (3 / 8) 0)
  | .updatedOneLoopFlowNotBareCouplingReset =>
      PaperFidelity.Separates
        ((0 : Real) < (1 / 100) ∧
          TwoDimensionalOneLoopFlow.running (1 / 100) 100 = 1 / 300 ∧
          TwoDimensionalOneLoopFlow.running (TwoDimensionalOneLoopFlow.running (1 / 100) 100) 100 = 1 / 500 ∧
          TwoDimensionalOneLoopFlow.timeExponent (1 / 100) 100 +
            TwoDimensionalOneLoopFlow.timeExponent (1 / 300) 100 =
              TwoDimensionalOneLoopFlow.timeExponent (1 / 100) 200)
        (TwoDimensionalOneLoopFlow.timeExponent (1 / 100) 100 +
          TwoDimensionalOneLoopFlow.timeExponent (1 / 100) 100 =
            TwoDimensionalOneLoopFlow.timeExponent (1 / 100) 200)
  | .realSpectrumNotComplexResponse =>
      PaperFidelity.Separates
        (EqualRealAxisSpectra retardedViscosity advancedControlViscosity ∧
          (∀ frequency : Real, DissipativePoint 1 1 (retardedViscosity frequency) ∧
            DissipativePoint 1 1 (advancedControlViscosity frequency)))
        (response 1 1 1 (retardedViscosity 1) = response 1 1 1 (advancedControlViscosity 1))
  | .zeroWaveResponseNotViscosity =>
      PaperFidelity.Separates
        (response 1 0 1 1 = Complex.I ∧ response 1 0 1 2 = Complex.I)
        ((1 : Complex) = 2)
  | .velocityRescalingNotForceReexpression =>
      PaperFidelity.Separates
        ((∀ amplitude, VelocityProbeResponse.Countermodels.linearProbe 2 amplitude =
            (2 : Real) • VelocityProbeResponse.Countermodels.linearProbe 1 amplitude) ∧
          VelocityProbeResponse.ResponseDerivativeAt (VelocityProbeResponse.Countermodels.linearProbe 2) 2 ∧
          VelocityProbeResponse.ResponseDerivativeAt (VelocityProbeResponse.Countermodels.linearProbe 1) 1)
        (VelocityProbeResponse.VelocityAndForceReexpressionAt
          (VelocityProbeResponse.Countermodels.linearProbe 2)
          (VelocityProbeResponse.Countermodels.linearProbe 1) 2 4)
  | .fixedResponseNotNoiseSpectrum =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.RetardedLinearResponse.NonvacuousFrequencyResponseAt
            (VelocityProbeResponse.bareResponseKernel 1 1) 0 ∧
          VelocityProbeResponse.ModelAFluctuationDissipationAt 1
            (EquationThreeNineFormulaReadout.gaussianComponent 1 1 1 0)
            (PhysicsLogic.Framework.RetardedLinearResponse.frequencyResponse
              (VelocityProbeResponse.bareResponseKernel 1 1) 0) ∧
          VelocityProbeResponse.ModelAFluctuationDissipationAt 2
            (EquationThreeNineFormulaReadout.gaussianComponent 2 1 1 0)
            (PhysicsLogic.Framework.RetardedLinearResponse.frequencyResponse
              (VelocityProbeResponse.bareResponseKernel 1 1) 0))
        (EquationThreeNineFormulaReadout.gaussianComponent 1 1 1 0 =
          EquationThreeNineFormulaReadout.gaussianComponent 2 1 1 0)
  | .retainedRemainderNotLeadingTruncation =>
      PaperFidelity.Separates
        (0 < SelfConsistentViscosity.constantViscosityDiagnostic 1 ∧
          SelfConsistentViscosity.DifferentialEquationAt
            SelfConsistentViscosity.constantViscosityDiagnostic (fun _ => 1) (16 * Real.pi) 1)
        (SelfConsistentViscosity.DifferentialEquationAt
          SelfConsistentViscosity.constantViscosityDiagnostic (fun _ => 0) (16 * Real.pi) 1)

set_option maxRecDepth 1400000 in
set_option maxHeartbeats 1100000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedVelocityScalingNotPrintedEquationThreeNine =>
      exact named_velocity_scaling_does_not_supply_equation_three_nine
  | predictionMatchingNotControlledRGScaling =>
      exact PhysicsLogic.Framework.CoarseGrainedScalingContext.Countermodels.prediction_matching_without_control_does_not_establish_scaling
  | vacuousScalingBridgeNotControlledRoute =>
      have witness := PhysicsLogic.Framework.CoarseGrainedScalingContext.Countermodels.a_scaling_bridge_can_be_vacuous_without_a_controlled_step
      exact ⟨witness.1, witness.2.1⟩
  | controlledShellStepNotVelocityScaling =>
      exact PhysicsLogic.Framework.CoarseGrainedScalingContext.Countermodels.controlled_transformations_do_not_supply_prediction_scaling
  | selectedVelocitySectorNotAllObservables =>
      exact PhysicsLogic.Framework.CoarseGrainedScalingContext.Countermodels.selected_sector_scaling_does_not_imply_total_scaling
  | oneControlledScaleNotAllScales =>
      exact PhysicsLogic.Framework.CoarseGrainedScalingContext.Countermodels.established_scaling_at_one_scale_does_not_transfer_to_another
  | nonzeroWaveVectorNotCrossProjector =>
      exact a_nonzero_wave_vector_does_not_fix_the_transverse_cross_projector
  | crossProjectorNotPositiveSpectralAmplitude =>
      exact the_printed_cross_projector_does_not_supply_positive_spectral_amplitude
  | positiveSpectralAmplitudeNotCrossCorrelation =>
      exact positive_spectral_amplitude_does_not_fix_the_velocity_cross_correlation
  | crossCorrelationAmplitudeNotProjectorSign =>
      exact the_correlation_amplitude_relation_does_not_fix_the_projector_sign
  | positiveShellNotDistinctFrequencyRescaling =>
      exact a_positive_shell_parameter_does_not_separate_wave_and_frequency_rescaling
  | distinctRescalingsNotRunningCoupling =>
      exact distinct_wave_and_frequency_scales_do_not_force_coupling_running
  | runningCouplingNotNonzeroCorrelation =>
      exact running_couplings_do_not_supply_a_nonzero_velocity_correlation
  | vanishingModelAZeroModeNotQuadraticForcing =>
      exact vanishing_model_a_zero_mode_does_not_fix_quadratic_infrared_forcing
  | nonzeroModelBZeroModeNotVanishingModelA =>
      exact nonzero_model_b_zero_mode_does_not_impose_model_a_zero_mode
  | vanishingModelCZeroModeNotFinitePulse =>
      exact vanishing_model_c_zero_mode_does_not_supply_a_finite_band_pulse
  | finitePulseNotVanishingZeroMode =>
      exact a_nonzero_forcing_pulse_does_not_impose_a_vanishing_zero_mode
  | finitePulseNotPositiveLowerCutoff =>
      exact a_finite_band_pulse_does_not_supply_a_positive_lower_cutoff
  | lowerCutoffNotInfraredScaleSeparation =>
      exact a_positive_lower_cutoff_does_not_place_the_selected_scale_below_the_band
  | finitePulseNotGeneratedQuadraticForce =>
      exact a_finite_band_pulse_does_not_derive_generated_quadratic_infrared_force
  | generatedQuadraticForceNotShellDepth =>
      exact generated_quadratic_force_does_not_fix_finite_shell_elimination_depth
  | quadraticForcingNotFluctuationDissipation =>
      exact quadratic_model_a_forcing_does_not_fix_fluctuation_dissipation_normalization
  | constantModelBForcingNotModelCPulse =>
      exact constant_model_b_forcing_does_not_supply_a_model_c_finite_band_pulse
  | modelACriticalDimensionNotModelBThreshold =>
      exact the_model_a_critical_dimension_does_not_fix_the_model_b_critical_dimension
  | aboveModelAThresholdNotBelowModelBThreshold =>
      exact being_above_the_model_a_threshold_does_not_place_a_dimension_below_model_b
  | modelAExponentNotModelBExponent =>
      exact the_model_a_dynamic_exponent_does_not_fix_the_model_b_dynamic_exponent
  | modelBExponentNotModelAExponent =>
      exact the_model_b_anomalous_exponent_does_not_fix_model_a_hydrodynamics
  | modelACriticalDimensionNotEquilibriumSpectrum =>
      exact the_model_a_critical_dimension_does_not_fix_its_equilibrium_spectrum
  | modelAAllOrderProtectionNotModelBAllOrderProof =>
      exact model_a_higher_order_protection_does_not_prove_model_b_to_all_orders
  | positiveModelBOrderNotAllOrderProof =>
      exact a_positive_model_b_perturbative_order_does_not_prove_all_orders
  | infraredScaleSeparationNotUltravioletControl =>
      exact separated_infrared_and_ultraviolet_scales_do_not_control_ultraviolet_turbulence
  | selectedModelCFlowNotAllFiniteBandUniversality =>
      exact the_selected_model_c_flow_does_not_prove_universality_for_every_finite_band_force
  | firstShellPointNotSecondShellDomain =>
      obtain ⟨source, originalPoint, rejected⟩ :=
        EquationThreeNineFormulaReadout.a_valid_first_gaussian_shell_point_can_leave_the_second_domain
      exact ⟨⟨source, originalPoint⟩, rejected⟩
  | updatedOneLoopFlowNotBareCouplingReset =>
      obtain ⟨positive, first, second, composed, rejected⟩ :=
        TwoDimensionalOneLoopFlow.weak_initial_coupling_does_not_authorize_resetting_between_steps
      exact ⟨⟨positive, first, second, composed⟩, rejected⟩
  | realSpectrumNotComplexResponse =>
      obtain ⟨spectra, dissipative, rejected⟩ :=
        equal_real_axis_spectra_do_not_identify_the_complex_response
      exact ⟨⟨spectra, dissipative⟩, rejected⟩
  | zeroWaveResponseNotViscosity =>
      obtain ⟨first, second, rejected⟩ :=
        a_nonzero_zero_wave_number_response_still_does_not_identify_viscosity
      exact ⟨⟨first, second⟩, rejected⟩
  | velocityRescalingNotForceReexpression =>
      obtain ⟨velocity, originalDerivative, reducedDerivative, rejected⟩ :=
        VelocityProbeResponse.Countermodels.velocity_rescaling_without_the_force_map_does_not_give_the_response_weight
      exact ⟨⟨velocity, originalDerivative, reducedDerivative⟩, rejected⟩
  | fixedResponseNotNoiseSpectrum =>
      obtain ⟨active, firstFDT, secondFDT, rejected⟩ :=
        VelocityProbeResponse.Countermodels.fixed_retarded_response_does_not_fix_the_noise_spectrum
      exact ⟨⟨active, firstFDT, secondFDT⟩, rejected⟩
  | retainedRemainderNotLeadingTruncation =>
      obtain ⟨positive, fullEquation, rejected⟩ :=
        SelfConsistentViscosity.positive_viscosity_with_a_retained_remainder_does_not_satisfy_the_truncation
      exact ⟨⟨positive, fullEquation⟩, rejected⟩

theorem fidelity_certificate
    {T : FNSTypes}
    (context : SemanticContext T)
    (dynamicRGConstruction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .dynamicRGConstruction)
    (modelAInfrared : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .modelAInfrared)
    (modelBInfrared : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .modelBInfrared)
    (modelCUniversality : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .modelCUniversality)
    (hydrodynamicSlowModes : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .hydrodynamicSlowModes)
    (galileanWardIdentity : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .galileanWardIdentity)
    (scope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scope)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | dynamicRGConstruction => exact dynamicRGConstruction
  | modelAInfrared => exact modelAInfrared
  | modelBInfrared => exact modelBInfrared
  | modelCUniversality => exact modelCUniversality
  | hydrodynamicSlowModes => exact hydrodynamicSlowModes
  | galileanWardIdentity => exact galileanWardIdentity
  | scope => exact scope

end Fidelity

end PhysicsLogic.Papers.ForsterNelsonStephen1977
