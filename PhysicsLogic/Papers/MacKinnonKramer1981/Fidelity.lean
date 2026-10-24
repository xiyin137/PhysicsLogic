import PhysicsLogic.Papers.MacKinnonKramer1981.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for MacKinnonKramer1981

Exact resolvent recursion, finite numerical extrapolation, observed scaling collapse, weaker-disorder coverage, critical fits, Landauer conversion, microscopic continuity, infinite-volume localization, and channel dependence remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.MacKinnonKramer1981

open PhysicsLogic.Logic

namespace Fidelity

open LocalizationScalingFormulaReadout.Countermodels
open LocalizationScalingFormulaReadout.ResolventSignControls
open Framework.Countermodels
open Framework.Countermodels.LongitudinalLimitControls

def finiteBarResultDependencySteps : List StepId :=
  [.deriveControlledFiniteBarResult, .selectFiniteAndersonBar,
   .calculateRecursiveLocalizationLength, .interpretResolventDecayNormalization]

def literalRateAuditDependencySteps : List StepId :=
  [.auditLiteralResolventRate, .deriveControlledFiniteBarResult,
   .selectFiniteAndersonBar, .calculateRecursiveLocalizationLength,
   .interpretResolventDecayNormalization]

def sampledDataSetupDependencySteps : List StepId :=
  [.deriveSampledDataSetup, .deriveControlledFiniteBarResult,
   .selectFiniteAndersonBar, .calculateRecursiveLocalizationLength, .interpretResolventDecayNormalization,
   .selectSampledDataRanges]

def collapseResultDependencySteps : List StepId :=
  [.deriveFiniteSizeCollapse, .deriveSampledDataSetup,
   .deriveControlledFiniteBarResult, .selectFiniteAndersonBar,
   .calculateRecursiveLocalizationLength, .interpretResolventDecayNormalization, .selectSampledDataRanges,
   .calculateFiniteSizeCollapse]

def twoDimensionalResultDependencySteps : List StepId :=
  [.deriveSampledTwoDimensionalLocalization, .deriveFiniteSizeCollapse,
   .deriveSampledDataSetup, .deriveControlledFiniteBarResult,
   .selectFiniteAndersonBar, .calculateRecursiveLocalizationLength, .interpretResolventDecayNormalization,
   .selectSampledDataRanges, .calculateFiniteSizeCollapse,
   .calculateTwoDimensionalBranch]

def threeDimensionalResultDependencySteps : List StepId :=
  [.deriveThreeDimensionalTransition, .deriveFiniteSizeCollapse,
   .deriveSampledDataSetup, .deriveControlledFiniteBarResult,
   .selectFiniteAndersonBar, .calculateRecursiveLocalizationLength, .interpretResolventDecayNormalization,
   .selectSampledDataRanges, .calculateFiniteSizeCollapse,
   .calculateThreeDimensionalBranches]

def conductanceSetupDependencySteps : List StepId :=
  [.deriveConductanceReconstructionSetup, .deriveFiniteSizeCollapse,
   .deriveSampledDataSetup, .deriveControlledFiniteBarResult,
   .selectFiniteAndersonBar, .calculateRecursiveLocalizationLength, .interpretResolventDecayNormalization,
   .selectSampledDataRanges, .calculateFiniteSizeCollapse,
   .selectConductanceReconstructionAssumptions]

def conductanceResultDependencySteps : List StepId :=
  [.deriveConductanceFlow, .deriveConductanceReconstructionSetup,
   .deriveFiniteSizeCollapse, .deriveSampledDataSetup,
   .deriveControlledFiniteBarResult, .selectFiniteAndersonBar,
   .calculateRecursiveLocalizationLength, .interpretResolventDecayNormalization, .selectSampledDataRanges,
   .calculateFiniteSizeCollapse, .selectConductanceReconstructionAssumptions,
   .calculateConductanceFlow]

def supportResultDependencySteps : List StepId :=
  [.deriveNumericalScalingSupport, .deriveConductanceFlow,
   .deriveConductanceReconstructionSetup, .deriveFiniteSizeCollapse,
   .deriveSampledDataSetup, .deriveControlledFiniteBarResult,
   .selectFiniteAndersonBar, .calculateRecursiveLocalizationLength, .interpretResolventDecayNormalization,
   .selectSampledDataRanges, .calculateFiniteSizeCollapse,
   .selectConductanceReconstructionAssumptions, .calculateConductanceFlow,
   .calculateNumericalScalingSupport]

def scopeResultDependencySteps : List StepId :=
  [.deriveQualifiedScope, .deriveControlledFiniteBarResult, .selectFiniteAndersonBar,
   .calculateRecursiveLocalizationLength, .interpretResolventDecayNormalization, .deriveFiniteSizeCollapse,
   .deriveSampledDataSetup, .selectSampledDataRanges, .calculateFiniteSizeCollapse,
   .deriveSampledTwoDimensionalLocalization, .calculateTwoDimensionalBranch,
   .deriveThreeDimensionalTransition, .calculateThreeDimensionalBranches,
   .deriveNumericalScalingSupport, .deriveConductanceFlow,
   .deriveConductanceReconstructionSetup, .selectConductanceReconstructionAssumptions,
   .calculateConductanceFlow, .calculateNumericalScalingSupport,
   .assessFiniteRangeAndNumericalScope]

def completeResultDependencySteps : List StepId :=
  [.assembleCompleteResult, .deriveControlledFiniteBarResult,
   .selectFiniteAndersonBar, .calculateRecursiveLocalizationLength, .interpretResolventDecayNormalization,
   .deriveFiniteSizeCollapse, .deriveSampledDataSetup, .selectSampledDataRanges,
   .calculateFiniteSizeCollapse, .deriveSampledTwoDimensionalLocalization,
   .calculateTwoDimensionalBranch, .deriveThreeDimensionalTransition,
   .calculateThreeDimensionalBranches, .deriveConductanceFlow,
   .deriveConductanceReconstructionSetup, .selectConductanceReconstructionAssumptions,
   .calculateConductanceFlow, .deriveNumericalScalingSupport,
   .calculateNumericalScalingSupport, .deriveQualifiedScope,
   .assessFiniteRangeAndNumericalScope, .selectDistinctDimensionalSectors]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .finiteBarSetup, expectedSteps := [.selectFiniteAndersonBar] },
   { claim := .recursionCalculation, expectedSteps := [.calculateRecursiveLocalizationLength] },
   { claim := .decayInterpretation, expectedSteps := [.interpretResolventDecayNormalization] },
   { claim := .finiteBarResult, expectedSteps := finiteBarResultDependencySteps },
   { claim := .literalRateAudit, expectedSteps := literalRateAuditDependencySteps },
   { claim := .sampledRangeData, expectedSteps := [.selectSampledDataRanges] },
   { claim := .sampledDataSetup, expectedSteps := sampledDataSetupDependencySteps },
   { claim := .collapseCalculation, expectedSteps := [.calculateFiniteSizeCollapse] },
   { claim := .collapseResult, expectedSteps := collapseResultDependencySteps },
   { claim := .twoDimensionalCalculation, expectedSteps := [.calculateTwoDimensionalBranch] },
   { claim := .twoDimensionalResult, expectedSteps := twoDimensionalResultDependencySteps },
   { claim := .threeDimensionalCalculation, expectedSteps := [.calculateThreeDimensionalBranches] },
   { claim := .threeDimensionalResult, expectedSteps := threeDimensionalResultDependencySteps },
   { claim := .conductanceData, expectedSteps := [.selectConductanceReconstructionAssumptions] },
   { claim := .conductanceSetup, expectedSteps := conductanceSetupDependencySteps },
   { claim := .conductanceCalculation, expectedSteps := [.calculateConductanceFlow] },
   { claim := .conductanceResult, expectedSteps := conductanceResultDependencySteps },
   { claim := .supportCalculation, expectedSteps := [.calculateNumericalScalingSupport] },
   { claim := .supportResult, expectedSteps := supportResultDependencySteps },
   { claim := .scopeCalculation, expectedSteps := [.assessFiniteRangeAndNumericalScope] },
   { claim := .scopeResult, expectedSteps := scopeResultDependencySteps },
   { claim := .distinctSectors, expectedSteps := [.selectDistinctDimensionalSectors] },
   { claim := .completeResult, expectedSteps := completeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .finiteBarSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .recursionCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .decayInterpretation, expectedStatuses := [.interpretiveInference] },
   { claim := .finiteBarResult, expectedStatuses := [.controlledApproximation, .physicalPrinciple, .paperDerivation, .interpretiveInference] },
   { claim := .literalRateAudit, expectedStatuses := [.logicalRule, .controlledApproximation, .physicalPrinciple, .paperDerivation, .interpretiveInference] },
   { claim := .sampledRangeData, expectedStatuses := [.physicalPrinciple] },
   { claim := .sampledDataSetup, expectedStatuses := [.paperDerivation, .controlledApproximation, .physicalPrinciple, .interpretiveInference] },
   { claim := .collapseCalculation, expectedStatuses := [.controlledApproximation] },
   { claim := .collapseResult, expectedStatuses := [.controlledApproximation, .paperDerivation, .physicalPrinciple, .interpretiveInference] },
   { claim := .twoDimensionalCalculation, expectedStatuses := [.controlledApproximation] },
   { claim := .twoDimensionalResult, expectedStatuses := [.controlledApproximation, .paperDerivation, .physicalPrinciple, .interpretiveInference] },
   { claim := .threeDimensionalCalculation, expectedStatuses := [.controlledApproximation] },
   { claim := .threeDimensionalResult, expectedStatuses := [.controlledApproximation, .paperDerivation, .physicalPrinciple, .interpretiveInference] },
   { claim := .conductanceData, expectedStatuses := [.importedResult] },
   { claim := .conductanceSetup, expectedStatuses := [.paperDerivation, .controlledApproximation, .physicalPrinciple, .interpretiveInference, .importedResult] },
   { claim := .conductanceCalculation, expectedStatuses := [.controlledApproximation] },
   { claim := .conductanceResult, expectedStatuses := [.controlledApproximation, .paperDerivation, .physicalPrinciple, .interpretiveInference, .importedResult] },
   { claim := .supportCalculation, expectedStatuses := [.controlledApproximation] },
   { claim := .supportResult, expectedStatuses := [.interpretiveInference, .controlledApproximation, .paperDerivation,
     .physicalPrinciple, .importedResult] },
   { claim := .scopeCalculation, expectedStatuses := [.openObligation] },
   { claim := .scopeResult, expectedStatuses := [.openObligation, .controlledApproximation, .physicalPrinciple, .paperDerivation,
     .interpretiveInference, .importedResult] },
   { claim := .distinctSectors, expectedStatuses := [.physicalPrinciple] },
   { claim := .completeResult, expectedStatuses := [.interpretiveInference, .controlledApproximation, .physicalPrinciple,
     .paperDerivation, .importedResult, .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .controlledFiniteBarLocalizationLength, expectedRoutes := [] },
   { route := .oneParameterFiniteSizeCollapse, expectedRoutes := [.controlledFiniteBarLocalizationLength] },
   { route := .sampledTwoDimensionalLocalization, expectedRoutes := [.oneParameterFiniteSizeCollapse] },
   { route := .threeDimensionalAndersonTransition, expectedRoutes := [.oneParameterFiniteSizeCollapse] },
   { route := .reconstructedConductanceFlow, expectedRoutes := [.oneParameterFiniteSizeCollapse] },
   { route := .numericalScalingSupport, expectedRoutes := [.reconstructedConductanceFlow] },
   { route := .qualifiedScope, expectedRoutes := [.controlledFiniteBarLocalizationLength, .oneParameterFiniteSizeCollapse,
     .sampledTwoDimensionalLocalization, .threeDimensionalAndersonTransition,
     .numericalScalingSupport] },
   { route := .completeScopedResult, expectedRoutes := [.controlledFiniteBarLocalizationLength, .oneParameterFiniteSizeCollapse,
     .sampledTwoDimensionalLocalization, .threeDimensionalAndersonTransition,
     .reconstructedConductanceFlow, .numericalScalingSupport, .qualifiedScope] }]

inductive BoundaryId where
  | namedScalingOutputNotPrintedEquations
  | actualDecayNotLiteralPositiveRate
  | literalPositiveRateNotAttenuation
  | actualDecayNotAssignedLocalizationLength
  | finiteValuesNotBetaValue
  | fixedLengthNotFixedAspectDerivative
  | exactRecursionNotExactExtrapolation
  | finiteSizeCollapseNotMicroscopicDerivation
  | sampledLocalizationNotWeakerDisorderCoverage
  | branchSeparationNotExactCriticalFit
  | transmissionDecayNotLandauerConversion
  | numericalContinuityNotMicroscopicDerivation
  | fixedWidthNotFixedAspectDecay
  | commonRateNotUniformTailControl
  | fixedAspectRatioNotChannelIndependence
  | finiteSamplesNotExhaustiveWidthAndDisorderCoverage
  | completedNumericalRouteNotTheoryWorldGrounding
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedScalingOutputNotPrintedEquations =>
      PaperFidelity.Separates
        (NamedLocalizationScalingOutputAt wrongNamedScalingFormulaReadout)
        (wrongNamedScalingFormulaReadout.SourceFormulaAt)
  | .actualDecayNotLiteralPositiveRate =>
      PaperFidelity.Separates
        (decayingReadout.FormulaDomainAt ∧
          decayingReadout.PhysicalResolventDecayNormalizationAt ∧
          Filter.Tendsto decayingReadout.resolventTraceNormSquaredValueAt Filter.atTop (nhds 0) ∧
          0 < decayingReadout.resolventTraceNormSquaredValueAt 2)
        (decayingReadout.EquationOneResolventLocalizationLengthAt)
  | .literalPositiveRateNotAttenuation =>
      PaperFidelity.Separates
        (growingReadout.FormulaDomainAt ∧
          growingReadout.EquationOneResolventLocalizationLengthAt ∧
          Filter.Tendsto growingReadout.resolventTraceNormSquaredValueAt Filter.atTop Filter.atTop)
        (Filter.Tendsto growingReadout.resolventTraceNormSquaredValueAt Filter.atTop (nhds 0))
  | .actualDecayNotAssignedLocalizationLength =>
      PaperFidelity.Separates
        (0 < miscalibratedLengthReadout.selectedLocalizationLengthValue ∧
          Filter.Tendsto miscalibratedLengthReadout.resolventTraceNormSquaredValueAt Filter.atTop (nhds 0))
        (miscalibratedLengthReadout.PhysicalResolventDecayNormalizationAt)
  | .finiteValuesNotBetaValue =>
      let first := localScalingReadout localizedProfile 1
      let second := localScalingReadout alternativeProfile (-1)
      PaperFidelity.Separates
        ((∀ u ∈ ({-1, 0} : Set Real), first.scalingFunctionValueAt 2 (Real.exp u) =
            second.scalingFunctionValueAt 2 (Real.exp u)) ∧
          first.selectedConductanceValue = second.selectedConductanceValue ∧
          first.scaleTrajectory.NonvacuousBetaAt (fun _ => first.selectedBetaValue) 0 ∧
          second.scaleTrajectory.NonvacuousBetaAt (fun _ => second.selectedBetaValue) 0)
        (first.selectedBetaValue = second.selectedBetaValue)
  | .fixedLengthNotFixedAspectDerivative =>
      PaperFidelity.Separates
        (fixedLengthReadout.EquationsEightAndNineBetaAt ∧
          HasDerivAt fixedLengthReadout.logConductanceAlongIncrements 0 0)
        (HasDerivAt fixedLengthReadout.logConductanceAlongIncrements fixedLengthReadout.selectedBetaValue 0)
  | .exactRecursionNotExactExtrapolation =>
      PaperFidelity.Separates
        (exactRecursionWithInexactFiniteExtrapolation.HasExactResolventRecursion)
        (exactRecursionWithInexactFiniteExtrapolation.HasExactFiniteExtrapolation)
  | .finiteSizeCollapseNotMicroscopicDerivation =>
      PaperFidelity.Separates
        (finiteSizeCollapseWithoutMicroscopicDerivation.HasObservedFiniteSizeCollapse)
        (finiteSizeCollapseWithoutMicroscopicDerivation.HasMicroscopicOneParameterDerivation)
  | .sampledLocalizationNotWeakerDisorderCoverage =>
      PaperFidelity.Separates
        (sampledLocalizationWithUntestedWeakerDisorder.HasSampledTwoDimensionalLocalization)
        (sampledLocalizationWithUntestedWeakerDisorder.CoversEveryWeakerDisorder)
  | .branchSeparationNotExactCriticalFit =>
      PaperFidelity.Separates
        (separatedScalingBranchesWithInexactCriticalFit.HasSeparatedScalingBranches)
        (separatedScalingBranchesWithInexactCriticalFit.HasExactCriticalFit)
  | .transmissionDecayNotLandauerConversion =>
      PaperFidelity.Separates
        (transmissionDecayWithoutLandauerConversion.HasCalculatedTransmissionDecay)
        (transmissionDecayWithoutLandauerConversion.HasLandauerConductanceRelation)
  | .numericalContinuityNotMicroscopicDerivation =>
      PaperFidelity.Separates
        (numericalContinuityWithoutMicroscopicDerivation.HasNumericallyContinuousBeta)
        (numericalContinuityWithoutMicroscopicDerivation.HasMicroscopicallyDerivedContinuity)
  | .fixedWidthNotFixedAspectDecay =>
      PaperFidelity.Separates
        ((∀ m n, 0 < squaredNorm m n) ∧
          (∀ m, Filter.Tendsto (squaredNorm m) Filter.atTop (nhds 0)))
        (Filter.Tendsto (fun m => squaredNorm m (lengthAtAspect 100 m)) Filter.atTop (nhds 0))
  | .commonRateNotUniformTailControl =>
      PaperFidelity.Separates
        ((∀ m n, 0 < delayedSquaredNorm m n ∧ delayedSquaredNorm m n <= 1) ∧
          (∀ m, Filter.Tendsto (delayedSquaredNorm m) Filter.atTop (nhds 0)) ∧
          (∀ m, Filter.Tendsto (fun n : Nat => (1 / (2 * ((n : Real) - 1))) *
            Real.log (delayedSquaredNorm m n)) Filter.atTop (nhds (-1))))
        (UniformWidthAttenuation delayedSquaredNorm)
  | .fixedAspectRatioNotChannelIndependence =>
      PaperFidelity.Separates
        (fixedAspectRatioWithWidthDependentDominantChannels.HasFixedAspectRatioAcrossWidths)
        (fixedAspectRatioWithWidthDependentDominantChannels.HasWidthIndependentDominantChannels)
  | .finiteSamplesNotExhaustiveWidthAndDisorderCoverage =>
      PaperFidelity.Separates
        (finiteSamplingWithoutExhaustiveWidthAndDisorderCoverage.HasFiniteWidthAndDisorderSample)
        (finiteSamplingWithoutExhaustiveWidthAndDisorderCoverage.ExhaustsAdmissibleWidthsAndDisorders)
  | .completedNumericalRouteNotTheoryWorldGrounding =>
      PaperFidelity.Separates
        (completedNumericalScalingWithoutTheoryWorldGrounding.HasCompletedNumericalScalingRoute)
        (completedNumericalScalingWithoutTheoryWorldGrounding.HasTheoryAndWorldGrounding)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 1700000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedScalingOutputNotPrintedEquations =>
      exact named_scaling_output_does_not_supply_printed_equations
  | actualDecayNotLiteralPositiveRate =>
      have control := the_actual_decay_control_has_an_inhabited_positive_kernel
      exact ⟨⟨control.1, control.2.1, control.2.2.1, control.2.2.2.1⟩, control.2.2.2.2⟩
  | literalPositiveRateNotAttenuation =>
      have grows := the_literal_sign_control_has_a_genuinely_growing_squared_norm
      refine ⟨⟨both_sign_controls_retain_positive_geometry_and_actual_squared_norms.2,
        applying_the_printed_sign_to_the_inverse_is_not_decay_of_the_kernel.1, grows⟩, ?_⟩
      intro attenuates
      have high := grows.eventually (Filter.eventually_ge_atTop (1 : Real))
      have low := attenuates.eventually (eventually_lt_nhds (by norm_num : (0 : Real) < 1))
      obtain ⟨n, high, low⟩ := (high.and low).exists
      exact (not_lt_of_ge high) low
  | actualDecayNotAssignedLocalizationLength =>
      have control := actual_decay_does_not_supply_an_independently_assigned_localization_length
      exact ⟨⟨by change (0 : Real) < 2; norm_num, control.1⟩, control.2⟩
  | finiteValuesNotBetaValue =>
      rcases two_exact_finite_scaling_values_do_not_determine_the_actual_beta_sign with
        ⟨samples, conductance, _, _, negative, positive⟩
      refine ⟨⟨samples, conductance,
        the_local_scaling_readout_has_a_nonvacuous_derivative_at_the_selected_width localizedProfile 1 rfl
          the_localized_profile_has_unit_logarithmic_slope,
        the_local_scaling_readout_has_a_nonvacuous_derivative_at_the_selected_width alternativeProfile (-1)
          (by dsimp [alternativeProfile]; ring) the_alternative_profile_has_negative_unit_logarithmic_slope⟩, ?_⟩
      intro equal
      change (localScalingReadout localizedProfile 1).selectedBetaValue =
        (localScalingReadout alternativeProfile (-1)).selectedBetaValue at equal
      linarith
  | fixedLengthNotFixedAspectDerivative =>
      rcases changing_width_at_fixed_length_is_not_the_fixed_aspect_beta with ⟨equations, derivative, wrong⟩
      exact ⟨⟨equations, derivative⟩, wrong⟩
  | exactRecursionNotExactExtrapolation =>
      exact exact_recursion_does_not_make_numerical_extrapolation_exact
  | finiteSizeCollapseNotMicroscopicDerivation =>
      exact finite_size_collapse_does_not_prove_one_parameter_scaling
  | sampledLocalizationNotWeakerDisorderCoverage =>
      exact sampled_two_dimensional_localization_does_not_cover_weaker_disorder
  | branchSeparationNotExactCriticalFit =>
      exact branch_separation_does_not_make_critical_values_exact
  | transmissionDecayNotLandauerConversion =>
      exact transmission_decay_does_not_supply_landauer_relation
  | numericalContinuityNotMicroscopicDerivation =>
      exact numerical_continuity_does_not_microscopically_derive_continuity
  | fixedWidthNotFixedAspectDecay =>
      exact ⟨⟨every_kernel_value_is_positive, every_fixed_width_has_actual_attenuation⟩,
        fixed_width_decay_does_not_imply_fixed_aspect_decay.2⟩
  | commonRateNotUniformTailControl =>
      exact ⟨⟨delayed_norms_are_positive_and_bounded,
        every_delayed_fixed_width_has_actual_attenuation,
        every_delayed_fixed_width_has_the_same_asymptotic_rate⟩,
        a_common_asymptotic_rate_does_not_supply_uniform_tail_control.2⟩
  | fixedAspectRatioNotChannelIndependence =>
      exact fixed_aspect_ratio_does_not_prove_channel_independence
  | finiteSamplesNotExhaustiveWidthAndDisorderCoverage =>
      exact sampled_ranges_do_not_exhaust_all_widths_and_disorders
  | completedNumericalRouteNotTheoryWorldGrounding =>
      exact technical_completion_does_not_supply_theory_world_grounding

theorem fidelity_certificate
    {T : NumericalScalingTypes}
    (context : SemanticContext T)
    (controlledFiniteBarLocalizationLength : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .controlledFiniteBarLocalizationLength)
    (oneParameterFiniteSizeCollapse : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .oneParameterFiniteSizeCollapse)
    (sampledTwoDimensionalLocalization : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .sampledTwoDimensionalLocalization)
    (threeDimensionalAndersonTransition : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .threeDimensionalAndersonTransition)
    (reconstructedConductanceFlow : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .reconstructedConductanceFlow)
    (numericalScalingSupport : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .numericalScalingSupport)
    (qualifiedScope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedScope)
    (completeScopedResult : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | controlledFiniteBarLocalizationLength => exact controlledFiniteBarLocalizationLength
  | oneParameterFiniteSizeCollapse => exact oneParameterFiniteSizeCollapse
  | sampledTwoDimensionalLocalization => exact sampledTwoDimensionalLocalization
  | threeDimensionalAndersonTransition => exact threeDimensionalAndersonTransition
  | reconstructedConductanceFlow => exact reconstructedConductanceFlow
  | numericalScalingSupport => exact numericalScalingSupport
  | qualifiedScope => exact qualifiedScope
  | completeScopedResult => exact completeScopedResult

end Fidelity

end PhysicsLogic.Papers.MacKinnonKramer1981
