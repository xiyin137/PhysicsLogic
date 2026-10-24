import PhysicsLogic.Papers.PenziasWilson1965.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Penzias-Wilson 1965

The measured excess requires calibration, atmospheric and instrumental
accounting, uncertainty control, and the separate proof-stage spectrum.
The companion cosmological interpretation is retained as possible without
inferring either evidential support or its absence. Concrete decompositions
separate a scalar residual from its cosmological attribution.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.PenziasWilson1965

open PhysicsLogic.Logic

namespace Fidelity

def residualDetectionDependencySteps : List StepId :=
  [.deriveResidualDetection, .deriveAccounting, .stateSetup,
    .deriveCalibratedMeasurement, .supplyCalibrationCalculation,
    .supplyForegroundAccountingCalculation, .supplyUncertaintyCalculation,
    .supplyRobustnessCalculation, .supplyResidualDetectionCalculation]

def proofStageSpectrumDependencySteps : List StepId :=
  [.deriveRadioSourceExclusion, .deriveResidualDetection,
    .deriveAccounting, .stateSetup, .deriveCalibratedMeasurement,
    .supplyCalibrationCalculation, .supplyForegroundAccountingCalculation,
    .supplyUncertaintyCalculation, .supplyRobustnessCalculation,
    .supplyResidualDetectionCalculation,
    .supplyProofStageSpectrumCalculation]

def companionExplanationDependencySteps : List StepId :=
  [.deriveTentativeExplanation, .deriveResidualDetection,
    .deriveAccounting, .stateSetup, .deriveCalibratedMeasurement,
    .supplyCalibrationCalculation, .supplyForegroundAccountingCalculation,
    .supplyUncertaintyCalculation, .supplyRobustnessCalculation,
    .supplyResidualDetectionCalculation, .stateCompanionPossibility]

def completeResultDependencySteps : List StepId :=
  [.deriveCompleteResult, .deriveCalibratedMeasurement, .stateSetup,
    .supplyCalibrationCalculation, .deriveAccounting,
    .supplyForegroundAccountingCalculation, .deriveResidualDetection,
    .supplyUncertaintyCalculation, .supplyRobustnessCalculation,
    .supplyResidualDetectionCalculation, .deriveResidualModelEvidence,
    .deriveObservationTheoryEvidence, .deriveSkyCharacterization,
    .supplySkyCharacterizationCalculation, .deriveRadioSourceExclusion,
    .supplyProofStageSpectrumCalculation, .deriveTentativeExplanation,
    .stateCompanionPossibility]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .detected,
     expectedSteps := residualDetectionDependencySteps },
   { claim := .spectrumResult,
     expectedSteps := proofStageSpectrumDependencySteps },
   { claim := .companionResult,
     expectedSteps := companionExplanationDependencySteps },
   { claim := .completeResult,
     expectedSteps := completeResultDependencySteps },
   { claim := .skyResult,
     expectedSteps :=
       [.deriveSkyCharacterization, .deriveResidualDetection, .deriveAccounting,
        .stateSetup, .deriveCalibratedMeasurement, .supplyCalibrationCalculation,
        .supplyForegroundAccountingCalculation, .supplyUncertaintyCalculation,
        .supplyRobustnessCalculation, .supplyResidualDetectionCalculation,
        .supplySkyCharacterizationCalculation] },
   { claim := .accounting,
     expectedSteps :=
       [.deriveAccounting, .stateSetup, .deriveCalibratedMeasurement,
        .supplyCalibrationCalculation, .supplyForegroundAccountingCalculation] },
   { claim := .calibrated,
     expectedSteps :=
       [.deriveCalibratedMeasurement, .stateSetup, .supplyCalibrationCalculation] }
  ]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .detected,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .spectrumResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .companionResult,
     expectedStatuses :=
       [.authorExpectation, .paperDerivation, .physicalPrinciple] },
   { claim := .completeResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .authorExpectation] },
   { claim := .skyResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple] },
   { claim := .accounting,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple] },
   { claim := .calibrated,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple] }
  ]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .calibratedMeasurement, expectedRoutes := [] },
   { route := .contaminantAccounting,
     expectedRoutes := [.calibratedMeasurement] },
   { route := .residualDetection,
     expectedRoutes := [.calibratedMeasurement, .contaminantAccounting] },
   { route := .skyCharacterization,
     expectedRoutes := [.residualDetection] },
   { route := .proofStageSpectrum,
     expectedRoutes := [.residualDetection] },
   { route := .tentativeCompanionExplanation,
     expectedRoutes := [.residualDetection] },
   { route := .completePaper,
     expectedRoutes :=
       [.calibratedMeasurement, .contaminantAccounting,
         .residualDetection, .skyCharacterization, .proofStageSpectrum,
         .tentativeCompanionExplanation] }]

inductive BoundaryId where
  | calibratedForegroundInputsNotMeasuredResidual
  | exactRoundedForegroundSumNotStrictBacklobeBound
  | strictBacklobeBoundNotExactRoundedAllowance
  | roundedAllowanceNotReportedOhmicLoss
  | aggregateUncertaintyNotSourceComponentBreakdown
  | sourceComponentUncertaintiesNotResidualBudget
  | roundedResidualNotExactCentralForegroundSubtraction
  | positiveCentralResidualNotPositiveUncertaintyInterval
  | positiveResidualConstraintNotExactTemperature
  | observedDirectionalUniformityNotGlobalIsotropy
  | tenMonthObservedStabilityNotFutureStability
  | namedProofStageComparisonNotPrintedSpectrumFormula
  | positiveResidualNotCosmologicalOrigin
  | positiveResidualNotExclusionOfCosmologicalOrigin
  | centralOhmicEstimateNotExactPhysicalLoss
  | centralAllowanceNotActualAntennaBound
  | componentErrorBoxNotReportedAggregateInterval
deriving DecidableEq, Repr

open HornRadiometerFramework

def countermodelMatrix :
    PaperFidelity.CountermodelMatrix BoundaryId
  | .centralOhmicEstimateNotExactPhysicalLoss =>
      PaperFidelity.Separates
        (ForegroundErrors.sourceCentralReadout.ComponentErrorsBounded ForegroundErrors.largerOhmicLoss ∧
          ForegroundErrors.sourceCentralReadout.ohmicCenter = 8 / 10)
        (ForegroundErrors.sourceCentralReadout.actualOhmic ForegroundErrors.largerOhmicLoss = 8 / 10)
  | .centralAllowanceNotActualAntennaBound =>
      PaperFidelity.Separates
        (ForegroundErrors.sourceCentralReadout.ComponentErrorsBounded ForegroundErrors.largerOhmicLoss ∧
          ForegroundErrors.sourceCentralReadout.ohmicCenter + ForegroundErrors.sourceCentralReadout.backlobe < 9 / 10)
        (ForegroundErrors.sourceCentralReadout.actualAntenna ForegroundErrors.largerOhmicLoss < 9 / 10)
  | .componentErrorBoxNotReportedAggregateInterval =>
      PaperFidelity.Separates
        (ForegroundErrors.sourceCentralReadout.ComponentErrorsBounded ForegroundErrors.opposedComponentErrors)
        (abs (ForegroundErrors.sourceCentralReadout.actualSubtraction ForegroundErrors.opposedComponentErrors - 7 / 2) <= 1)
  | .calibratedForegroundInputsNotMeasuredResidual =>
      PaperFidelity.Separates
        (Countermodels.HasReportedCalibrationAndForegroundInputsAt
          Countermodels.namedAccountingWithoutReportedResidual)
        (Countermodels.RealizesReportedResidualAccountingAt
          Countermodels.namedAccountingWithoutReportedResidual)
  | .exactRoundedForegroundSumNotStrictBacklobeBound =>
      PaperFidelity.Separates
        (Countermodels.roundedAllowanceWithSaturatedBacklobe.HasReportedOhmicLossAt ∧
          Countermodels.roundedAllowanceWithSaturatedBacklobe.HasReportedRoundedAntennaAllowanceAt ∧
            Countermodels.roundedAllowanceWithSaturatedBacklobe.HasExactCentralAntennaForegroundSumAt)
        Countermodels.roundedAllowanceWithSaturatedBacklobe.HasActualGroundBacklobeBelowReportedBoundAt
  | .strictBacklobeBoundNotExactRoundedAllowance =>
      PaperFidelity.Separates
        (Countermodels.reportedAntennaTemperatureAccounting.HasReportedOhmicLossAt ∧
          Countermodels.reportedAntennaTemperatureAccounting.HasReportedRoundedAntennaAllowanceAt ∧
            Countermodels.reportedAntennaTemperatureAccounting.HasActualGroundBacklobeBelowReportedBoundAt ∧
              Countermodels.reportedAntennaTemperatureAccounting.HasConservativeRoundedAntennaAllowanceAt)
        Countermodels.reportedAntennaTemperatureAccounting.HasExactCentralAntennaForegroundSumAt
  | .roundedAllowanceNotReportedOhmicLoss =>
      PaperFidelity.Separates
        (Countermodels.roundedAllowanceWithIncorrectOhmicLoss.HasReportedRoundedAntennaAllowanceAt ∧
          Countermodels.roundedAllowanceWithIncorrectOhmicLoss.HasActualGroundBacklobeBelowReportedBoundAt ∧
            Countermodels.roundedAllowanceWithIncorrectOhmicLoss.HasConservativeRoundedAntennaAllowanceAt)
        Countermodels.roundedAllowanceWithIncorrectOhmicLoss.HasReportedOhmicLossAt
  | .aggregateUncertaintyNotSourceComponentBreakdown =>
      PaperFidelity.Separates
        (Countermodels.aggregateUncertaintyWithIncorrectComponentBreakdown.residualUncertaintyKelvinValue =
            (1 : Real) ∧
          Countermodels.aggregateUncertaintyWithIncorrectComponentBreakdown.HasAdditiveResidualUncertaintyBudgetAt)
        Countermodels.aggregateUncertaintyWithIncorrectComponentBreakdown.HasReportedSourceComponentUncertaintiesAt
  | .sourceComponentUncertaintiesNotResidualBudget =>
      PaperFidelity.Separates
        (Countermodels.sourceComponentUncertaintiesWithIncorrectResidualBudget.HasReportedSourceComponentUncertaintiesAt ∧
          Countermodels.sourceComponentUncertaintiesWithIncorrectResidualBudget.HasReportedRoundedAntennaAllowanceAt ∧
            Countermodels.sourceComponentUncertaintiesWithIncorrectResidualBudget.HasActualGroundBacklobeBelowReportedBoundAt)
        Countermodels.sourceComponentUncertaintiesWithIncorrectResidualBudget.HasAdditiveResidualUncertaintyBudgetAt
  | .roundedResidualNotExactCentralForegroundSubtraction =>
      PaperFidelity.Separates
        (Countermodels.RealizesReportedResidualAccountingAt
            Countermodels.reportedAntennaTemperatureAccounting ∧
          Countermodels.reportedAntennaTemperatureAccounting.HasReportedOhmicLossAt ∧
            Countermodels.reportedAntennaTemperatureAccounting.HasActualGroundBacklobeBelowReportedBoundAt ∧
              Countermodels.reportedAntennaTemperatureAccounting.HasConservativeRoundedAntennaAllowanceAt)
        Countermodels.reportedAntennaTemperatureAccounting.HasExactCentralForegroundSubtractionAt
  | .positiveCentralResidualNotPositiveUncertaintyInterval =>
      PaperFidelity.Separates
        (Countermodels.ReducedAntennaTemperatureAccountingReadout.HasPositiveCentralResidualAt
            Countermodels.positiveCentralResidualWithOverlappingZeroUncertainty)
        (Countermodels.ReducedAntennaTemperatureAccountingReadout.HasPositiveResidualIntervalAt
            Countermodels.positiveCentralResidualWithOverlappingZeroUncertainty)
  | .positiveResidualConstraintNotExactTemperature =>
      PaperFidelity.Separates
        ((ResidualRecord.recordAccess 1).RecordConstrainsValueAt () (7 / 2)
          (fun residual => 0 < residual))
        (exists temperature, (ResidualRecord.recordAccess 1).RecordDeterminesValueAt
          () (7 / 2) temperature)
  | .observedDirectionalUniformityNotGlobalIsotropy =>
      PaperFidelity.Separates
        (ObservedSkyUniformityReadout.IsotropicWithinObservedDirectionsAt
          Countermodels.observedUniformityWithUnseenDirectionalAndFutureVariation)
        (abs
            (ObservedSkyUniformityReadout.directionalResidualKelvinValueAt
                Countermodels.observedUniformityWithUnseenDirectionalAndFutureVariation 0 -
              ObservedSkyUniformityReadout.directionalResidualKelvinValueAt
                Countermodels.observedUniformityWithUnseenDirectionalAndFutureVariation 2) ≤
          ObservedSkyUniformityReadout.directionToleranceKelvinValue
            Countermodels.observedUniformityWithUnseenDirectionalAndFutureVariation)
  | .tenMonthObservedStabilityNotFutureStability =>
      PaperFidelity.Separates
        (ObservedSkyUniformityReadout.StableWithinObservedTenMonthIntervalAt
          Countermodels.observedUniformityWithUnseenDirectionalAndFutureVariation)
        (abs
            (ObservedSkyUniformityReadout.temporalResidualKelvinValueAt
                Countermodels.observedUniformityWithUnseenDirectionalAndFutureVariation 0 -
              ObservedSkyUniformityReadout.temporalResidualKelvinValueAt
                Countermodels.observedUniformityWithUnseenDirectionalAndFutureVariation 10) ≤
          ObservedSkyUniformityReadout.seasonalToleranceKelvinValue
            Countermodels.observedUniformityWithUnseenDirectionalAndFutureVariation)
  | .namedProofStageComparisonNotPrintedSpectrumFormula =>
      PaperFidelity.Separates
        (Countermodels.HasReportedProofStageComparisonInputsAt
          Countermodels.wrongProofStageSpectrumReadout)
        Countermodels.wrongProofStageSpectrumReadout.SourceFormulaAt
  | .positiveResidualNotCosmologicalOrigin =>
      PaperFidelity.Separates
        (ResidualOrigin.originRecordAccess.RecordFiberAt () (7 / 2)
          ResidualOrigin.otherOnly)
        (0 < ResidualOrigin.otherOnly.cosmologicalKelvin)
  | .positiveResidualNotExclusionOfCosmologicalOrigin =>
      PaperFidelity.Separates
        (ResidualOrigin.originRecordAccess.RecordFiberAt () (7 / 2)
          ResidualOrigin.cosmologicalOnly)
        (ResidualOrigin.cosmologicalOnly.cosmologicalKelvin = 0)

set_option maxRecDepth 100000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized
      countermodelMatrix := by
  intro boundary
  cases boundary with
  | centralOhmicEstimateNotExactPhysicalLoss =>
      exact ForegroundErrors.source_central_values_allow_a_different_physical_ohmic_loss
  | centralAllowanceNotActualAntennaBound =>
      exact ForegroundErrors.a_central_antenna_allowance_need_not_bound_actual_antenna_loss
  | componentErrorBoxNotReportedAggregateInterval =>
      exact ForegroundErrors.a_component_error_box_does_not_supply_the_reported_aggregate_interval
  | positiveResidualConstraintNotExactTemperature =>
      exact ResidualRecord.the_reported_positive_interval_does_not_determine_exact_temperature
  | calibratedForegroundInputsNotMeasuredResidual =>
      exact
        Countermodels.named_accounting_does_not_supply_reported_residual_value
  | exactRoundedForegroundSumNotStrictBacklobeBound =>
      exact
        Countermodels.exact_rounded_foreground_sum_does_not_supply_strict_backlobe_bound
  | strictBacklobeBoundNotExactRoundedAllowance =>
      exact
        Countermodels.strict_backlobe_bound_does_not_make_rounded_allowance_exact
  | roundedAllowanceNotReportedOhmicLoss =>
      exact Countermodels.rounded_allowance_does_not_supply_reported_ohmic_loss
  | aggregateUncertaintyNotSourceComponentBreakdown =>
      exact
        Countermodels.aggregate_uncertainty_does_not_supply_source_component_breakdown
  | sourceComponentUncertaintiesNotResidualBudget =>
      exact
        Countermodels.source_component_uncertainties_do_not_supply_residual_budget
  | roundedResidualNotExactCentralForegroundSubtraction =>
      exact
        Countermodels.rounded_residual_is_not_exact_central_foreground_subtraction
  | positiveCentralResidualNotPositiveUncertaintyInterval =>
      exact
        Countermodels.positive_central_residual_without_uncertainty_control_can_include_zero
  | observedDirectionalUniformityNotGlobalIsotropy =>
      obtain ⟨observed, _notObserved, exceedsTolerance⟩ :=
        Countermodels.observed_directional_agreement_does_not_establish_global_isotropy
      exact ⟨observed, not_le_of_gt exceedsTolerance⟩
  | tenMonthObservedStabilityNotFutureStability =>
      obtain ⟨observed, _notObserved, exceedsTolerance⟩ :=
        Countermodels.observed_ten_month_stability_does_not_establish_future_stability
      exact ⟨observed, not_le_of_gt exceedsTolerance⟩
  | namedProofStageComparisonNotPrintedSpectrumFormula =>
      exact
        Countermodels.named_proof_stage_spectrum_does_not_supply_reported_formula
  | positiveResidualNotCosmologicalOrigin =>
      exact ResidualOrigin.a_positive_reported_residual_does_not_require_cosmological_origin
  | positiveResidualNotExclusionOfCosmologicalOrigin =>
      exact ResidualOrigin.the_same_reported_residual_does_not_exclude_cosmological_origin

theorem fidelity_certificate
    {T : PenziasWilsonTypes}
    (context : SemanticContext T)
    (calibrated : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .calibratedMeasurement)
    (accounting : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .contaminantAccounting)
    (detected : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .residualDetection)
    (sky : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .skyCharacterization)
    (spectrum : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .proofStageSpectrum)
    (explanation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .tentativeCompanionExplanation)
    (complete : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completePaper) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine
    ⟨static_fidelity_checks_pass, ?_,
      countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | calibratedMeasurement => exact calibrated
  | contaminantAccounting => exact accounting
  | residualDetection => exact detected
  | skyCharacterization => exact sky
  | proofStageSpectrum => exact spectrum
  | tentativeCompanionExplanation => exact explanation
  | completePaper => exact complete

end Fidelity

end PhysicsLogic.Papers.PenziasWilson1965
