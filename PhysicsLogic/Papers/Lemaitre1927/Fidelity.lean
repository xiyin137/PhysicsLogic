import PhysicsLogic.Papers.Lemaitre1927.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Lemaitre 1927

The complete source-order and epistemic ledgers distinguish homogeneous
geometry, the controlled pressure approximation, constant-mass expansion,
the exact period/radius redshift, its separate nearby-source approximation,
the original 43-object catalog and 42-object sample, magnitude-distance and
weight formulas, solar correction, distinct rounded fits, uncertainty and
cosmic-radius scales, and an expressly unresolved cause of expansion. Every
countermodel is an inhabited physical readout or an actual radius history.
The differential controls distinguish a turning point from a static solution
and radius-only data from a complete dynamical state.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Lemaitre1927

open PhysicsLogic.Logic
open scoped BigOperators

namespace Fidelity

open ExpandingUniverseFramework.Countermodels
open OriginalNebularCalibrationReadout.Countermodels

def variableRadiusSetupDependencySteps : List StepId :=
  [.assembleVariableRadiusSetup, .stateHomogeneousPremises,
    .deriveCoordinateArgument]

def fieldCalculationDependencySteps : List StepId :=
  [.assembleFieldCalculation, .calculateGeneralFieldEquations,
    .adoptAstronomyPressureApproximation]

def fieldResultDependencySteps : List StepId :=
  [.deriveFieldResult, .assembleVariableRadiusSetup, .stateHomogeneousPremises,
    .deriveCoordinateArgument, .assembleFieldCalculation,
    .calculateGeneralFieldEquations, .adoptAstronomyPressureApproximation]

def expansionResultDependencySteps : List StepId :=
  [.deriveExpansionResult, .deriveFieldResult, .assembleVariableRadiusSetup,
    .stateHomogeneousPremises, .deriveCoordinateArgument,
    .assembleFieldCalculation, .calculateGeneralFieldEquations,
    .adoptAstronomyPressureApproximation, .calculateConstantMassExpansion]

def redshiftCalculationDependencySteps : List StepId :=
  [.assembleRedshiftCalculation, .calculateExactRedshift,
    .approximateNearSourceVelocityDistance]

def redshiftResultDependencySteps : List StepId :=
  [.deriveRedshiftResult, .deriveExpansionResult, .deriveFieldResult,
    .assembleVariableRadiusSetup, .stateHomogeneousPremises,
    .deriveCoordinateArgument, .assembleFieldCalculation,
    .calculateGeneralFieldEquations, .adoptAstronomyPressureApproximation,
    .calculateConstantMassExpansion, .assembleRedshiftCalculation,
    .calculateExactRedshift, .approximateNearSourceVelocityDistance]

def calibrationResultDependencySteps : List StepId :=
  [.deriveQualifiedCalibration, .deriveRedshiftResult, .deriveExpansionResult,
    .deriveFieldResult, .assembleVariableRadiusSetup,
    .stateHomogeneousPremises, .deriveCoordinateArgument,
    .assembleFieldCalculation, .calculateGeneralFieldEquations,
    .adoptAstronomyPressureApproximation, .calculateConstantMassExpansion,
    .assembleRedshiftCalculation, .calculateExactRedshift,
    .approximateNearSourceVelocityDistance, .calculateObservationalCalibration]

def qualifiedCausalScopeDependencySteps : List StepId :=
  [.assembleCausalScope, .calculateRadiationPressureWork,
    .retainOpenExpansionCause, .suggestRadiationOrigin,
    .retainRadiationOriginNotDerived]

def completeResultDependencySteps : List StepId :=
  [.assembleCompleteResult, .assembleVariableRadiusSetup,
    .stateHomogeneousPremises, .deriveCoordinateArgument, .deriveFieldResult,
    .assembleFieldCalculation, .calculateGeneralFieldEquations,
    .adoptAstronomyPressureApproximation, .deriveExpansionResult,
    .calculateConstantMassExpansion, .deriveRedshiftResult,
    .assembleRedshiftCalculation, .calculateExactRedshift,
    .approximateNearSourceVelocityDistance, .deriveQualifiedCalibration,
    .calculateObservationalCalibration, .assembleCausalScope,
    .calculateRadiationPressureWork, .retainOpenExpansionCause,
    .suggestRadiationOrigin, .retainRadiationOriginNotDerived]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .homogeneousPremises, expectedSteps := [.stateHomogeneousPremises] },
   { claim := .coordinateArgument, expectedSteps := [.deriveCoordinateArgument] },
   { claim := .variableRadiusSetup, expectedSteps := variableRadiusSetupDependencySteps },
   { claim := .generalFieldCalculation, expectedSteps := [.calculateGeneralFieldEquations] },
   { claim := .pressureApproximation, expectedSteps := [.adoptAstronomyPressureApproximation] },
   { claim := .fieldCalculation, expectedSteps := fieldCalculationDependencySteps },
   { claim := .fieldResult, expectedSteps := fieldResultDependencySteps },
   { claim := .constantMassCalculation, expectedSteps := [.calculateConstantMassExpansion] },
   { claim := .expansionResult, expectedSteps := expansionResultDependencySteps },
   { claim := .exactRedshiftCalculation, expectedSteps := [.calculateExactRedshift] },
   { claim := .velocityDistanceApproximation, expectedSteps := [.approximateNearSourceVelocityDistance] },
   { claim := .redshiftCalculation, expectedSteps := redshiftCalculationDependencySteps },
   { claim := .redshiftResult, expectedSteps := redshiftResultDependencySteps },
   { claim := .calibrationCalculation, expectedSteps := [.calculateObservationalCalibration] },
   { claim := .calibrationResult, expectedSteps := calibrationResultDependencySteps },
   { claim := .radiationWork, expectedSteps := [.calculateRadiationPressureWork] },
   { claim := .causeOpen, expectedSteps := [.retainOpenExpansionCause] },
   { claim := .radiationSuggestion, expectedSteps := [.suggestRadiationOrigin] },
   { claim := .radiationNotDerived, expectedSteps := [.retainRadiationOriginNotDerived] },
   { claim := .qualifiedCausalScope, expectedSteps := qualifiedCausalScopeDependencySteps },
   { claim := .completeResult, expectedSteps := completeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .homogeneousPremises,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .coordinateArgument,
     expectedStatuses := [.paperDerivation] },
   { claim := .variableRadiusSetup,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation] },
   { claim := .generalFieldCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .pressureApproximation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .fieldCalculation,
     expectedStatuses := [.logicalRule, .paperDerivation,
                           .controlledApproximation] },
   { claim := .fieldResult,
     expectedStatuses := [.paperDerivation, .logicalRule, .physicalPrinciple,
                           .controlledApproximation] },
   { claim := .constantMassCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .expansionResult,
     expectedStatuses := [.paperDerivation, .logicalRule, .physicalPrinciple,
                           .controlledApproximation] },
   { claim := .exactRedshiftCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .velocityDistanceApproximation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .redshiftCalculation,
     expectedStatuses := [.logicalRule, .paperDerivation,
                           .controlledApproximation] },
   { claim := .redshiftResult,
     expectedStatuses := [.interpretiveInference, .paperDerivation,
                           .logicalRule, .physicalPrinciple,
                           .controlledApproximation] },
   { claim := .calibrationCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .calibrationResult,
     expectedStatuses := [.interpretiveInference, .paperDerivation,
                           .logicalRule, .physicalPrinciple,
                           .controlledApproximation] },
   { claim := .radiationWork,
     expectedStatuses := [.paperDerivation] },
   { claim := .causeOpen,
     expectedStatuses := [.openObligation] },
   { claim := .radiationSuggestion,
     expectedStatuses := [.authorExpectation] },
   { claim := .radiationNotDerived,
     expectedStatuses := [.openObligation] },
   { claim := .qualifiedCausalScope,
     expectedStatuses := [.logicalRule, .paperDerivation, .openObligation,
                           .authorExpectation] },
   { claim := .completeResult,
     expectedStatuses := [.paperDerivation, .logicalRule, .physicalPrinciple,
                           .controlledApproximation, .interpretiveInference,
                           .openObligation, .authorExpectation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .variableRadiusSetup,
     expectedRoutes := [] },
   { route := .fieldEquationsAndConservation,
     expectedRoutes := [.variableRadiusSetup] },
   { route := .constantMassExpansion,
     expectedRoutes := [.fieldEquationsAndConservation] },
   { route := .redshiftAndVelocityDistance,
     expectedRoutes := [.constantMassExpansion] },
   { route := .observationalCalibration,
     expectedRoutes := [.redshiftAndVelocityDistance] },
   { route := .causalScope,
     expectedRoutes := [] },
   { route := .completeScopedResult,
     expectedRoutes := [.variableRadiusSetup, .fieldEquationsAndConservation,
                         .constantMassExpansion, .redshiftAndVelocityDistance,
                         .observationalCalibration, .causalScope] }]

inductive BoundaryId where
  | zeroRadiusRateNotStaticSolution
  | instantaneousRadiusNotFutureRadius
  | positiveRedshiftNotEquationTwentyTwo
  | exactRadiusRatioNotPositiveRedshiftWithoutGrowth
  | exactRedshiftNotNearbyApproximation
  | exactRedshiftNotUniversalRecession
  | finiteNoisyCalibrationNotUniversalRecession
  | selectedSampleNotOriginalCatalog
  | catalogCountsNotAssociatedExclusion
  | recordedMagnitudeNotAbsoluteMagnitude
  | unitWeightNotDistanceWeightFormula
  | solarSpeedNotOriginalDirection
  | weightedEstimateNotUnweightedFootnote
  | weightedEstimateNotZeroRoundedResidual
  | weightedMeanFitNotSquaredResidualMinimum
  | distanceScaleIdentityNotReweightedMeanIdentity
  | roundedMeansNotPublishedWeightedFit
  | magnitudeScatterNotDistanceUncertainty
  | positiveRadiiNotInitialCurrentIdentity
  | positiveRadiiNotCurrentStaticIdentity
  | roundedRadiiNotExactPrintedRatio
  | localRecessionNotUniqueExpansionHistory
  | negligiblePressureNotGlobalZeroPressure
  | radiationWorkNotEstablishedExpansionCause
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .zeroRadiusRateNotStaticSolution =>
      PaperFidelity.Separates
        ((ActualDynamicsControls.vacuumBounce 0).NonvacuousHomogeneousFluidEvolutionAt 0 ∧
          (ActualDynamicsControls.vacuumBounce 0).rate 0 = 0)
        (∀ time, (ActualDynamicsControls.vacuumBounce 0).radius time =
          (ActualDynamicsControls.vacuumBounce 0).radius 0)
  | .instantaneousRadiusNotFutureRadius =>
      PaperFidelity.Separates
        ActualDynamicsControls.SameInstantaneousRadiusOnActualSolutions
        ActualDynamicsControls.SameFutureRadiusOnActualSolutions
  | .positiveRedshiftNotEquationTwentyTwo =>
      PaperFidelity.Separates
        (HasPositiveRedshiftedSignal
          redshiftedSignalWithInconsistentRadiusRatio)
        (RetainsEquationTwentyTwoFormula
            redshiftedSignalWithInconsistentRadiusRatio)
  | .exactRadiusRatioNotPositiveRedshiftWithoutGrowth =>
      PaperFidelity.Separates
        (HasAdmissibleRadiusSignal exactContractingRadiusSignalWithBlueshift ∧
          RetainsEquationTwentyTwoFormula
            exactContractingRadiusSignalWithBlueshift)
        (HasPositivePeriodShiftAndRecession
          exactContractingRadiusSignalWithBlueshift)
  | .exactRedshiftNotNearbyApproximation =>
      PaperFidelity.Separates
        (RetainsExactRedshiftAtSource
          exactRedshiftWithoutNearbyVelocityApproximation)
        (RetainsEquationTwentyThreeNearbyApproximation
            exactRedshiftWithoutNearbyVelocityApproximation)
  | .exactRedshiftNotUniversalRecession =>
      PaperFidelity.Separates
        (ExactRedshiftRelationAvailable
          noisyFortyTwoNebulaCalibration)
        (ExactUniversalVelocityDistanceLawEstablished
            noisyFortyTwoNebulaCalibration)
  | .finiteNoisyCalibrationNotUniversalRecession =>
      PaperFidelity.Separates
        (FiniteNoisyObservationalCalibration
            noisyFortyTwoNebulaCalibration)
        (ExactUniversalVelocityDistanceLawEstablished
            noisyFortyTwoNebulaCalibration)
  | .selectedSampleNotOriginalCatalog =>
      PaperFidelity.Separates
        (FortyTwoCommonNebulaeRetainedAt
          erroneousFortyEightObjectCatalogReadout)
        (OriginalNebularCalibrationReadout.OriginalCatalogSelectionAt
          erroneousFortyEightObjectCatalogReadout)
  | .catalogCountsNotAssociatedExclusion =>
      PaperFidelity.Separates
        (OriginalCatalogAndSampleCountsRetainedAt
          wrongAssociatedNebulaExclusionReadout)
        (OriginalNebularCalibrationReadout.OriginalCatalogSelectionAt
          wrongAssociatedNebulaExclusionReadout)
  | .recordedMagnitudeNotAbsoluteMagnitude =>
      PaperFidelity.Separates
        (RecordedMagnitudeAndDistanceRetainedAt wrongAbsoluteMagnitudeReadout)
        (OriginalNebularCalibrationReadout.OriginalMagnitudeDistanceFormulaAt
          wrongAbsoluteMagnitudeReadout)
  | .unitWeightNotDistanceWeightFormula =>
      PaperFidelity.Separates
        (UnitDistanceWeightAtZero uniformDistanceWeightReadout)
        (OriginalNebularCalibrationReadout.OriginalDistanceWeightFormulaAt
          uniformDistanceWeightReadout)
  | .solarSpeedNotOriginalDirection =>
      PaperFidelity.Separates
        (SolarMotionSpeedRetainedAt wrongSolarMotionDirectionReadout)
        (OriginalNebularCalibrationReadout.OriginalSolarMotionCorrectionAt
          wrongSolarMotionDirectionReadout)
  | .weightedEstimateNotUnweightedFootnote =>
      PaperFidelity.Separates
        (ReportedWeightedExpansionRateRetainedAt
          erasedUnweightedFootnoteEstimateReadout)
        (OriginalNebularCalibrationReadout.OriginalUnweightedCalibrationAt
          erasedUnweightedFootnoteEstimateReadout)
  | .weightedEstimateNotZeroRoundedResidual =>
      PaperFidelity.Separates
        (ReportedWeightedExpansionRateRetainedAt
          erasedWeightedRoundingResidualReadout)
        (OriginalNebularCalibrationReadout.OriginalWeightedCalibrationAt
          erasedWeightedRoundingResidualReadout)
  | .weightedMeanFitNotSquaredResidualMinimum =>
      let data := NebularMeanCalibration.Countermodels.control
      PaperFidelity.Separates
        (data.PhysicalSample ∧ data.weightedResidual data.meanCoefficient = 0 ∧
          data.meanDistance = 1 ∧ data.meanVelocity = 5000 / 7)
        (∀ coefficient : Real, 0 < coefficient →
          data.quadraticResidualLoss data.meanCoefficient ≤ data.quadraticResidualLoss coefficient)
  | .distanceScaleIdentityNotReweightedMeanIdentity =>
      let data := NebularMeanCalibration.ScaleControls.control
      let scaled := NebularMeanCalibration.ScaleControls.scaled
      PaperFidelity.Separates
        (data.PhysicalSample ∧ scaled.PhysicalSample ∧
          (∀ object ∈ data.sample,
            scaled.correctedVelocity object = data.correctedVelocity object ∧
              scaled.residual (data.meanCoefficient / (5 / 9)) object =
                data.residual data.meanCoefficient object) ∧
            (∑ object ∈ data.sample, data.weight object *
              scaled.residual (data.meanCoefficient / (5 / 9)) object ^ 2) =
                data.quadraticResidualLoss data.meanCoefficient)
        (scaled.meanCoefficient = data.meanCoefficient / (5 / 9))
  | .roundedMeansNotPublishedWeightedFit =>
      PaperFidelity.Separates
        (ReportedWeightedMeansRetainedAt
          roundedMeansSubstitutedForWeightedFitReadout)
        (OriginalNebularCalibrationReadout.OriginalWeightedCalibrationAt
          roundedMeansSubstitutedForWeightedFitReadout)
  | .magnitudeScatterNotDistanceUncertainty =>
      PaperFidelity.Separates
        (ReportedAbsoluteMagnitudeScatterRetainedAt
          erasedAsymmetricDistanceUncertaintyReadout)
        (OriginalNebularCalibrationReadout.OriginalDistanceAndVelocityUncertaintyAt
          erasedAsymmetricDistanceUncertaintyReadout)
  | .positiveRadiiNotInitialCurrentIdentity =>
      PaperFidelity.Separates
        (PositiveRadiusEstimatesRetainedAt
          currentRadiusMistakenForInitialRadiusReadout)
        (OriginalNebularCalibrationReadout.OriginalRadiusEstimatesAt
          currentRadiusMistakenForInitialRadiusReadout)
  | .positiveRadiiNotCurrentStaticIdentity =>
      PaperFidelity.Separates
        (PositiveRadiusEstimatesRetainedAt
          staticEinsteinRadiusMistakenForCurrentRadiusReadout)
        (OriginalNebularCalibrationReadout.OriginalRadiusEstimatesAt
          staticEinsteinRadiusMistakenForCurrentRadiusReadout)
  | .roundedRadiiNotExactPrintedRatio =>
      PaperFidelity.Separates
        (OriginalNebularCalibrationReadout.OriginalRadiusEstimatesAt
          originalFortyThreeObjectCalibration)
        (ReportedRadiusRatioExactlyEqualsRoundedRadiiAt
          originalFortyThreeObjectCalibration)
  | .localRecessionNotUniqueExpansionHistory =>
      PaperFidelity.Separates
        (0 < ActualDynamicsControls.linearRadius 0 ∧
          0 < ActualDynamicsControls.curvedRadius 0 ∧
          DifferentiableAt ℝ ActualDynamicsControls.linearRadius 0 ∧
          DifferentiableAt ℝ ActualDynamicsControls.curvedRadius 0 ∧
          deriv ActualDynamicsControls.linearRadius 0 / ActualDynamicsControls.linearRadius 0 = 1 ∧
          deriv ActualDynamicsControls.curvedRadius 0 / ActualDynamicsControls.curvedRadius 0 = 1)
        (∀ time, ActualDynamicsControls.linearRadius time = ActualDynamicsControls.curvedRadius time)
  | .negligiblePressureNotGlobalZeroPressure =>
      PaperFidelity.Separates
        (PressureNegligibleInAstronomicalRegime
            negligibleAstronomicalPressureWithRadiationPressure)
        (PressureVanishesInEveryRegime
          negligibleAstronomicalPressureWithRadiationPressure)
  | .radiationWorkNotEstablishedExpansionCause =>
      PaperFidelity.Separates
        (RadiationPressureDoesExpansionWork
          radiationWorkWithoutEstablishedExpansionCause)
        (RadiationEstablishedAsUniqueExpansionCause
            radiationWorkWithoutEstablishedExpansionCause)

set_option maxRecDepth 450000 in
set_option maxHeartbeats 250000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | zeroRadiusRateNotStaticSolution =>
      exact ActualDynamicsControls.a_zero_instantaneous_radius_rate_does_not_make_the_solution_static
  | instantaneousRadiusNotFutureRadius =>
      exact ActualDynamicsControls.radius_alone_does_not_determine_the_future_of_actual_solutions
  | positiveRedshiftNotEquationTwentyTwo =>
      exact named_period_ratio_does_not_supply_equation_twenty_two_formula
  | exactRadiusRatioNotPositiveRedshiftWithoutGrowth =>
      exact exact_radius_ratio_without_growth_does_not_imply_positive_redshift
  | exactRedshiftNotNearbyApproximation =>
      exact exact_equation_twenty_two_does_not_supply_nearby_equation_twenty_three
  | exactRedshiftNotUniversalRecession =>
      exact exact_redshift_formula_does_not_establish_exact_universal_recession_law
  | finiteNoisyCalibrationNotUniversalRecession =>
      exact noisy_finite_nebula_sample_does_not_establish_universal_recession_law
  | selectedSampleNotOriginalCatalog =>
      exact forty_two_selected_nebulae_do_not_identify_original_catalog_count
  | catalogCountsNotAssociatedExclusion =>
      exact catalog_and_sample_counts_do_not_identify_associated_exclusion
  | recordedMagnitudeNotAbsoluteMagnitude =>
      exact recorded_magnitude_and_distance_do_not_identify_absolute_magnitude
  | unitWeightNotDistanceWeightFormula =>
      exact unit_weight_at_zero_does_not_supply_original_distance_weighting
  | solarSpeedNotOriginalDirection =>
      exact solar_motion_speed_does_not_identify_original_direction
  | weightedEstimateNotUnweightedFootnote =>
      exact weighted_estimate_does_not_supply_unweighted_footnote_estimate
  | weightedEstimateNotZeroRoundedResidual =>
      exact weighted_estimate_does_not_erase_rounded_mean_residual
  | weightedMeanFitNotSquaredResidualMinimum =>
      have physical := NebularMeanCalibration.Countermodels.the_control_has_actual_positive_distances_and_source_weights.1
      have meanResidual := NebularMeanCalibration.Countermodels.zero_weighted_mean_residual_does_not_give_the_least_squares_normal_equation.2.1
      have values := NebularMeanCalibration.Countermodels.the_actual_mean_coefficient_is_not_the_least_squares_coefficient
      have smallerLoss := NebularMeanCalibration.Countermodels.the_mean_ratio_can_have_larger_actual_squared_residual_loss.2.2
      refine ⟨⟨physical, meanResidual, values.1, values.2.1⟩, ?_⟩
      intro minimum
      have positive : 0 < NebularMeanCalibration.Countermodels.control.leastSquaresCoefficient := by
        rw [values.2.2.2.1]
        norm_num
      exact not_le_of_gt smallerLoss (minimum _ positive)
  | distanceScaleIdentityNotReweightedMeanIdentity =>
      obtain ⟨physical, scaledPhysical, residuals, loss, different⟩ :=
        NebularMeanCalibration.ScaleControls.same_radial_residuals_do_not_fix_the_reweighted_mean_coefficient
      exact ⟨⟨physical, scaledPhysical, residuals, loss⟩, different⟩
  | roundedMeansNotPublishedWeightedFit =>
      exact published_weighted_means_do_not_determine_published_fit_by_division
  | magnitudeScatterNotDistanceUncertainty =>
      exact magnitude_scatter_does_not_supply_asymmetric_distance_uncertainty
  | positiveRadiiNotInitialCurrentIdentity =>
      exact positive_radius_estimates_do_not_identify_initial_with_current_radius
  | positiveRadiiNotCurrentStaticIdentity =>
      exact positive_radius_estimates_do_not_identify_current_with_static_radius
  | roundedRadiiNotExactPrintedRatio =>
      exact printed_radius_estimates_do_not_exactly_realize_printed_radius_ratio
  | localRecessionNotUniqueExpansionHistory =>
      exact ActualDynamicsControls.kinematic_histories_have_the_same_actual_local_hubble_rate
  | negligiblePressureNotGlobalZeroPressure =>
      exact astronomical_pressure_approximation_does_not_impose_global_zero_pressure
  | radiationWorkNotEstablishedExpansionCause =>
      exact radiation_pressure_work_does_not_identify_expansion_cause

theorem fidelity_certificate
    {T : LemaitreTypes}
    (context : SemanticContext T)
    (setup : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .variableRadiusSetup)
    (equations : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .fieldEquationsAndConservation)
    (expansion : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .constantMassExpansion)
    (redshift : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .redshiftAndVelocityDistance)
    (calibration : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .observationalCalibration)
    (causalScope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .causalScope)
    (complete : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | variableRadiusSetup => exact setup
  | fieldEquationsAndConservation => exact equations
  | constantMassExpansion => exact expansion
  | redshiftAndVelocityDistance => exact redshift
  | observationalCalibration => exact calibration
  | causalScope => exact causalScope
  | completeScopedResult => exact complete

end Fidelity

end PhysicsLogic.Papers.Lemaitre1927
