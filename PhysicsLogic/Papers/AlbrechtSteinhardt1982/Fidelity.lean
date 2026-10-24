import PhysicsLogic.Papers.AlbrechtSteinhardt1982.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Albrecht-Steinhardt New Inflation

The reviewed argument keeps old-inflation graceful-exit failure separate from
the new fluctuation/slow-evolution proposal, observed-region containment,
distinct flatness and homogeneity targets, approximation/tuning scope, and
deferred thermalization and baryogenesis calculations.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.AlbrechtSteinhardt1982

open PhysicsLogic.Logic

namespace Fidelity

def hotBigBangPuzzleDependencySteps : List StepId :=
  [.derivePuzzleResult, .statePuzzleSetup, .supplyPuzzleCalculation]

def thermalPhaseStructureDependencySteps : List StepId :=
  [.derivePhaseStructure, .statePotentialSetup, .supplyPhaseCalculation]

def standardBubbleNucleationDependencySteps : List StepId :=
  [.deriveNucleationResult, .stateNucleationSetup,
    .supplyNucleationCalculation]

def oldInflationGracefulExitFailureDependencySteps : List StepId :=
  [.deriveOldFailure, .stateOldExpansionSetup, .derivePhaseStructure,
    .statePotentialSetup, .supplyPhaseCalculation,
    .supplyOldFailureCalculation]

def fluctuationDominatedRegionDependencySteps : List StepId :=
  [.deriveFluctuationRegion, .statePotentialSetup, .stateFluctuationSetup,
    .deriveOldFailure, .stateOldExpansionSetup, .derivePhaseStructure,
    .supplyPhaseCalculation, .supplyOldFailureCalculation,
    .supplyFluctuationCalculation]

def slowFieldProlongedExpansionDependencySteps : List StepId :=
  [.deriveProlongedExpansion, .deriveFluctuationRegion,
    .statePotentialSetup, .stateFluctuationSetup, .deriveOldFailure,
    .stateOldExpansionSetup, .derivePhaseStructure, .supplyPhaseCalculation,
    .supplyOldFailureCalculation, .supplyFluctuationCalculation,
    .stateSlowSetup, .supplySlowCalculation]

def observedRegionContainmentDependencySteps : List StepId :=
  [.deriveRegionContainment, .deriveFluctuationRegion,
    .statePotentialSetup, .stateFluctuationSetup, .deriveOldFailure,
    .stateOldExpansionSetup, .derivePhaseStructure, .supplyPhaseCalculation,
    .supplyOldFailureCalculation, .supplyFluctuationCalculation,
    .deriveProlongedExpansion, .stateSlowSetup, .supplySlowCalculation,
    .supplyRadiusCalculation]

def tuningAndApproximationDependencySteps : List StepId :=
  [.retainTuningApproximation, .deriveFluctuationRegion,
    .statePotentialSetup, .stateFluctuationSetup, .deriveOldFailure,
    .stateOldExpansionSetup, .derivePhaseStructure, .supplyPhaseCalculation,
    .supplyOldFailureCalculation, .supplyFluctuationCalculation,
    .deriveProlongedExpansion, .stateSlowSetup, .supplySlowCalculation,
    .supplyRadiusCalculation]

def scopedCosmologicalResolutionDependencySteps : List StepId :=
  [.deriveCosmologicalResolution, .stateConsequenceSetup,
    .derivePuzzleResult, .statePuzzleSetup, .supplyPuzzleCalculation,
    .deriveFluctuationRegion, .statePotentialSetup, .stateFluctuationSetup,
    .deriveOldFailure, .stateOldExpansionSetup, .derivePhaseStructure,
    .supplyPhaseCalculation, .supplyOldFailureCalculation,
    .supplyFluctuationCalculation, .deriveProlongedExpansion,
    .stateSlowSetup, .supplySlowCalculation, .deriveRegionContainment,
    .supplyRadiusCalculation, .supplyConsequenceCalculation,
    .stateDistinctTargets]

def defectAndEntropyConsequencesDependencySteps : List StepId :=
  [.deriveDefectEntropy, .deriveFluctuationRegion, .statePotentialSetup,
    .stateFluctuationSetup, .deriveOldFailure, .stateOldExpansionSetup,
    .derivePhaseStructure, .supplyPhaseCalculation,
    .supplyOldFailureCalculation, .supplyFluctuationCalculation,
    .deriveRegionContainment, .deriveProlongedExpansion, .stateSlowSetup,
    .supplySlowCalculation, .supplyRadiusCalculation,
    .supplyConsequenceCalculation]

def deferredPostInflationPhysicsDependencySteps : List StepId :=
  [.retainDeferredPhysics, .stateScopeAssessment]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .puzzleResult,
     expectedSteps := hotBigBangPuzzleDependencySteps },
   { claim := .phaseStructure,
     expectedSteps := thermalPhaseStructureDependencySteps },
   { claim := .nucleationResult,
     expectedSteps := standardBubbleNucleationDependencySteps },
   { claim := .oldFailure,
     expectedSteps := oldInflationGracefulExitFailureDependencySteps },
   { claim := .fluctuationRegion,
     expectedSteps := fluctuationDominatedRegionDependencySteps },
   { claim := .prolongedExpansion,
     expectedSteps := slowFieldProlongedExpansionDependencySteps },
   { claim := .regionContainment,
     expectedSteps := observedRegionContainmentDependencySteps },
   { claim := .tuningApproximation,
     expectedSteps := tuningAndApproximationDependencySteps },
   { claim := .cosmologicalResolution,
     expectedSteps := scopedCosmologicalResolutionDependencySteps },
   { claim := .defectEntropy,
     expectedSteps := defectAndEntropyConsequencesDependencySteps },
   { claim := .deferredPhysics,
     expectedSteps := deferredPostInflationPhysicsDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .puzzleResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .phaseStructure,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .deferredCalculation] },
   { claim := .nucleationResult,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
       .deferredCalculation] },
   { claim := .oldFailure,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .deferredCalculation] },
   { claim := .fluctuationRegion,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .deferredCalculation] },
   { claim := .prolongedExpansion,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .deferredCalculation, .controlledApproximation] },
   { claim := .regionContainment,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .deferredCalculation, .controlledApproximation] },
   { claim := .tuningApproximation,
     expectedStatuses := [.controlledApproximation, .paperDerivation,
       .physicalPrinciple, .deferredCalculation] },
   { claim := .cosmologicalResolution,
     expectedStatuses := [.interpretiveInference, .physicalPrinciple,
       .paperDerivation, .deferredCalculation, .controlledApproximation] },
   { claim := .defectEntropy,
     expectedStatuses := [.interpretiveInference, .paperDerivation,
       .physicalPrinciple, .deferredCalculation,
       .controlledApproximation] },
   { claim := .deferredPhysics,
     expectedStatuses := [.openObligation, .controlledApproximation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .cosmologicalPuzzles, expectedRoutes := [] },
   { route := .thermalPhaseStructure, expectedRoutes := [] },
   { route := .oldInflationFailure,
     expectedRoutes := [.thermalPhaseStructure] },
   { route := .fluctuationSlowExpansion,
     expectedRoutes := [.thermalPhaseStructure, .oldInflationFailure] },
   { route := .expandedRegion,
     expectedRoutes := [.fluctuationSlowExpansion] },
   { route := .cosmologicalResolution,
     expectedRoutes := [.cosmologicalPuzzles,
       .fluctuationSlowExpansion, .expandedRegion] },
   { route := .scope, expectedRoutes := [] }]

inductive BoundaryId where
  | sufficientExpansionNotCompletedBubbleTransition
  | steepestDescentBreakdownNotSlowFieldEvolution
  | namedThermalPotentialNotPrintedEquationOne
  | namedVacuumExpansionNotPrintedEquationTwo
  | manyEfoldingsNotObservedRegionContainment
  | observedRegionContainmentNotFlatness
  | selectedTargetResolutionNotThermalization
  | selectedTargetResolutionNotBaryogenesis
  | erasedRadiativeLogarithmNotPrintedPotential
  | erasedThermalIntegralNotPrintedPotential
  | exactColemanWeinbergNotNearbyNonzeroTuning
  | nearbyNonzeroTuningNotExactColemanWeinberg
  | positiveBubbleNucleationNotConnectedPercolation
  | largeConvertedFractionNotConnectedPercolation
  | exactExponentialExpansionNotConnectedPercolation
  | rapidConnectedPercolationNotSufficientInflation
  | positiveRateNotIndependentlySuppliedPercolationThreshold
  | sufficientFalseVacuumInflationNotWallThermalization
  | evaluableSaddleRateNotTrustedSingleSaddle
  | multipleFluctuationPathsNotTrustedSingleSaddle
  | actualSaddleBreakdownNotHubbleDragSlowRoll
  | nearFlatPotentialNotHubbleDragEquation
  | fullKleinGordonDragNotAccelerationFreeSlowRoll
  | slowFieldMotionNotLongInflationaryDuration
  | sixtyActualExponentialEfoldingsNotObservedContainment
  | observedContainmentNotSourceParameterTuning
  | actualObservedContainmentNotFlatness
  | noNonthermalMonopolesNotNoThermalMonopoles
  | noObservedDomainWallsNotNoGlobalDomainWalls
  | sourceTargetResolutionNotThermalization
  | sourceTargetResolutionNotBaryogenesis
  | sourceTargetResolutionNotCurvatureAnalysis
  | sourceTargetResolutionNotCompletePerturbationSpectrum
deriving DecidableEq, Repr

open NewInflationFramework.Countermodels
open SourcePhysics

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .sufficientExpansionNotCompletedBubbleTransition =>
      PaperFidelity.Separates
        (outpacedBubbleGrowth.HasSufficientExpansion)
        (outpacedBubbleGrowth.TransitionCompletes)
  | .steepestDescentBreakdownNotSlowFieldEvolution =>
      PaperFidelity.Separates
        (rapidPostBarrierEvolution.SteepestDescentBreaksDown)
        (rapidPostBarrierEvolution.FieldEvolutionIsSlow)
  | .namedThermalPotentialNotPrintedEquationOne =>
      PaperFidelity.Separates
        (wrongThermalPotentialValue.HasFiniteTemperaturePotentialData)
        (wrongThermalPotentialValue.RetainsEquationOne)
  | .namedVacuumExpansionNotPrintedEquationTwo =>
      PaperFidelity.Separates
        (expandingWithWrongVacuumRate.HasVacuumExpansionData)
        (expandingWithWrongVacuumRate.RetainsEquationTwo)
  | .manyEfoldingsNotObservedRegionContainment =>
      PaperFidelity.Separates
        (insufficientFluctuationRadius.HasManyEfoldings)
        (insufficientFluctuationRadius.ContainsObservedRegion)
  | .observedRegionContainmentNotFlatness =>
      PaperFidelity.Separates
        (containedButCurvedPatch.ContainsObservedRegion)
        (containedButCurvedPatch.ProducesFlatness)
  | .selectedTargetResolutionNotThermalization =>
      PaperFidelity.Separates
        (unresolvedPostInflationPhysics.SolvesSelectedTargets)
        (unresolvedPostInflationPhysics.ThermalizationAnalyzed)
  | .selectedTargetResolutionNotBaryogenesis =>
      PaperFidelity.Separates
        (unresolvedPostInflationPhysics.SolvesSelectedTargets)
        (unresolvedPostInflationPhysics.BaryogenesisAnalyzed)
  | .erasedRadiativeLogarithmNotPrintedPotential =>
      PaperFidelity.Separates
        (sourceRadiativePotentialWithoutLogarithm
          sourceRadiativePotentialReadout = -19)
        (sourceRadiativePotentialWithoutLogarithm
          sourceRadiativePotentialReadout =
            sourceRadiativePotential sourceRadiativePotentialReadout)
  | .erasedThermalIntegralNotPrintedPotential =>
      PaperFidelity.Separates
        (sourceRadiativePotentialWithoutThermalContribution
          sourceRadiativePotentialReadout = -20 + 16 * Real.log 4)
        (sourceRadiativePotentialWithoutThermalContribution
          sourceRadiativePotentialReadout =
            sourceRadiativePotential sourceRadiativePotentialReadout)
  | .exactColemanWeinbergNotNearbyNonzeroTuning =>
      PaperFidelity.Separates
        (radiativeQuadraticCoefficient exactColemanWeinbergReadout = 0)
        (radiativeQuadraticCoefficient exactColemanWeinbergReadout = 1 / 100)
  | .nearbyNonzeroTuningNotExactColemanWeinberg =>
      PaperFidelity.Separates
        (radiativeQuadraticCoefficient nearColemanWeinbergReadout = 1 / 100)
        (radiativeQuadraticCoefficient nearColemanWeinbergReadout = 0)
  | .positiveBubbleNucleationNotConnectedPercolation =>
      PaperFidelity.Separates
        sourceSubcriticalBubbleReadout.SourcePositiveNucleationAt
        sourceSubcriticalBubbleReadout.SourceConnectedPercolationAt
  | .largeConvertedFractionNotConnectedPercolation =>
      PaperFidelity.Separates
        sourceSubcriticalBubbleReadout.SourceLargeConvertedFractionAt
        sourceSubcriticalBubbleReadout.SourceConnectedPercolationAt
  | .exactExponentialExpansionNotConnectedPercolation =>
      PaperFidelity.Separates
        sourceSubcriticalBubbleReadout.SourceExponentialExpansionAt
        sourceSubcriticalBubbleReadout.SourceConnectedPercolationAt
  | .rapidConnectedPercolationNotSufficientInflation =>
      PaperFidelity.Separates
        sourceRapidPercolationReadout.SourceConnectedPercolationAt
        sourceRapidPercolationReadout.SourceSufficientInflationAt
  | .positiveRateNotIndependentlySuppliedPercolationThreshold =>
      PaperFidelity.Separates
        sourceMissingPercolationCriterionReadout.SourcePositiveNucleationAt
        sourceMissingPercolationCriterionReadout.SourceSubcriticalPercolationAt
  | .sufficientFalseVacuumInflationNotWallThermalization =>
      PaperFidelity.Separates
        sourceSubcriticalBubbleReadout.SourceSufficientInflationAt
        sourceSubcriticalBubbleReadout.SourceWallThermalizationAt
  | .evaluableSaddleRateNotTrustedSingleSaddle =>
      PaperFidelity.Separates
        (0 < steepestDescentNucleationRate
          sourceSuccessfulFluctuationPatch.temperature
          sourceSuccessfulFluctuationPatch.barrierFreeEnergyOverTemperature)
        sourceSuccessfulFluctuationPatch.SourceTrustedSingleSaddleAt
  | .multipleFluctuationPathsNotTrustedSingleSaddle =>
      PaperFidelity.Separates
        sourceSuccessfulFluctuationPatch.SourceMultipleFluctuationPathsAt
        sourceSuccessfulFluctuationPatch.SourceTrustedSingleSaddleAt
  | .actualSaddleBreakdownNotHubbleDragSlowRoll =>
      PaperFidelity.Separates
        sourceSaddleBreakdownWithoutSlowEvolution.SourceSteepestDescentBreakdownAt
        sourceSaddleBreakdownWithoutSlowEvolution.SourceHubbleDragSlowEvolutionAt
  | .nearFlatPotentialNotHubbleDragEquation =>
      PaperFidelity.Separates
        sourceNearFlatPotentialWithoutHubbleDrag.SourceNearFlatPotentialAt
        sourceNearFlatPotentialWithoutHubbleDrag.SourceHubbleDragSlowEvolutionAt
  | .fullKleinGordonDragNotAccelerationFreeSlowRoll =>
      PaperFidelity.Separates
        sourceAcceleratingFluctuationPatch.SourceHubbleDragSlowEvolutionAt
        (3 * sourceAcceleratingFluctuationPatch.hubble *
            sourceAcceleratingFluctuationPatch.fieldVelocity +
          sourceAcceleratingFluctuationPatch.potentialSlope = 0)
  | .slowFieldMotionNotLongInflationaryDuration =>
      PaperFidelity.Separates
        sourceSlowEvolutionWithoutLongDuration.SourceHubbleDragSlowEvolutionAt
        sourceSlowEvolutionWithoutLongDuration.SourceManyActualEFoldingsAt
  | .sixtyActualExponentialEfoldingsNotObservedContainment =>
      PaperFidelity.Separates
        sourceSixtyEFoldingsWithoutContainment.SourceManyActualEFoldingsAt
        sourceSixtyEFoldingsWithoutContainment.SourceObservedContainmentAt
  | .observedContainmentNotSourceParameterTuning =>
      PaperFidelity.Separates
        sourceContainmentWithoutTuning.SourceObservedContainmentAt
        sourceContainmentWithoutTuning.SourceRequiredTuningAt
  | .actualObservedContainmentNotFlatness =>
      PaperFidelity.Separates
        sourceContainedButCurvedFluctuationPatch.SourceObservedContainmentAt
        sourceContainedButCurvedFluctuationPatch.SourceFlatnessAt
  | .noNonthermalMonopolesNotNoThermalMonopoles =>
      PaperFidelity.Separates
        sourceSuccessfulFluctuationPatch.SourceNoNonthermalMonopolesAt
        sourceSuccessfulFluctuationPatch.SourceNoMonopolesAt
  | .noObservedDomainWallsNotNoGlobalDomainWalls =>
      PaperFidelity.Separates
        sourceSuccessfulFluctuationPatch.SourceNoObservedDomainWallsAt
        sourceSuccessfulFluctuationPatch.SourceNoGlobalDomainWallsAt
  | .sourceTargetResolutionNotThermalization =>
      PaperFidelity.Separates
        sourceSuccessfulFluctuationPatch.SourceSelectedCosmologicalTargetsAt
        sourceSuccessfulFluctuationPatch.SourceThermalizationAnalyzedAt
  | .sourceTargetResolutionNotBaryogenesis =>
      PaperFidelity.Separates
        sourceSuccessfulFluctuationPatch.SourceSelectedCosmologicalTargetsAt
        sourceSuccessfulFluctuationPatch.SourceBaryogenesisAnalyzedAt
  | .sourceTargetResolutionNotCurvatureAnalysis =>
      PaperFidelity.Separates
        sourceSuccessfulFluctuationPatch.SourceSelectedCosmologicalTargetsAt
        sourceSuccessfulFluctuationPatch.SourceCurvatureAnalyzedAt
  | .sourceTargetResolutionNotCompletePerturbationSpectrum =>
      PaperFidelity.Separates
        sourceSuccessfulFluctuationPatch.SourceSelectedCosmologicalTargetsAt
        sourceSuccessfulFluctuationPatch.SourcePerturbationSpectrumCalculatedAt

set_option maxRecDepth 200000 in
set_option maxHeartbeats 18000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | sufficientExpansionNotCompletedBubbleTransition =>
      exact exponential_expansion_does_not_imply_transition_completion
  | steepestDescentBreakdownNotSlowFieldEvolution =>
      exact steepest_descent_breakdown_does_not_imply_slow_field_evolution
  | namedThermalPotentialNotPrintedEquationOne =>
      exact named_finite_temperature_potential_does_not_supply_equation_one
  | namedVacuumExpansionNotPrintedEquationTwo =>
      exact named_vacuum_expansion_does_not_supply_equation_two
  | manyEfoldingsNotObservedRegionContainment =>
      exact many_efoldings_do_not_imply_observed_region_containment
  | observedRegionContainmentNotFlatness =>
      exact observed_region_containment_does_not_by_itself_establish_flatness
  | selectedTargetResolutionNotThermalization =>
      obtain ⟨solved, notThermalized, _notBaryogenesis⟩ :=
        solving_selected_targets_does_not_complete_deferred_calculations
      exact ⟨solved, notThermalized⟩
  | selectedTargetResolutionNotBaryogenesis =>
      obtain ⟨solved, _notThermalized, notBaryogenesis⟩ :=
        solving_selected_targets_does_not_complete_deferred_calculations
      exact ⟨solved, notBaryogenesis⟩
  | erasedRadiativeLogarithmNotPrintedPotential =>
      exact erasing_radiative_logarithm_changes_source_potential
  | erasedThermalIntegralNotPrintedPotential =>
      exact erasing_thermal_integral_changes_source_potential
  | exactColemanWeinbergNotNearbyNonzeroTuning =>
      exact exact_coleman_weinberg_cancellation_is_not_nonzero_nearby_tuning
  | nearbyNonzeroTuningNotExactColemanWeinberg =>
      exact nearby_coleman_weinberg_tuning_does_not_cancel_quadratic_term
  | positiveBubbleNucleationNotConnectedPercolation =>
      exact positive_bubble_nucleation_does_not_imply_connected_percolation
  | largeConvertedFractionNotConnectedPercolation =>
      exact large_new_phase_fraction_does_not_imply_connected_bubbles
  | exactExponentialExpansionNotConnectedPercolation =>
      exact exact_exponential_inflation_does_not_imply_connected_bubbles
  | rapidConnectedPercolationNotSufficientInflation =>
      exact connected_rapid_percolation_can_sacrifice_sufficient_inflation
  | positiveRateNotIndependentlySuppliedPercolationThreshold =>
      exact positive_bubble_rate_does_not_supply_independent_percolation_threshold
  | sufficientFalseVacuumInflationNotWallThermalization =>
      exact sufficient_false_vacuum_inflation_does_not_thermalize_bubble_walls
  | evaluableSaddleRateNotTrustedSingleSaddle =>
      exact evaluable_formal_saddle_rate_does_not_make_the_saddle_trustworthy
  | multipleFluctuationPathsNotTrustedSingleSaddle =>
      exact multiple_fluctuation_paths_exclude_a_trusted_single_bubble_saddle
  | actualSaddleBreakdownNotHubbleDragSlowRoll =>
      exact steepest_descent_breakdown_does_not_imply_drag_controlled_slow_roll
  | nearFlatPotentialNotHubbleDragEquation =>
      exact near_flat_potential_does_not_supply_the_hubble_drag_equation
  | fullKleinGordonDragNotAccelerationFreeSlowRoll =>
      exact full_klein_gordon_drag_does_not_imply_acceleration_free_slow_roll
  | slowFieldMotionNotLongInflationaryDuration =>
      exact slow_field_motion_does_not_imply_a_long_inflationary_duration
  | sixtyActualExponentialEfoldingsNotObservedContainment =>
      exact sixty_actual_exponential_efoldings_need_not_contain_observed_region
  | observedContainmentNotSourceParameterTuning =>
      exact observed_region_containment_does_not_supply_model_parameter_tuning
  | actualObservedContainmentNotFlatness =>
      exact actual_observed_containment_does_not_imply_flatness
  | noNonthermalMonopolesNotNoThermalMonopoles =>
      exact eliminating_nonthermal_monopoles_allows_thermal_monopoles
  | noObservedDomainWallsNotNoGlobalDomainWalls =>
      exact no_observed_domain_wall_does_not_mean_no_global_domain_walls
  | sourceTargetResolutionNotThermalization =>
      obtain ⟨solved, notThermalized, _⟩ :=
        successful_source_targets_leave_thermalization_and_baryogenesis_open
      exact ⟨solved, notThermalized⟩
  | sourceTargetResolutionNotBaryogenesis =>
      obtain ⟨solved, _, notBaryogenesis⟩ :=
        successful_source_targets_leave_thermalization_and_baryogenesis_open
      exact ⟨solved, notBaryogenesis⟩
  | sourceTargetResolutionNotCurvatureAnalysis =>
      obtain ⟨solved, notCurvature, _⟩ :=
        successful_source_targets_leave_curvature_and_perturbations_open
      exact ⟨solved, notCurvature⟩
  | sourceTargetResolutionNotCompletePerturbationSpectrum =>
      obtain ⟨solved, _, notSpectrum⟩ :=
        successful_source_targets_leave_curvature_and_perturbations_open
      exact ⟨solved, notSpectrum⟩

theorem fidelity_certificate
    {T : CosmologyTypes}
    (context : SemanticContext T)
    (puzzles : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .cosmologicalPuzzles)
    (phase : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .thermalPhaseStructure)
    (oldFailure : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .oldInflationFailure)
    (fluctuations : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .fluctuationSlowExpansion)
    (region : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .expandedRegion)
    (resolution : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .cosmologicalResolution)
    (scope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scope) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | cosmologicalPuzzles => exact puzzles
  | thermalPhaseStructure => exact phase
  | oldInflationFailure => exact oldFailure
  | fluctuationSlowExpansion => exact fluctuations
  | expandedRegion => exact region
  | cosmologicalResolution => exact resolution
  | scope => exact scope

end Fidelity

end PhysicsLogic.Papers.AlbrechtSteinhardt1982
