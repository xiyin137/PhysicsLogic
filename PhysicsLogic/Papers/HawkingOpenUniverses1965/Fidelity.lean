import PhysicsLogic.Papers.HawkingOpenUniverses1965.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for HawkingOpenUniverses1965

The printed large-sphere convergence formula, strict trapping margin, perturbation robustness, imported global incompleteness, and past-versus-future affine incompleteness remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.HawkingOpenUniverses1965

open PhysicsLogic.Logic

namespace Fidelity

set_option backward.isDefEq.respectTransparency false

open OpenUniverseFramework.Countermodels
open RobertsonWalkerMetricFormulaReadout
open HyperbolicCoveringReadout
open RobertsonWalkerGeometry
open RobertsonWalkerGeometry.PerturbationGeometry
open PhysicsLogic.Framework.NullSurfaceGeometry

def symmetryScopeDependencySteps : List StepId :=
  [.deriveSymmetryScope, .stateHistoricalMotivation]

def convergenceFormulaDependencySteps : List StepId :=
  [.retainPrintedLargeSphereFormula, .stateOpenModel, .supplyLargeSphereCalculation]

def trappedResultDependencySteps : List StepId :=
  [.derivePastTrappedSurface, .stateOpenModel, .supplyLargeSphereCalculation]

def homogeneousCompletenessHypothesisDependencySteps : List StepId :=
  [.supposeHomogeneousPastCompleteness, .stateHomogeneousGlobal,
   .derivePastTrappedSurface, .stateOpenModel, .supplyLargeSphereCalculation]

def homogeneousFocusingResultDependencySteps : List StepId :=
  [.deriveHomogeneousFocusing, .stateHomogeneousGlobal, .derivePastTrappedSurface,
   .stateOpenModel, .supplyLargeSphereCalculation,
   .supposeHomogeneousPastCompleteness, .supplyHomogeneousFocusingCalculation]

def homogeneousBoundaryResultDependencySteps : List StepId :=
  [.deriveHomogeneousBoundary, .stateHomogeneousGlobal, .derivePastTrappedSurface,
   .stateOpenModel, .supplyLargeSphereCalculation,
   .supposeHomogeneousPastCompleteness, .deriveHomogeneousFocusing,
   .supplyHomogeneousFocusingCalculation, .supplyHomogeneousBoundaryCalculation]

def homogeneousIncompletenessDependencySteps : List StepId :=
  [.deriveHomogeneousIncompleteness, .stateHomogeneousGlobal,
   .derivePastTrappedSurface, .stateOpenModel,
   .supplyLargeSphereCalculation, .deriveHomogeneousBoundary,
   .deriveHomogeneousFocusing, .supplyHomogeneousFocusingCalculation,
   .supplyHomogeneousBoundaryCalculation, .supplyHomogeneousTopologyCalculation]

def perturbationSetupDependencySteps : List StepId :=
  [.derivePerturbationSetup, .derivePastTrappedSurface, .stateOpenModel,
   .supplyLargeSphereCalculation, .statePerturbationInputs]

def perturbedTrappedDependencySteps : List StepId :=
  [.derivePerturbedTrappedSurface, .derivePerturbationSetup,
   .derivePastTrappedSurface, .stateOpenModel, .supplyLargeSphereCalculation,
   .statePerturbationInputs, .supplyPerturbationCalculation]

def perturbedCompletenessHypothesisDependencySteps : List StepId :=
  [.supposePerturbedPastCompleteness, .statePerturbedGlobal,
   .derivePerturbedTrappedSurface, .derivePerturbationSetup,
   .derivePastTrappedSurface, .stateOpenModel, .supplyLargeSphereCalculation,
   .statePerturbationInputs, .supplyPerturbationCalculation]

def perturbedFocusingResultDependencySteps : List StepId :=
  [.derivePerturbedFocusing, .statePerturbedGlobal, .derivePerturbedTrappedSurface,
   .derivePerturbationSetup, .derivePastTrappedSurface, .stateOpenModel,
   .supplyLargeSphereCalculation, .statePerturbationInputs,
   .supplyPerturbationCalculation, .supposePerturbedPastCompleteness,
   .supplyPerturbedFocusingCalculation]

def perturbedBoundaryResultDependencySteps : List StepId :=
  [.derivePerturbedBoundary, .statePerturbedGlobal, .derivePerturbedTrappedSurface,
   .derivePerturbationSetup, .derivePastTrappedSurface, .stateOpenModel,
   .supplyLargeSphereCalculation, .statePerturbationInputs,
   .supplyPerturbationCalculation, .supposePerturbedPastCompleteness,
   .derivePerturbedFocusing, .supplyPerturbedFocusingCalculation,
   .supplyPerturbedBoundaryCalculation]

def perturbedIncompletenessDependencySteps : List StepId :=
  [.derivePerturbedIncompleteness, .statePerturbedGlobal,
   .derivePerturbedTrappedSurface, .derivePerturbationSetup,
   .derivePastTrappedSurface, .stateOpenModel, .supplyLargeSphereCalculation,
   .statePerturbationInputs, .supplyPerturbationCalculation, .derivePerturbedBoundary,
   .derivePerturbedFocusing, .supplyPerturbedFocusingCalculation,
   .supplyPerturbedBoundaryCalculation, .supplyPerturbedTopologyCalculation]

def robustIncompletenessDependencySteps : List StepId :=
  [.deriveRobustIncompleteness, .derivePerturbedIncompleteness,
   .statePerturbedGlobal,
   .derivePerturbedTrappedSurface, .derivePerturbationSetup,
   .derivePastTrappedSurface, .stateOpenModel, .supplyLargeSphereCalculation,
   .statePerturbationInputs, .supplyPerturbationCalculation, .derivePerturbedBoundary,
   .derivePerturbedFocusing, .supplyPerturbedFocusingCalculation,
   .supplyPerturbedBoundaryCalculation, .supplyPerturbedTopologyCalculation,
   .stateIrregularityInterpretation]

def weakerResultDependencySteps : List StepId :=
  [.deriveWeakerReplacement, .stateWeakerConditions, .supplyWeakerCalculation]

def conclusionDependencySteps : List StepId :=
  [.retainQualifiedConclusion, .deriveRobustIncompleteness,
   .derivePerturbedIncompleteness, .statePerturbedGlobal,
   .derivePerturbedTrappedSurface, .derivePerturbationSetup,
   .derivePastTrappedSurface, .stateOpenModel, .supplyLargeSphereCalculation,
   .statePerturbationInputs, .supplyPerturbationCalculation, .derivePerturbedBoundary,
   .derivePerturbedFocusing, .supplyPerturbedFocusingCalculation,
   .supplyPerturbedBoundaryCalculation, .supplyPerturbedTopologyCalculation,
   .stateIrregularityInterpretation, .statePhysicalInterpretation, .statePaperScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .historicalMotivation, expectedSteps := [.stateHistoricalMotivation] },
   { claim := .symmetryScope, expectedSteps := symmetryScopeDependencySteps },
   { claim := .modelSetup, expectedSteps := [.stateOpenModel] },
   { claim := .convergenceCalculation, expectedSteps := [.supplyLargeSphereCalculation] },
   { claim := .convergenceFormula, expectedSteps := convergenceFormulaDependencySteps },
   { claim := .trappedResult, expectedSteps := trappedResultDependencySteps },
   { claim := .homogeneousGlobal, expectedSteps := [.stateHomogeneousGlobal] },
   { claim := .homogeneousCompletenessHypothesis, expectedSteps := homogeneousCompletenessHypothesisDependencySteps },
   { claim := .homogeneousFocusingCalculation, expectedSteps := [.supplyHomogeneousFocusingCalculation] },
   { claim := .homogeneousFocusingResult, expectedSteps := homogeneousFocusingResultDependencySteps },
   { claim := .homogeneousBoundaryCalculation, expectedSteps := [.supplyHomogeneousBoundaryCalculation] },
   { claim := .homogeneousBoundaryResult, expectedSteps := homogeneousBoundaryResultDependencySteps },
   { claim := .homogeneousTopologyCalculation, expectedSteps := [.supplyHomogeneousTopologyCalculation] },
   { claim := .homogeneousIncompleteness, expectedSteps := homogeneousIncompletenessDependencySteps },
   { claim := .perturbationInputs, expectedSteps := [.statePerturbationInputs] },
   { claim := .perturbationSetup, expectedSteps := perturbationSetupDependencySteps },
   { claim := .perturbationCalculation, expectedSteps := [.supplyPerturbationCalculation] },
   { claim := .perturbedTrapped, expectedSteps := perturbedTrappedDependencySteps },
   { claim := .perturbedGlobal, expectedSteps := [.statePerturbedGlobal] },
   { claim := .perturbedCompletenessHypothesis, expectedSteps := perturbedCompletenessHypothesisDependencySteps },
   { claim := .perturbedFocusingCalculation, expectedSteps := [.supplyPerturbedFocusingCalculation] },
   { claim := .perturbedFocusingResult, expectedSteps := perturbedFocusingResultDependencySteps },
   { claim := .perturbedBoundaryCalculation, expectedSteps := [.supplyPerturbedBoundaryCalculation] },
   { claim := .perturbedBoundaryResult, expectedSteps := perturbedBoundaryResultDependencySteps },
   { claim := .perturbedTopologyCalculation, expectedSteps := [.supplyPerturbedTopologyCalculation] },
   { claim := .perturbedIncompleteness, expectedSteps := perturbedIncompletenessDependencySteps },
   { claim := .irregularityInterpretation, expectedSteps := [.stateIrregularityInterpretation] },
   { claim := .robustIncompleteness, expectedSteps := robustIncompletenessDependencySteps },
   { claim := .weakerConditions, expectedSteps := [.stateWeakerConditions] },
   { claim := .weakerCalculation, expectedSteps := [.supplyWeakerCalculation] },
   { claim := .weakerResult, expectedSteps := weakerResultDependencySteps },
   { claim := .physicalInterpretation, expectedSteps := [.statePhysicalInterpretation] },
   { claim := .scope, expectedSteps := [.statePaperScope] },
   { claim := .conclusion, expectedSteps := conclusionDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .historicalMotivation, expectedStatuses := [.physicalPrinciple] },
   { claim := .symmetryScope, expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .modelSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .convergenceCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .convergenceFormula, expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .trappedResult, expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .homogeneousGlobal, expectedStatuses := [.physicalPrinciple] },
   { claim := .homogeneousCompletenessHypothesis, expectedStatuses := [.reductioHypothesis, .physicalPrinciple, .paperDerivation] },
   { claim := .homogeneousFocusingCalculation, expectedStatuses := [.importedResult] },
   { claim := .homogeneousFocusingResult, expectedStatuses := [.importedResult, .physicalPrinciple, .paperDerivation, .reductioHypothesis] },
   { claim := .homogeneousBoundaryCalculation, expectedStatuses := [.importedResult] },
   { claim := .homogeneousBoundaryResult, expectedStatuses := [.importedResult, .physicalPrinciple, .paperDerivation, .reductioHypothesis] },
   { claim := .homogeneousTopologyCalculation, expectedStatuses := [.importedResult] },
   { claim := .homogeneousIncompleteness, expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation,
     .importedResult] },
   { claim := .perturbationInputs, expectedStatuses := [.physicalPrinciple] },
   { claim := .perturbationSetup, expectedStatuses := [.controlledApproximation, .paperDerivation, .physicalPrinciple] },
   { claim := .perturbationCalculation, expectedStatuses := [.controlledApproximation] },
   { claim := .perturbedTrapped, expectedStatuses := [.controlledApproximation, .paperDerivation, .physicalPrinciple] },
   { claim := .perturbedGlobal, expectedStatuses := [.physicalPrinciple] },
   { claim := .perturbedCompletenessHypothesis, expectedStatuses := [.reductioHypothesis, .physicalPrinciple, .controlledApproximation, .paperDerivation] },
   { claim := .perturbedFocusingCalculation, expectedStatuses := [.importedResult] },
   { claim := .perturbedFocusingResult, expectedStatuses := [.importedResult, .physicalPrinciple, .controlledApproximation, .paperDerivation,
     .reductioHypothesis] },
   { claim := .perturbedBoundaryCalculation, expectedStatuses := [.importedResult] },
   { claim := .perturbedBoundaryResult, expectedStatuses := [.importedResult, .physicalPrinciple, .controlledApproximation, .paperDerivation,
     .reductioHypothesis] },
   { claim := .perturbedTopologyCalculation, expectedStatuses := [.importedResult] },
   { claim := .perturbedIncompleteness, expectedStatuses := [.logicalRule, .physicalPrinciple, .controlledApproximation,
     .paperDerivation, .importedResult] },
   { claim := .irregularityInterpretation, expectedStatuses := [.interpretiveInference] },
   { claim := .robustIncompleteness, expectedStatuses := [.paperDerivation, .logicalRule, .physicalPrinciple,
     .controlledApproximation, .importedResult, .interpretiveInference] },
   { claim := .weakerConditions, expectedStatuses := [.physicalPrinciple] },
   { claim := .weakerCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .weakerResult, expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .physicalInterpretation, expectedStatuses := [.interpretiveInference] },
   { claim := .scope, expectedStatuses := [.openObligation] },
   { claim := .conclusion, expectedStatuses := [.interpretiveInference, .paperDerivation, .logicalRule,
     .physicalPrinciple, .controlledApproximation, .importedResult, .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .historicalScope, expectedRoutes := [] },
   { route := .pastTrappedSurface, expectedRoutes := [] },
   { route := .homogeneousIncompleteness, expectedRoutes := [.pastTrappedSurface] },
   { route := .perturbationRobustness, expectedRoutes := [.pastTrappedSurface] },
   { route := .weakerGlobalConditions, expectedRoutes := [] },
   { route := .scope, expectedRoutes := [.perturbationRobustness] }]

inductive BoundaryId where
  | printedConvergenceNotNormalizedScreen
  | nonnegativeConvergenceNotStrictMargin
  | onePointControlNotWholeSurfaceTrapping
  | pastIncompletenessNotFutureIncompleteness
  | flatMetricNotNegativeCurvature
  | closedMetricFormulaNotFlatOrOpenProvedScope
  | negativeCurvatureNotNoncompactQuotient
  | boundedQuotientNotBoundedCover
  | zeroDeckTranslationNotNoncompactCover
  | coveringObstructionNotQuotientObstruction
  | positiveDensityNotPastTrappedSmallSphere
  | oneNullConvergenceNotPastTrappedSphere
  | nonstrictMarginNotStrictPerturbedTrapping
  | nonstrictPerturbationBoundNotSourceMargin
  | oneNullFamilyControlNotTwoFamilyTrapping
  | positiveDensityNotUniformMatterFlowBound
  | causalCoverNotNoncompactMatterSurface
  | noncompactMatterSurfaceNotCauchyComplete
  | pastIncompletenessNotCurvatureDivergence
  | hyperbolicMetricNotClosedPositiveCurvature
  | friedmannDensityNotExpandingBranch
  | zeroDensityExpansionNotPastTrappedSphere
  | printedMarginNotNormalizedPerturbationError
  | strictTrappingNotHomogeneousConvergence
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .printedConvergenceNotNormalizedScreen =>
      PaperFidelity.Separates
        (PastTrappedRoundSphereAt expandingScale 0 2 0 ∧
          ScreenNormalization.screenConvergence expandingScale 0 2 0 (Real.pi / 2) true = 1 / 2)
        (printedConvergence (expandingScale 0) 1 2 0 true =
          ScreenNormalization.screenConvergence expandingScale 0 2 0 (Real.pi / 2) true)
  | .nonnegativeConvergenceNotStrictMargin =>
      PaperFidelity.Separates
        (printedConvergence 1 1 1 0 true = 0)
        (PastTrappedRoundSphereAt expandingScale 0 1 0)
  | .onePointControlNotWholeSurfaceTrapping =>
      PaperFidelity.Separates
        ((perturbedReadout sampledOffset).RegularGeometryAt .past ∧
          ∀ outward : Bool, (perturbedReadout sampledOffset).convergenceAt (pole true) outward =
            reference.convergenceAt (pole true) outward)
        ((perturbedReadout sampledOffset).NonvacuousOrientedTrappingAt .past)
  | .pastIncompletenessNotFutureIncompleteness =>
      PaperFidelity.Separates
        (pastNullIncomplete pastIncompleteWithUnboundedFutureAffineReach)
        (futureNullIncomplete pastIncompleteWithUnboundedFutureAffineReach)
  | .flatMetricNotNegativeCurvature =>
      PaperFidelity.Separates
        flatRobertsonWalkerMetric.SourceFormulaAt
        (flatRobertsonWalkerMetric.curvatureIndexValue = -1)
  | .closedMetricFormulaNotFlatOrOpenProvedScope =>
      PaperFidelity.Separates
        closedRobertsonWalkerMetric.SourceFormulaAt
        (closedRobertsonWalkerMetric.curvatureIndexValue = 0 ∨
          closedRobertsonWalkerMetric.curvatureIndexValue = -1)
  | .negativeCurvatureNotNoncompactQuotient =>
      PaperFidelity.Separates
        originalCompactHyperbolicCoverReadout.NegativeCurvatureCompactQuotientAt
        (QuotientNoncompactAt originalCompactHyperbolicCoverReadout)
  | .boundedQuotientNotBoundedCover =>
      PaperFidelity.Separates
        originalCompactHyperbolicCoverReadout.NegativeCurvatureCompactQuotientAt
        (CoveringCoordinateBoundedAt originalCompactHyperbolicCoverReadout)
  | .zeroDeckTranslationNotNoncompactCover =>
      PaperFidelity.Separates
        zeroDeckTranslationCover.NegativeCurvatureCompactQuotientAt
        zeroDeckTranslationCover.NoncompactCoverAt
  | .coveringObstructionNotQuotientObstruction =>
      PaperFidelity.Separates
        (CoveringPastObstructionAt missingQuotientObstructionCover)
        (QuotientPastObstructionAt missingQuotientObstructionCover)
  | .positiveDensityNotPastTrappedSmallSphere =>
      PaperFidelity.Separates
        (FriedmannDensityAt 1 1 0 3 ∧ (0 : Real) < 3)
        (PastTrappedRoundSphereAt expandingScale 0 (1 / 2) 0)
  | .oneNullConvergenceNotPastTrappedSphere =>
      PaperFidelity.Separates
        ((normalAreaReadout expandingScale 0 (1 / 2) 0).RegularGeometryAt .past ∧
          ∀ point : RoundPoint, 0 < (normalAreaReadout expandingScale 0 (1 / 2) 0).convergenceAt point false)
        ((normalAreaReadout expandingScale 0 (1 / 2) 0).NonvacuousOrientedTrappingAt .past)
  | .nonstrictMarginNotStrictPerturbedTrapping =>
      PaperFidelity.Separates
        ((perturbedReadout saturatedOffset).RegularGeometryAt .past ∧ UniformAreaErrorAt saturatedOffset (1 / 2))
        ((perturbedReadout saturatedOffset).NonvacuousOrientedTrappingAt .past)
  | .nonstrictPerturbationBoundNotSourceMargin =>
      PaperFidelity.Separates
        (NonStrictFiniteMarginAt marginSaturatedPerturbation)
        marginSaturatedPerturbation.SourceMarginAt
  | .oneNullFamilyControlNotTwoFamilyTrapping =>
      PaperFidelity.Separates
        ((perturbedReadout oneFamilyOffset).RegularGeometryAt .past ∧
          ∀ point : RoundPoint, (perturbedReadout oneFamilyOffset).convergenceAt point false =
            reference.convergenceAt point false)
        ((perturbedReadout oneFamilyOffset).NonvacuousOrientedTrappingAt .past)
  | .positiveDensityNotUniformMatterFlowBound =>
      PaperFidelity.Separates
        (PositiveMatterDensityLowerBoundAt unboundedMatterFlowTilt)
        (SelectedMatterFlowBoundAt unboundedMatterFlowTilt)
  | .causalCoverNotNoncompactMatterSurface =>
      PaperFidelity.Separates
        (causalCoverWithCompactMatterSurface.coveringClosedTimelikeLineCount = 0)
        (MatterSurfaceNoncompactAt causalCoverWithCompactMatterSurface)
  | .noncompactMatterSurfaceNotCauchyComplete =>
      PaperFidelity.Separates
        (MatterSurfaceNoncompactAt noncompactIncompleteMatterSurface)
        (MatterSurfaceCompleteAt noncompactIncompleteMatterSurface)
  | .pastIncompletenessNotCurvatureDivergence =>
      PaperFidelity.Separates
        incompletePastWithBoundedCurvature.PastIncompleteAt
        incompletePastWithBoundedCurvature.CurvatureUnboundedAt
  | .hyperbolicMetricNotClosedPositiveCurvature =>
      PaperFidelity.Separates
        originalHyperbolicMetricReadout.SourceFormulaAt
        (originalHyperbolicMetricReadout.curvatureIndexValue = 1)
  | .friedmannDensityNotExpandingBranch =>
      PaperFidelity.Separates
        (FriedmannDensityAt 1 (-1) 0 3 ∧ HasDerivAt contractingScale (-1) 0)
        (PastTrappedRoundSphereAt contractingScale 0 2 0)
  | .zeroDensityExpansionNotPastTrappedSphere =>
      PaperFidelity.Separates
        (FriedmannDensityAt 1 1 (-1) 0 ∧ HasDerivAt expandingScale 1 0)
        (PastTrappedRoundSphereAt expandingScale 0 2 (-1))
  | .printedMarginNotNormalizedPerturbationError =>
      PaperFidelity.Separates
        ((perturbedReadout mismatchedNormalizationOffset).RegularGeometryAt .past ∧
          UniformAreaErrorAt mismatchedNormalizationOffset (3 / 4) ∧
          3 / 4 < printedConvergence 1 1 2 0 true)
        ((perturbedReadout mismatchedNormalizationOffset).NonvacuousOrientedTrappingAt .past)
  | .strictTrappingNotHomogeneousConvergence =>
      PaperFidelity.Separates
        ((perturbedReadout latitudeOffset).NonvacuousOrientedTrappingAt .past)
        (∀ first second : RoundPoint, (perturbedReadout latitudeOffset).convergenceAt first true =
          (perturbedReadout latitudeOffset).convergenceAt second true)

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
  | printedConvergenceNotNormalizedScreen =>
      have witness := ScreenNormalization.an_actual_past_trapped_sphere_separates_the_two_normalizations
      refine ⟨⟨witness.1, witness.2.1⟩, ?_⟩
      intro identified
      rw [witness.2.1, witness.2.2.2] at identified
      norm_num at identified
  | nonnegativeConvergenceNotStrictMargin =>
      exact the_marginal_flat_sphere_has_zero_outward_convergence
  | onePointControlNotWholeSurfaceTrapping =>
      have witness := controlling_one_surface_point_does_not_control_the_whole_sphere
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | pastIncompletenessNotFutureIncompleteness =>
      exact past_incompleteness_does_not_establish_future_incompleteness
  | flatMetricNotNegativeCurvature =>
      exact flat_robertson_walker_metric_does_not_have_negative_curvature
  | closedMetricFormulaNotFlatOrOpenProvedScope =>
      exact closed_metric_is_defined_but_outside_hawkings_proved_curvature_scope
  | negativeCurvatureNotNoncompactQuotient =>
      exact negative_curvature_does_not_make_the_original_quotient_noncompact
  | boundedQuotientNotBoundedCover =>
      exact bounded_quotient_does_not_make_the_covering_orbit_bounded
  | zeroDeckTranslationNotNoncompactCover =>
      exact zero_deck_translation_does_not_generate_noncompact_cover
  | coveringObstructionNotQuotientObstruction =>
      exact covering_obstruction_without_descent_does_not_obstruct_the_quotient
  | positiveDensityNotPastTrappedSmallSphere =>
      exact ⟨⟨by norm_num [FriedmannDensityAt], by norm_num⟩, the_small_flat_sphere_is_not_past_trapped⟩
  | oneNullConvergenceNotPastTrappedSphere =>
      refine ⟨⟨the_readout_has_regular_past_normal_area_geometry expandingScale 0 1 (1 / 2) 0
        expanding_scale_has_its_actual_derivative (by norm_num [expandingScale]) (by norm_num), ?_⟩, ?_⟩
      · intro point
        have value := the_printed_scalar_is_twice_the_shared_computed_convergence
          expandingScale 0 1 (1 / 2) 0 expanding_scale_has_its_actual_derivative
            (by norm_num [expandingScale]) (by norm_num) point false
        norm_num [printedConvergence, radialFactor, branchSign, expandingScale] at value
        linarith
      · intro trapped
        exact the_small_flat_sphere_is_not_past_trapped
          ((shared_round_trapping_is_the_metric_area_condition expandingScale 0 1 (1 / 2) 0
            expanding_scale_has_its_actual_derivative (by norm_num [expandingScale]) (by norm_num)
              (by simpa only [radialFactor, zero_mul, sub_zero] using (zero_lt_one : (0 : Real) < 1))).mp trapped)
  | nonstrictMarginNotStrictPerturbedTrapping =>
      have witness := a_nonstrict_half_unit_budget_allows_a_marginal_target
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | nonstrictPerturbationBoundNotSourceMargin =>
      exact nonstrict_perturbation_bound_does_not_supply_source_margin
  | oneNullFamilyControlNotTwoFamilyTrapping =>
      have witness := controlling_only_the_inward_normal_does_not_preserve_trapping
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | positiveDensityNotUniformMatterFlowBound =>
      exact positive_density_lower_bound_does_not_bound_matter_flow_tilt
  | causalCoverNotNoncompactMatterSurface =>
      exact no_closed_timelike_lines_do_not_make_matter_surface_noncompact
  | noncompactMatterSurfaceNotCauchyComplete =>
      exact noncompact_matter_surface_does_not_imply_cauchy_completeness
  | pastIncompletenessNotCurvatureDivergence =>
      exact past_incompleteness_does_not_establish_curvature_divergence
  | hyperbolicMetricNotClosedPositiveCurvature =>
      exact hyperbolic_source_formula_does_not_include_closed_positive_curvature
  | friedmannDensityNotExpandingBranch =>
      have witness := the_friedmann_density_relation_does_not_select_the_expanding_branch
      exact ⟨⟨witness.2.1, contracting_scale_has_its_actual_derivative⟩, witness.2.2.2⟩
  | zeroDensityExpansionNotPastTrappedSphere =>
      have witness := zero_density_expansion_does_not_supply_any_past_trapped_sphere 2 (by norm_num)
      exact ⟨⟨witness.1, expanding_scale_has_its_actual_derivative⟩, witness.2⟩
  | printedMarginNotNormalizedPerturbationError =>
      have witness := a_printed_margin_cannot_bound_an_unscaled_screen_error
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1⟩, witness.2.2.2⟩
  | strictTrappingNotHomogeneousConvergence =>
      refine ⟨a_nonconstant_area_perturbation_remains_trapped.1, ?_⟩
      intro homogeneous
      have identified := homogeneous (pole true) (pole false)
      have values := the_trapped_perturbation_has_genuinely_different_polar_convergences
      rw [values.1, values.2] at identified
      norm_num at identified

theorem fidelity_certificate
    {T : HawkingTypes}
    (context : SemanticContext T)
    (historicalScope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .historicalScope)
    (pastTrappedSurface : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .pastTrappedSurface)
    (homogeneousIncompleteness : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .homogeneousIncompleteness)
    (perturbationRobustness : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .perturbationRobustness)
    (weakerGlobalConditions : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .weakerGlobalConditions)
    (scope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scope)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | historicalScope => exact historicalScope
  | pastTrappedSurface => exact pastTrappedSurface
  | homogeneousIncompleteness => exact homogeneousIncompleteness
  | perturbationRobustness => exact perturbationRobustness
  | weakerGlobalConditions => exact weakerGlobalConditions
  | scope => exact scope

end Fidelity

end PhysicsLogic.Papers.HawkingOpenUniverses1965
