import PhysicsLogic.Papers.Hubble1929.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Hubble's 1929 Nebular Relation

The reviewed ledgers distinguish source observations, the residual-aware
equation of condition, separately reported individual and grouped fits,
the adopted rounded coefficient, independent evidence, a restricted rough
relation, downstream distant-object checks, and possible de Sitter
interpretation.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Hubble1929

open PhysicsLogic.Logic

namespace Fidelity

def proportionalModelDependencySteps : List StepId :=
  [.deriveProportionalModel, .stateObservationalData,
    .supplyProportionalModelSelectionCalculation]

def equationOfConditionDependencySteps : List StepId :=
  [.retainEquationOfConditionFormula, .deriveProportionalModel,
    .stateObservationalData, .supplyProportionalModelSelectionCalculation]

def individualAndGroupedFitDependencySteps : List StepId :=
  [.deriveIndividualAndGroupedFit, .deriveProportionalModel,
    .stateObservationalData, .supplyProportionalModelSelectionCalculation,
    .supplyIndividualAndGroupedFitCalculation]

def reportedFitBandCompatibilityDependencySteps : List StepId :=
  [.deriveReportedFitBandCompatibility, .deriveIndividualAndGroupedFit,
    .deriveProportionalModel, .stateObservationalData,
    .supplyProportionalModelSelectionCalculation,
    .supplyIndividualAndGroupedFitCalculation]

def adoptedProportionalFitDependencySteps : List StepId :=
  [.deriveProportionalFit, .deriveIndividualAndGroupedFit,
    .deriveProportionalModel, .stateObservationalData,
    .supplyProportionalModelSelectionCalculation,
    .supplyIndividualAndGroupedFitCalculation,
    .deriveReportedFitBandCompatibility,
    .supplyAdoptedCoefficientCalculation]

def independentValidationDependencySteps : List StepId :=
  [.deriveIndependentValidation, .deriveProportionalFit,
    .deriveIndividualAndGroupedFit, .deriveProportionalModel,
    .stateObservationalData, .supplyProportionalModelSelectionCalculation,
    .supplyIndividualAndGroupedFitCalculation,
    .deriveReportedFitBandCompatibility,
    .supplyAdoptedCoefficientCalculation, .calculateIndependentValidation]

def openCoefficientUncertaintyScopeDependencySteps : List StepId :=
  [.deriveOpenCoefficientUncertaintyScope, .deriveIndependentValidation,
    .deriveProportionalFit, .deriveIndividualAndGroupedFit,
    .deriveProportionalModel, .stateObservationalData,
    .supplyProportionalModelSelectionCalculation,
    .supplyIndividualAndGroupedFitCalculation,
    .deriveReportedFitBandCompatibility,
    .supplyAdoptedCoefficientCalculation, .calculateIndependentValidation]

def qualifiedRoughRelationDependencySteps : List StepId :=
  [.deriveQualifiedConclusion, .deriveIndependentValidation,
    .deriveProportionalFit, .deriveIndividualAndGroupedFit,
    .deriveProportionalModel, .stateObservationalData,
    .supplyProportionalModelSelectionCalculation,
    .supplyIndividualAndGroupedFitCalculation,
    .deriveReportedFitBandCompatibility,
    .supplyAdoptedCoefficientCalculation, .calculateIndependentValidation,
    .assessQualifiedConclusion]

def downstreamDistantObjectConsistencyDependencySteps : List StepId :=
  [.deriveDistantObjectConsistency, .deriveQualifiedConclusion,
    .deriveIndependentValidation, .deriveProportionalFit,
    .deriveIndividualAndGroupedFit, .deriveProportionalModel,
    .stateObservationalData, .supplyProportionalModelSelectionCalculation,
    .supplyIndividualAndGroupedFitCalculation,
    .deriveReportedFitBandCompatibility,
    .supplyAdoptedCoefficientCalculation, .calculateIndependentValidation,
    .assessQualifiedConclusion, .calculateDistantObjectConsistency]

def tentativeCosmologicalInterpretationDependencySteps : List StepId :=
  [.retainInterpretationScope, .deriveQualifiedConclusion,
    .deriveIndependentValidation, .deriveProportionalFit,
    .deriveIndividualAndGroupedFit, .deriveProportionalModel,
    .stateObservationalData, .supplyProportionalModelSelectionCalculation,
    .supplyIndividualAndGroupedFitCalculation,
    .deriveReportedFitBandCompatibility,
    .supplyAdoptedCoefficientCalculation, .calculateIndependentValidation,
    .assessQualifiedConclusion, .stateInterpretationScope]

def completeScopedObservationalPaperDependencySteps : List StepId :=
  [.assembleCompleteResult, .stateObservationalData,
    .deriveProportionalFit, .deriveIndividualAndGroupedFit,
    .deriveProportionalModel,
    .supplyProportionalModelSelectionCalculation,
    .supplyIndividualAndGroupedFitCalculation,
    .deriveReportedFitBandCompatibility,
    .supplyAdoptedCoefficientCalculation, .deriveIndependentValidation,
    .calculateIndependentValidation, .deriveOpenCoefficientUncertaintyScope,
    .deriveQualifiedConclusion,
    .assessQualifiedConclusion, .deriveDistantObjectConsistency,
    .calculateDistantObjectConsistency, .retainInterpretationScope,
    .stateInterpretationScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .proportionalModelResult,
     expectedSteps := proportionalModelDependencySteps },
   { claim := .equationFormula,
     expectedSteps := equationOfConditionDependencySteps },
   { claim := .individualAndGroupedFitResult,
     expectedSteps := individualAndGroupedFitDependencySteps },
   { claim := .reportedFitBandCompatibility,
     expectedSteps := reportedFitBandCompatibilityDependencySteps },
   { claim := .fitResult,
     expectedSteps := adoptedProportionalFitDependencySteps },
   { claim := .validationResult,
     expectedSteps := independentValidationDependencySteps },
   { claim := .coefficientUncertaintyScope,
     expectedSteps := openCoefficientUncertaintyScopeDependencySteps },
   { claim := .qualifiedConclusion,
     expectedSteps := qualifiedRoughRelationDependencySteps },
   { claim := .distantCheckResult,
     expectedSteps := downstreamDistantObjectConsistencyDependencySteps },
   { claim := .qualifiedInterpretation,
     expectedSteps := tentativeCosmologicalInterpretationDependencySteps },
   { claim := .completeResult,
     expectedSteps := completeScopedObservationalPaperDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .proportionalModelResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .equationFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .individualAndGroupedFitResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .reportedFitBandCompatibility,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .fitResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .validationResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .coefficientUncertaintyScope,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .qualifiedConclusion,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple,
         .controlledApproximation] },
   { claim := .distantCheckResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple,
         .controlledApproximation] },
   { claim := .qualifiedInterpretation,
     expectedStatuses :=
       [.authorExpectation, .paperDerivation, .physicalPrinciple,
         .controlledApproximation] },
   { claim := .completeResult,
     expectedStatuses :=
       [.logicalRule, .physicalPrinciple, .paperDerivation,
         .controlledApproximation, .authorExpectation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .observationalData, expectedRoutes := [] },
   { route := .proportionalFit,
     expectedRoutes := [.observationalData] },
   { route := .independentValidation,
     expectedRoutes := [.proportionalFit] },
   { route := .qualifiedConclusion,
     expectedRoutes := [.independentValidation] },
   { route := .distantObjectConsistency,
     expectedRoutes := [.qualifiedConclusion] },
   { route := .cosmologicalInterpretation,
     expectedRoutes := [.qualifiedConclusion] },
   { route := .completeScopedResult,
     expectedRoutes := [.observationalData, .proportionalFit,
       .independentValidation, .qualifiedConclusion,
       .distantObjectConsistency, .cosmologicalInterpretation] }]

inductive BoundaryId where
  | namedWeightedModelNotResidualAwareEquation
  | reportedCentralCoefficientNotReportedUncertainty
  | assignedObservationsNotFittedRelation
  | distanceWeightedModelNotTwoReportedFits
  | twoReportedFitsNotAdoptedRoundedCoefficient
  | overlappingReportedBandsNotUniqueCoefficient
  | radialFitNotAbsoluteDistanceCalibration
  | roughRestrictedRelationNotExactUniversalLaw
  | possibleDeSitterEffectNotEstablishedExplanation
  | independentConsistencyNotEliminatedUncertainty
  | downstreamDistantConsistencyNotRoughRelation
  | individualResidualsNotGroupedPeculiarMotion
  | virgoInfluenceNotFourObjectScope
  | twoMegaparsecVirgoSubsetNotMostDistantParentMembers
  | additionalMeanCheckNotLowVelocityExclusion
  | smallUnsignedVelocityNotDominantPeculiarMotion
  | negativeTabulatedVelocityNotNonzeroPeculiarMotion
  | correctedSmallnessNotExcessPeculiarMotion
  | subtractSolarReflexNotAddSolarReflex
  | sameDistanceCoefficientNotSameSolarCorrectedResidual
  | groupedCartesianReportNotExactPolarSpeed
  | individualCartesianReportNotExactPolarSpeed
  | observedOnlyShiftNotConsistentObserverChange
deriving DecidableEq, Repr

open NebularRelationFramework.Countermodels

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedWeightedModelNotResidualAwareEquation =>
      PaperFidelity.Separates
        (hasNamedDistanceWeightedSolarMotionModel
          wrongNamedDistanceWeightedSolarMotionModel)
        (retainsResidualAwareEquationOfCondition
          wrongNamedDistanceWeightedSolarMotionModel)
  | .reportedCentralCoefficientNotReportedUncertainty =>
      PaperFidelity.Separates
        (∃ (centralValue : Real) (uncertainty : Option Real),
          centralValue = 465 ∧ uncertainty ≠ some 50)
        (∀ (centralValue : Real) (uncertainty : Option Real),
          centralValue = 465 → uncertainty = some 50)
  | .assignedObservationsNotFittedRelation =>
      PaperFidelity.Separates
        (HasAssignedDistancesAndVelocities assignedButUnfittedEvidenceReadout)
        (HasReportedProportionalFit assignedButUnfittedEvidenceReadout)
  | .distanceWeightedModelNotTwoReportedFits =>
      PaperFidelity.Separates
        (HasDistanceWeightedModel assignedButUnfittedEvidenceReadout)
        (HasTwoReportedSolutions assignedButUnfittedEvidenceReadout)
  | .twoReportedFitsNotAdoptedRoundedCoefficient =>
      PaperFidelity.Separates
        (HasTwoReportedSolutions reportedButUnadoptedEvidenceReadout)
        (HasAdoptedRoundCalibration reportedButUnadoptedEvidenceReadout)
  | .overlappingReportedBandsNotUniqueCoefficient =>
      PaperFidelity.Separates
        (HasOverlappingQuotedProbableErrorBands
          reportedButUnadoptedEvidenceReadout)
        (HasUniquelySelectedCompatibleCoefficient
          reportedButUnadoptedEvidenceReadout)
  | .radialFitNotAbsoluteDistanceCalibration =>
      let data := DistanceScaleCalibration.Countermodels.control
      PaperFidelity.Separates
        (data.PhysicalFitOn Set.univ 100 ∧ (data.rescaleDistance 2).PhysicalFitOn Set.univ 100 ∧
          (∀ object, (data.rescaleDistance 2).radialReadout object = data.radialReadout object) ∧
          (data.radialReadout 0).peculiar = 100 ∧ (data.radialReadout 1).peculiar = -50)
        ((data.rescaleDistance 2).coefficient = data.coefficient)
  | .roughRestrictedRelationNotExactUniversalLaw =>
      PaperFidelity.Separates
        (HasRoughRestrictedRelation reportedButUnadoptedEvidenceReadout)
        (HasExactUniversalLaw reportedButUnadoptedEvidenceReadout)
  | .possibleDeSitterEffectNotEstablishedExplanation =>
      PaperFidelity.Separates
        (HasPossibleDeSitterEffect reportedButUnadoptedEvidenceReadout)
        (HasEstablishedDeSitterExplanation
          reportedButUnadoptedEvidenceReadout)
  | .independentConsistencyNotEliminatedUncertainty =>
      PaperFidelity.Separates
        (HasIndependentConsistencyChecks reportedButUnadoptedEvidenceReadout)
        (HasEliminatedFitUncertainty reportedButUnadoptedEvidenceReadout)
  | .downstreamDistantConsistencyNotRoughRelation =>
      PaperFidelity.Separates
        (HasDistantObjectConsistency assignedButUnfittedEvidenceReadout)
        (HasRoughRestrictedRelation assignedButUnfittedEvidenceReadout)
  | .individualResidualsNotGroupedPeculiarMotion =>
      PaperFidelity.Separates
        (HasIndividualPeculiarMotion assignedButUnfittedEvidenceReadout)
        (HasGroupedPeculiarMotion assignedButUnfittedEvidenceReadout)
  | .virgoInfluenceNotFourObjectScope =>
      PaperFidelity.Separates
        (HasVirgoInfluence assignedButUnfittedEvidenceReadout)
        (HasFourObjectMostDistantScope assignedButUnfittedEvidenceReadout)
  | .twoMegaparsecVirgoSubsetNotMostDistantParentMembers =>
      PaperFidelity.Separates
        (ReducedVirgoClusterDistanceReadout.HasInhabitedVirgoSubsetAt
          correctlyAssignedVirgoSubsetWithMoreDistantParent)
        (ReducedVirgoClusterDistanceReadout.HasFarthestVirgoAssignmentAt
          correctlyAssignedVirgoSubsetWithMoreDistantParent)
  | .additionalMeanCheckNotLowVelocityExclusion =>
      PaperFidelity.Separates
        (HasTwentyTwoObjectMeanCheck assignedButUnfittedEvidenceReadout)
        (HasLowVelocityExclusionScope assignedButUnfittedEvidenceReadout)
  | .smallUnsignedVelocityNotDominantPeculiarMotion =>
      PaperFidelity.Separates
        (ReducedLowVelocityDistanceEffectReadout.HasSmallObservedVelocityAt
          positiveLowVelocityWithoutDominantPeculiarMotion)
        (ReducedLowVelocityDistanceEffectReadout.HasDominantPeculiarMotionAt
          positiveLowVelocityWithoutDominantPeculiarMotion)
  | .negativeTabulatedVelocityNotNonzeroPeculiarMotion =>
      PaperFidelity.Separates
        (negativeVelocityWithZeroPeculiarMotion.HasSmallObservedVelocityAt ∧
          negativeVelocityWithZeroPeculiarMotion.observedVelocityKilometersPerSecond = -25 ∧
          negativeVelocityWithZeroPeculiarMotion.solarReflexKilometersPerSecond = -65)
        (negativeVelocityWithZeroPeculiarMotion.velocityReadout.peculiar ≠ 0)
  | .correctedSmallnessNotExcessPeculiarMotion =>
      PaperFidelity.Separates
        (ngc404RelativeDistanceDiagnostic.RelativeSmallnessAt (1 / 10))
        (ngc404RelativeDistanceDiagnostic.distanceEffect < |ngc404RelativeDistanceDiagnostic.peculiar|)
  | .subtractSolarReflexNotAddSolarReflex =>
      PaperFidelity.Separates
        (ngc278TableTwoReadout.corrected / 500 = 38 / 25 ∧ ngc278TableTwoReadout.EquationOfConditionAt 0)
        ((ngc278TableTwoReadout.observed + ngc278TableTwoReadout.solarReflex) / 500 = 38 / 25)
  | .sameDistanceCoefficientNotSameSolarCorrectedResidual =>
      PaperFidelity.Separates
        (individualReflexDiagnostic.observed = groupedReflexDiagnostic.observed ∧
          individualReflexDiagnostic.distanceEffect = groupedReflexDiagnostic.distanceEffect)
        (individualReflexDiagnostic.peculiar = groupedReflexDiagnostic.peculiar)
  | .groupedCartesianReportNotExactPolarSpeed =>
      PaperFidelity.Separates
        (groupedSolarReflexReport.x = 3 ∧ groupedSolarReflexReport.y = 230 ∧
          groupedSolarReflexReport.z = -133 ∧ groupedSolarApexReport.speedKilometersPerSecond = 247)
        (ExactCartesianPolarSpeedAgreementAt groupedSolarReflexReport groupedSolarApexReport)
  | .individualCartesianReportNotExactPolarSpeed =>
      PaperFidelity.Separates
        (individualSolarReflexReport.x = -65 ∧ individualSolarReflexReport.y = 226 ∧
          individualSolarReflexReport.z = -195 ∧ individualSolarApexReport.speedKilometersPerSecond = 306)
        (ExactCartesianPolarSpeedAgreementAt individualSolarReflexReport individualSolarApexReport)
  | .observedOnlyShiftNotConsistentObserverChange =>
      PaperFidelity.Separates
        (shiftedObservedVelocityOnly.observed = (ngc404RelativeDistanceDiagnostic.changeObserver 10).observed ∧
          shiftedObservedVelocityOnly.distanceEffect = ngc404RelativeDistanceDiagnostic.distanceEffect)
        (shiftedObservedVelocityOnly.peculiar = (ngc404RelativeDistanceDiagnostic.changeObserver 10).peculiar)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedWeightedModelNotResidualAwareEquation =>
      exact named_distance_weighted_model_does_not_supply_residual_aware_equation_of_condition
  | reportedCentralCoefficientNotReportedUncertainty =>
      obtain ⟨central, uncertainty, centralValue, notUncertainty⟩ :=
        central_coefficient_value_does_not_supply_reported_uncertainty
      exact
        ⟨⟨central, uncertainty, centralValue, notUncertainty⟩,
          fun allUncertainties =>
            notUncertainty (allUncertainties central uncertainty centralValue)⟩
  | assignedObservationsNotFittedRelation =>
      exact assigning_distances_and_velocities_does_not_fit_a_relation
  | distanceWeightedModelNotTwoReportedFits =>
      exact distance_weighted_model_does_not_supply_two_reported_solutions
  | twoReportedFitsNotAdoptedRoundedCoefficient =>
      exact two_reported_solutions_do_not_supply_adopted_round_calibration
  | overlappingReportedBandsNotUniqueCoefficient =>
      exact
        overlapping_reported_probable_error_bands_do_not_select_a_unique_coefficient
  | radialFitNotAbsoluteDistanceCalibration =>
      obtain ⟨fit, rescaledFit, sameReadouts, _coefficient, different, _distance⟩ :=
        DistanceScaleCalibration.Countermodels.identical_fitted_velocities_and_residuals_do_not_fix_the_distance_scale_or_coefficient
      obtain ⟨_physical, firstResidual, secondResidual⟩ :=
        DistanceScaleCalibration.Countermodels.the_control_has_two_positive_distances_and_nonzero_fit_residuals
      exact ⟨⟨fit, rescaledFit, sameReadouts, firstResidual, secondResidual⟩, different⟩
  | roughRestrictedRelationNotExactUniversalLaw =>
      exact a_rough_restricted_relation_is_not_an_exact_universal_law
  | possibleDeSitterEffectNotEstablishedExplanation =>
      exact a_possible_de_sitter_effect_is_not_an_established_explanation
  | independentConsistencyNotEliminatedUncertainty =>
      exact independent_consistency_checks_do_not_eliminate_uncertainty
  | downstreamDistantConsistencyNotRoughRelation =>
      exact distant_object_consistency_does_not_establish_rough_relation
  | individualResidualsNotGroupedPeculiarMotion =>
      exact individual_residuals_do_not_supply_grouped_peculiar_motion
  | virgoInfluenceNotFourObjectScope =>
      exact uncounted_virgo_influence_does_not_supply_four_object_scope
  | twoMegaparsecVirgoSubsetNotMostDistantParentMembers =>
      exact
        two_megaparsec_virgo_subset_does_not_imply_farthest_parent_members
  | additionalMeanCheckNotLowVelocityExclusion =>
      exact twenty_two_object_mean_check_does_not_supply_low_velocity_exclusion_scope
  | smallUnsignedVelocityNotDominantPeculiarMotion =>
      exact small_unsigned_velocity_does_not_supply_dominant_peculiar_motion
  | negativeTabulatedVelocityNotNonzeroPeculiarMotion =>
      exact negative_tabulated_velocity_does_not_force_a_nonzero_peculiar_motion
  | correctedSmallnessNotExcessPeculiarMotion =>
      exact corrected_relative_smallness_does_not_make_peculiar_motion_exceed_the_distance_effect
  | subtractSolarReflexNotAddSolarReflex =>
      exact table_two_velocity_distance_uses_subtraction_of_the_solar_reflex
  | sameDistanceCoefficientNotSameSolarCorrectedResidual =>
      exact one_distance_coefficient_does_not_identify_two_solar_corrected_residuals
  | groupedCartesianReportNotExactPolarSpeed =>
      exact the_grouped_cartesian_and_polar_reports_are_not_jointly_exact
  | individualCartesianReportNotExactPolarSpeed =>
      exact the_individual_cartesian_and_polar_reports_are_not_jointly_exact
  | observedOnlyShiftNotConsistentObserverChange =>
      exact changing_only_observed_velocity_does_not_preserve_the_peculiar_motion

theorem fidelity_certificate
    {T : Hubble1929Types}
    (context : SemanticContext T)
    (observations : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .observationalData)
    (fit : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .proportionalFit)
    (validation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .independentValidation)
    (conclusion : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedConclusion)
    (distantCheck : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .distantObjectConsistency)
    (interpretation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .cosmologicalInterpretation)
    (complete : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | observationalData => exact observations
  | proportionalFit => exact fit
  | independentValidation => exact validation
  | qualifiedConclusion => exact conclusion
  | distantObjectConsistency => exact distantCheck
  | cosmologicalInterpretation => exact interpretation
  | completeScopedResult => exact complete

end Fidelity

end PhysicsLogic.Papers.Hubble1929
