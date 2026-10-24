import PhysicsLogic.Papers.Zeh1970.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Zeh1970

All original source claims preserve printed linear-measurement formulas, diagonal reduced density matrices without selected outcomes, environmental branch decoupling without deletion, globally pure states without dynamically produced mixtures, branch-relative records, and unresolved fundamental collapse.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Zeh1970

open PhysicsLogic.Logic

namespace Fidelity

open MeasurementFramework.Countermodels
open PhysicsLogic.Framework.FiniteQuantumState

def linearResultDependencySteps : List StepId :=
  [.derivePointerSuperposition, .stateLinearSetup, .supplyLinearCalculation]

def densitySetupDependencySteps : List StepId :=
  [.stateDensitySetup, .derivePointerSuperposition, .stateLinearSetup,
   .supplyLinearCalculation]

def densityResultDependencySteps : List StepId :=
  [.rejectDensityOutcomeInference, .stateDensitySetup, .derivePointerSuperposition,
   .stateLinearSetup, .supplyLinearCalculation, .supplyDensityCalculation]

def correlationResultDependencySteps : List StepId :=
  [.deriveUniversalCorrelation, .stateCorrelationSetup, .supplyCorrelationCalculation]

def decouplingSetupDependencySteps : List StepId :=
  [.stateDecouplingSetup, .derivePointerSuperposition, .stateLinearSetup,
   .supplyLinearCalculation, .deriveUniversalCorrelation, .stateCorrelationSetup,
   .supplyCorrelationCalculation]

def decouplingResultDependencySteps : List StepId :=
  [.deriveOperationalSuppression, .stateDecouplingSetup, .derivePointerSuperposition,
   .stateLinearSetup, .supplyLinearCalculation, .deriveUniversalCorrelation,
   .stateCorrelationSetup, .supplyCorrelationCalculation, .supplyDecouplingCalculation]

def relativeSetupDependencySteps : List StepId :=
  [.stateRelativeSetup, .deriveOperationalSuppression, .stateDecouplingSetup,
   .derivePointerSuperposition, .stateLinearSetup, .supplyLinearCalculation,
   .deriveUniversalCorrelation, .stateCorrelationSetup, .supplyCorrelationCalculation,
   .supplyDecouplingCalculation]

def relativeResultDependencySteps : List StepId :=
  [.deriveRelativeRecords, .stateRelativeSetup, .deriveOperationalSuppression,
   .stateDecouplingSetup, .derivePointerSuperposition, .stateLinearSetup,
   .supplyLinearCalculation, .deriveUniversalCorrelation, .stateCorrelationSetup,
   .supplyCorrelationCalculation, .supplyDecouplingCalculation, .supplyRelativeCalculation]

def eprSetupDependencySteps : List StepId :=
  [.stateEprSetup, .deriveOperationalSuppression, .stateDecouplingSetup,
   .derivePointerSuperposition, .stateLinearSetup, .supplyLinearCalculation,
   .deriveUniversalCorrelation, .stateCorrelationSetup, .supplyCorrelationCalculation,
   .supplyDecouplingCalculation]

def eprResultDependencySteps : List StepId :=
  [.deriveBranchRelativeEpr, .stateEprSetup, .deriveOperationalSuppression,
   .stateDecouplingSetup, .derivePointerSuperposition, .stateLinearSetup,
   .supplyLinearCalculation, .deriveUniversalCorrelation, .stateCorrelationSetup,
   .supplyCorrelationCalculation, .supplyDecouplingCalculation, .supplyEprCalculation]

def superselectionSetupDependencySteps : List StepId :=
  [.stateSuperselectionSetup, .deriveOperationalSuppression, .stateDecouplingSetup,
   .derivePointerSuperposition, .stateLinearSetup, .supplyLinearCalculation,
   .deriveUniversalCorrelation, .stateCorrelationSetup, .supplyCorrelationCalculation,
   .supplyDecouplingCalculation]

def superselectionResultDependencySteps : List StepId :=
  [.deriveEnvironmentalSuperselection, .stateSuperselectionSetup,
   .deriveOperationalSuppression, .stateDecouplingSetup, .derivePointerSuperposition,
   .stateLinearSetup, .supplyLinearCalculation, .deriveUniversalCorrelation,
   .stateCorrelationSetup, .supplyCorrelationCalculation, .supplyDecouplingCalculation,
   .supplySuperselectionCalculation]

def scopeAssessmentDependencySteps : List StepId :=
  [.stateScopeAssessment, .rejectDensityOutcomeInference, .stateDensitySetup,
   .derivePointerSuperposition, .stateLinearSetup, .supplyLinearCalculation,
   .supplyDensityCalculation, .deriveRelativeRecords, .stateRelativeSetup,
   .deriveOperationalSuppression, .stateDecouplingSetup, .deriveUniversalCorrelation,
   .stateCorrelationSetup, .supplyCorrelationCalculation, .supplyDecouplingCalculation,
   .supplyRelativeCalculation]

def scopeResultDependencySteps : List StepId :=
  [.retainQualifiedScope, .stateScopeAssessment, .rejectDensityOutcomeInference,
   .stateDensitySetup, .derivePointerSuperposition, .stateLinearSetup,
   .supplyLinearCalculation, .supplyDensityCalculation, .deriveRelativeRecords,
   .stateRelativeSetup, .deriveOperationalSuppression, .stateDecouplingSetup,
   .deriveUniversalCorrelation, .stateCorrelationSetup, .supplyCorrelationCalculation,
   .supplyDecouplingCalculation, .supplyRelativeCalculation]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .linearSetup, expectedSteps := [.stateLinearSetup] },
   { claim := .linearCalculation, expectedSteps := [.supplyLinearCalculation] },
   { claim := .linearResult, expectedSteps := linearResultDependencySteps },
   { claim := .densitySetup, expectedSteps := densitySetupDependencySteps },
   { claim := .densityCalculation, expectedSteps := [.supplyDensityCalculation] },
   { claim := .densityResult, expectedSteps := densityResultDependencySteps },
   { claim := .correlationSetup, expectedSteps := [.stateCorrelationSetup] },
   { claim := .correlationCalculation, expectedSteps := [.supplyCorrelationCalculation] },
   { claim := .correlationResult, expectedSteps := correlationResultDependencySteps },
   { claim := .decouplingSetup, expectedSteps := decouplingSetupDependencySteps },
   { claim := .decouplingCalculation, expectedSteps := [.supplyDecouplingCalculation] },
   { claim := .decouplingResult, expectedSteps := decouplingResultDependencySteps },
   { claim := .relativeSetup, expectedSteps := relativeSetupDependencySteps },
   { claim := .relativeCalculation, expectedSteps := [.supplyRelativeCalculation] },
   { claim := .relativeResult, expectedSteps := relativeResultDependencySteps },
   { claim := .eprSetup, expectedSteps := eprSetupDependencySteps },
   { claim := .eprCalculation, expectedSteps := [.supplyEprCalculation] },
   { claim := .eprResult, expectedSteps := eprResultDependencySteps },
   { claim := .superselectionSetup, expectedSteps := superselectionSetupDependencySteps },
   { claim := .superselectionCalculation, expectedSteps := [.supplySuperselectionCalculation] },
   { claim := .superselectionResult, expectedSteps := superselectionResultDependencySteps },
   { claim := .scopeAssessment, expectedSteps := scopeAssessmentDependencySteps },
   { claim := .scopeResult, expectedSteps := scopeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .linearSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .linearCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .linearResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation] },
   { claim := .densitySetup,
     expectedStatuses := [.physicalPrinciple, .logicalRule, .paperDerivation] },
   { claim := .densityCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .densityResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation] },
   { claim := .correlationSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .correlationCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .correlationResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation] },
   { claim := .decouplingSetup,
     expectedStatuses := [.physicalPrinciple, .logicalRule, .paperDerivation] },
   { claim := .decouplingCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .decouplingResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation] },
   { claim := .relativeSetup,
     expectedStatuses := [.physicalPrinciple, .logicalRule, .paperDerivation] },
   { claim := .relativeCalculation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .relativeResult,
     expectedStatuses := [.interpretiveInference, .physicalPrinciple, .logicalRule, .paperDerivation] },
   { claim := .eprSetup,
     expectedStatuses := [.physicalPrinciple, .logicalRule, .paperDerivation] },
   { claim := .eprCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .eprResult,
     expectedStatuses := [.interpretiveInference, .physicalPrinciple, .logicalRule, .paperDerivation] },
   { claim := .superselectionSetup,
     expectedStatuses := [.physicalPrinciple, .logicalRule, .paperDerivation] },
   { claim := .superselectionCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .superselectionResult,
     expectedStatuses := [.interpretiveInference, .physicalPrinciple, .logicalRule, .paperDerivation] },
   { claim := .scopeAssessment,
     expectedStatuses := [.interpretiveInference, .logicalRule, .physicalPrinciple, .paperDerivation] },
   { claim := .scopeResult,
     expectedStatuses := [.interpretiveInference, .logicalRule, .physicalPrinciple, .paperDerivation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .linearMeasurement, expectedRoutes := [] },
   { route := .densityMatrixCritique, expectedRoutes := [.linearMeasurement] },
   { route := .universalCorrelation, expectedRoutes := [] },
   { route := .branchDecoupling, expectedRoutes := [.linearMeasurement, .universalCorrelation] },
   { route := .relativeRecords, expectedRoutes := [.branchDecoupling] },
   { route := .eprApplication, expectedRoutes := [.branchDecoupling] },
   { route := .environmentalSuperselection, expectedRoutes := [.branchDecoupling] },
   { route := .scope, expectedRoutes := [.densityMatrixCritique, .relativeRecords] }]

inductive BoundaryId where
  | namedLinearMeasurementNotPrintedFormula
  | diagonalDensityMatrixNotSelectedOutcome
  | dynamicalDecouplingNotBranchDeletion
  | suppressedCoherenceNotDynamicalMixture
  | suppressedCoherenceNotActualizedBranch
  | branchRelativeDefinitenessNotFundamentalCollapse
  | sameMixedDensityNotSamePreparation
  | halfIdentityNotSelectedOutcome
  | equalDensityNotDistinctAxes
  | diagonalDensityNotOriginalXProjectors
  | bornTraceNotActualOutcome
  | bornTraceNotDerivedMeasurementPostulate
  | tinyAbsoluteCouplingNotWeakRelativeCoupling
  | strongNearCouplingNotAllDistanceStrong
  | strongMicroscopicCorrelationNotMacroscopicDependence
  | denseSpectrumNotStrongCoupling
  | globalPurityNotReducedPurity
  | reducedMixednessNotExactDiagonality
  | twoPopulatedBranchesNotMixedness
  | unequalRecordVectorsNotMixedness
  | reducedMixtureNotGlobalCollapse
  | operationalDecouplingNotZeroCoupling
  | twoBranchesNotEqualBornWeights
  | slowSugarNotSlowAmmonia
  | missingRecoherenceEstimateNotZeroCoupling
  | eprAnticorrelationNotSuperluminalMessage
  | observedAsymmetryNotGlobalAsymmetry
  | globalInvarianceNotComponentInvariance
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedLinearMeasurementNotPrintedFormula =>
      PaperFidelity.Separates
        twoNamedPointerOutputs.HasNamedLinearMeasurementOutput
        wrongNamedLinearMeasurementReadout.SourceFormulaAt
  | .diagonalDensityMatrixNotSelectedOutcome =>
      PaperFidelity.Separates
        (halfIdentityWithTwoPreparations.HasPointerDiagonalDensityMatrix ∧ halfIdentityWithTwoPreparations.HasDistinctPreparationEnsembles)
        halfIdentityWithTwoPreparations.HasSelectedOutcome
  | .dynamicalDecouplingNotBranchDeletion =>
      PaperFidelity.Separates
        (decoupledPointerBranchesWithoutDeletion.HasDynamicallyAutonomousBranches ∧ decoupledPointerBranchesWithoutDeletion.RetainsFirstBranch ∧ decoupledPointerBranchesWithoutDeletion.RetainsSecondBranch)
        decoupledPointerBranchesWithoutDeletion.HasLiteralCollapse
  | .suppressedCoherenceNotDynamicalMixture =>
      PaperFidelity.Separates
        (zehDecoupledPureBoundaryReadout.HasOperationallySuppressedCoherenceAt ∧ zehDecoupledPureBoundaryReadout.HasDiagonalReducedPointerDescriptionAt ∧ zehDecoupledPureBoundaryReadout.HasGloballyPureSelectedStateAt)
        zehDecoupledPureBoundaryReadout.HasDynamicallyProducedStatisticalMixtureAt
  | .suppressedCoherenceNotActualizedBranch =>
      PaperFidelity.Separates
        (zehDecoupledPureBoundaryReadout.HasOperationallySuppressedCoherenceAt ∧ zehDecoupledPureBoundaryReadout.HasDiagonalReducedPointerDescriptionAt ∧ zehDecoupledPureBoundaryReadout.HasGloballyPureSelectedStateAt)
        zehDecoupledPureBoundaryReadout.HasOneActualizedBranchAt
  | .branchRelativeDefinitenessNotFundamentalCollapse =>
      PaperFidelity.Separates
        twoRelativeRecordsWithoutFundamentalCollapse.HasBranchRelativeDefiniteness
        twoRelativeRecordsWithoutFundamentalCollapse.HasFundamentalCollapse
  | .sameMixedDensityNotSamePreparation =>
      PaperFidelity.Separates
        OriginalSpinEnsembleReadout.originalOrthogonalSpinPreparations.HasSameMaximallyMixedDensity
        (OriginalSpinEnsembleReadout.originalOrthogonalSpinPreparations.positiveXProjector =
          OriginalSpinEnsembleReadout.originalOrthogonalSpinPreparations.positiveYProjector)
  | .halfIdentityNotSelectedOutcome =>
      PaperFidelity.Separates
        OriginalSpinEnsembleReadout.originalOrthogonalSpinPreparations.HasSameMaximallyMixedDensity
        (OriginalSpinEnsembleReadout.originalOrthogonalSpinPreparations.selectedOutcomeCount = 1)
  | .equalDensityNotDistinctAxes =>
      PaperFidelity.Separates
        identicalAxesWithTheSameDensity.HasSameMaximallyMixedDensity
        identicalAxesWithTheSameDensity.HasPhysicallyDistinctPreparations
  | .diagonalDensityNotOriginalXProjectors =>
      PaperFidelity.Separates
        diagonalDensityWithIncorrectXProjector.HasSameMaximallyMixedDensity
        diagonalDensityWithIncorrectXProjector.HasPrintedXSpinPreparation
  | .bornTraceNotActualOutcome =>
      PaperFidelity.Separates
        OriginalSpinEnsembleReadout.originalOrthogonalSpinPreparations.HasEquationEightTraceProbabilities
        (OriginalSpinEnsembleReadout.originalOrthogonalSpinPreparations.selectedOutcomeCount = 1)
  | .bornTraceNotDerivedMeasurementPostulate =>
      PaperFidelity.Separates
        OriginalSpinEnsembleReadout.originalOrthogonalSpinPreparations.HasEquationEightTraceProbabilities
        (0 < OriginalSpinEnsembleReadout.originalOrthogonalSpinPreparations.independentlyDerivedMeasurementPostulateCount)
  | .tinyAbsoluteCouplingNotWeakRelativeCoupling =>
      PaperFidelity.Separates
        (OriginalEnvironmentalScaleReadout.originalDipoleAndRotatorScaleComparison.nearDipoleInteractionValue < 1)
        (OriginalEnvironmentalScaleReadout.originalDipoleAndRotatorScaleComparison.nearInteractionToSpacingRatioValue ≤ 1)
  | .strongNearCouplingNotAllDistanceStrong =>
      PaperFidelity.Separates
        OriginalEnvironmentalScaleReadout.originalDipoleAndRotatorScaleComparison.HasStrongMicroscopicNearCoupling
        (1 < OriginalEnvironmentalScaleReadout.originalDipoleAndRotatorScaleComparison.farInteractionToSpacingRatioValue)
  | .strongMicroscopicCorrelationNotMacroscopicDependence =>
      PaperFidelity.Separates
        OriginalEnvironmentalScaleReadout.originalDipoleAndRotatorScaleComparison.HasStrongMicroscopicNearCoupling
        (OriginalEnvironmentalScaleReadout.originalDipoleAndRotatorScaleComparison.independentMacroscopicObservableCount = 0)
  | .denseSpectrumNotStrongCoupling =>
      PaperFidelity.Separates
        denseRotatorWithWeakNearInteraction.HasPrintedRotatorLevelSpacing
        denseRotatorWithWeakNearInteraction.HasStrongMicroscopicNearCoupling
  | .globalPurityNotReducedPurity =>
      PaperFidelity.Separates
        (OriginalBranchDynamicsReadout.originalRetainedChiralBranchDynamics.globalPurityValue = 1)
        (OriginalBranchDynamicsReadout.originalRetainedChiralBranchDynamics.reducedPurityValue = 1)
  | .reducedMixednessNotExactDiagonality =>
      PaperFidelity.Separates
        (IsPure EnvironmentalBranchState.partiallyOverlappingRecords.globalDensity ∧
          IsDensity EnvironmentalBranchState.partiallyOverlappingRecords.reducedDensity ∧
          EnvironmentalBranchState.purity
            EnvironmentalBranchState.partiallyOverlappingRecords.reducedDensity < 1)
        (EnvironmentalBranchState.partiallyOverlappingRecords.reducedDensity 0 1 = 0)
  | .twoPopulatedBranchesNotMixedness =>
      PaperFidelity.Separates
        (EnvironmentalBranchState.identicalRecords.Normalized ∧
          0 < EnvironmentalBranchState.identicalRecords.weight 0 ∧
          0 < EnvironmentalBranchState.identicalRecords.weight 1)
        (EnvironmentalBranchState.purity EnvironmentalBranchState.identicalRecords.reducedDensity < 1)
  | .unequalRecordVectorsNotMixedness =>
      PaperFidelity.Separates
        (EnvironmentalBranchState.phaseEquivalentRecords.Normalized ∧
          EnvironmentalBranchState.phaseEquivalentRecords.environmentRecord 0 ≠
            EnvironmentalBranchState.phaseEquivalentRecords.environmentRecord 1)
        (EnvironmentalBranchState.purity
          EnvironmentalBranchState.phaseEquivalentRecords.reducedDensity < 1)
  | .reducedMixtureNotGlobalCollapse =>
      PaperFidelity.Separates
        OriginalBranchDynamicsReadout.originalRetainedChiralBranchDynamics.HasGloballyPureButLocallyMixedState
        (0 < OriginalBranchDynamicsReadout.originalRetainedChiralBranchDynamics.collapsedBranchCount)
  | .operationalDecouplingNotZeroCoupling =>
      PaperFidelity.Separates
        OriginalBranchDynamicsReadout.originalRetainedChiralBranchDynamics.HasDecreasingOperationalInterbranchCoupling
        (OriginalBranchDynamicsReadout.originalRetainedChiralBranchDynamics.lateInterbranchCouplingValue = 0)
  | .twoBranchesNotEqualBornWeights =>
      PaperFidelity.Separates
        OriginalBranchDynamicsReadout.originalRetainedChiralBranchDynamics.HasTwoRetainedWeightedBranches
        (OriginalBranchDynamicsReadout.originalRetainedChiralBranchDynamics.firstBranchWeightValue =
          OriginalBranchDynamicsReadout.originalRetainedChiralBranchDynamics.secondBranchWeightValue)
  | .slowSugarNotSlowAmmonia =>
      PaperFidelity.Separates
        (OriginalBranchDynamicsReadout.originalRetainedChiralBranchDynamics.universeAgeValue <
          OriginalBranchDynamicsReadout.originalRetainedChiralBranchDynamics.sugarTunnelingTimeValue)
        (OriginalBranchDynamicsReadout.originalRetainedChiralBranchDynamics.universeAgeValue <
          OriginalBranchDynamicsReadout.originalRetainedChiralBranchDynamics.ammoniaTunnelingTimeValue)
  | .missingRecoherenceEstimateNotZeroCoupling =>
      PaperFidelity.Separates
        (OriginalBranchDynamicsReadout.originalRetainedChiralBranchDynamics.inverseBranchingEstimateCount = 0)
        (OriginalBranchDynamicsReadout.originalRetainedChiralBranchDynamics.lateInterbranchCouplingValue = 0)
  | .eprAnticorrelationNotSuperluminalMessage =>
      PaperFidelity.Separates
        OriginalEprSymmetryReadout.originalEprBranchesAndInvariantUniversalState.HasTwoAnticorrelatedEprBranches
        (0 < OriginalEprSymmetryReadout.originalEprBranchesAndInvariantUniversalState.superluminalMessageCount)
  | .observedAsymmetryNotGlobalAsymmetry =>
      PaperFidelity.Separates
        OriginalEprSymmetryReadout.originalEprBranchesAndInvariantUniversalState.HasSymmetryBreakingObservedComponent
        (OriginalEprSymmetryReadout.originalEprBranchesAndInvariantUniversalState.globalFirstCoordinate ≠
          OriginalEprSymmetryReadout.originalEprBranchesAndInvariantUniversalState.globalSecondCoordinate)
  | .globalInvarianceNotComponentInvariance =>
      PaperFidelity.Separates
        OriginalEprSymmetryReadout.originalEprBranchesAndInvariantUniversalState.HasSymmetryInvariantGlobalSum
        (OriginalEprSymmetryReadout.originalEprBranchesAndInvariantUniversalState.observedComponentFirstCoordinate =
          OriginalEprSymmetryReadout.originalEprBranchesAndInvariantUniversalState.observedComponentSecondCoordinate)

set_option maxRecDepth 1100000 in
set_option maxHeartbeats 850000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedLinearMeasurementNotPrintedFormula =>
      exact named_linear_measurement_does_not_supply_equations_two_and_three
  | diagonalDensityMatrixNotSelectedOutcome =>
      have witness := diagonal_density_matrix_does_not_select_an_outcome
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | dynamicalDecouplingNotBranchDeletion =>
      have witness := dynamical_decoupling_does_not_delete_either_branch
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1⟩,
        witness.2.2.2⟩
  | suppressedCoherenceNotDynamicalMixture =>
      have witness := zeh_decoupling_realizes_shared_coherence_mixture_and_outcome_boundary
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1⟩,
        witness.2.2.2.1⟩
  | suppressedCoherenceNotActualizedBranch =>
      have witness := zeh_decoupling_realizes_shared_coherence_mixture_and_outcome_boundary
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1⟩,
        witness.2.2.2.2⟩
  | branchRelativeDefinitenessNotFundamentalCollapse =>
      exact branch_relative_definiteness_does_not_supply_fundamental_collapse
  | sameMixedDensityNotSamePreparation =>
      exact the_same_maximally_mixed_density_does_not_identify_x_and_y_preparations
  | halfIdentityNotSelectedOutcome =>
      exact the_original_half_identity_does_not_select_a_pointer_outcome
  | equalDensityNotDistinctAxes =>
      exact equal_mixed_density_does_not_force_distinct_preparation_axes
  | diagonalDensityNotOriginalXProjectors =>
      exact a_diagonal_density_matrix_does_not_supply_the_original_x_spin_projectors
  | bornTraceNotActualOutcome =>
      exact born_trace_probabilities_do_not_actualize_a_selected_outcome
  | bornTraceNotDerivedMeasurementPostulate =>
      exact the_born_trace_formula_does_not_independently_derive_the_measurement_postulate
  | tinyAbsoluteCouplingNotWeakRelativeCoupling =>
      have witness :=
        a_tiny_absolute_dipole_interaction_can_dominate_the_rotator_level_spacing
      exact ⟨witness.1, not_le_of_gt witness.2.2⟩
  | strongNearCouplingNotAllDistanceStrong =>
      exact strong_nearby_environmental_coupling_does_not_extend_to_every_distance
  | strongMicroscopicCorrelationNotMacroscopicDependence =>
      exact strong_microscopic_correlation_does_not_erase_macroscopic_autonomy
  | denseSpectrumNotStrongCoupling =>
      exact a_dense_rotator_spectrum_does_not_make_every_dipole_coupling_strong
  | globalPurityNotReducedPurity =>
      exact global_purity_does_not_imply_purity_of_the_reduced_branch_state
  | reducedMixednessNotExactDiagonality =>
      exact a_mixed_reduced_state_need_not_be_exactly_diagonal
  | twoPopulatedBranchesNotMixedness =>
      exact two_populated_branches_do_not_supply_environmental_distinguishability
  | unequalRecordVectorsNotMixedness =>
      exact unequal_environment_vectors_do_not_supply_environmental_distinguishability
  | reducedMixtureNotGlobalCollapse =>
      exact a_locally_mixed_reduced_state_does_not_delete_a_global_branch
  | operationalDecouplingNotZeroCoupling =>
      exact operational_branch_decoupling_does_not_require_zero_interbranch_coupling
  | twoBranchesNotEqualBornWeights =>
      exact retaining_two_branches_does_not_make_their_born_weights_equal
  | slowSugarNotSlowAmmonia =>
      exact slow_sugar_tunneling_does_not_imply_slow_ammonia_tunneling
  | missingRecoherenceEstimateNotZeroCoupling =>
      exact no_inverse_branching_estimate_does_not_make_interbranch_coupling_zero
  | eprAnticorrelationNotSuperluminalMessage =>
      exact epr_anticorrelation_does_not_require_a_superluminal_message
  | observedAsymmetryNotGlobalAsymmetry =>
      exact an_asymmetric_observed_component_does_not_break_global_symmetry
  | globalInvarianceNotComponentInvariance =>
      exact an_invariant_global_sum_does_not_make_each_observed_component_invariant

theorem fidelity_certificate
    {T : ZehTypes}
    (context : SemanticContext T)
    (linearMeasurement : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .linearMeasurement)
    (densityMatrixCritique : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .densityMatrixCritique)
    (universalCorrelation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .universalCorrelation)
    (branchDecoupling : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .branchDecoupling)
    (relativeRecords : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .relativeRecords)
    (eprApplication : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .eprApplication)
    (environmentalSuperselection : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .environmentalSuperselection)
    (scope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scope)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | linearMeasurement => exact linearMeasurement
  | densityMatrixCritique => exact densityMatrixCritique
  | universalCorrelation => exact universalCorrelation
  | branchDecoupling => exact branchDecoupling
  | relativeRecords => exact relativeRecords
  | eprApplication => exact eprApplication
  | environmentalSuperselection => exact environmentalSuperselection
  | scope => exact scope

end Fidelity

end PhysicsLogic.Papers.Zeh1970
