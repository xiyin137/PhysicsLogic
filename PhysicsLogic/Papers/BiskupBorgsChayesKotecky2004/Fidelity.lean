import PhysicsLogic.Papers.BiskupBorgsChayesKotecky2004.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for BiskupBorgsChayesKotecky2004

Multiple ground states, Peierls contour suppression, metastable analyticity, controlled phase sums, selected complex partition zeros, limiting density, and low-temperature scope remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.BiskupBorgsChayesKotecky2004

open PhysicsLogic.Logic

namespace Fidelity

open PartitionZeroFramework.Countermodels

def contourResultDependencySteps : List StepId :=
  [.deriveContourResult, .stateAssumptionC, .supplyContourCalculation]

def clusterResultDependencySteps : List StepId :=
  [.deriveClusterResult, .stateAssumptionC, .deriveContourResult,
   .supplyContourCalculation, .supplyClusterCalculation]

def metastableResultDependencySteps : List StepId :=
  [.deriveMetastableResult, .stateAssumptionC, .deriveClusterResult,
   .deriveContourResult, .supplyContourCalculation, .supplyClusterCalculation,
   .supplyMetastableCalculation]

def coexistenceResultDependencySteps : List StepId :=
  [.deriveCoexistenceResult, .deriveMetastableResult, .stateAssumptionC,
   .deriveClusterResult, .deriveContourResult, .supplyContourCalculation,
   .supplyClusterCalculation, .supplyMetastableCalculation, .stateCoexistenceSetup,
   .supplyPhaseInterpretation]

def torusResultDependencySteps : List StepId :=
  [.deriveTorusResult, .stateAssumptionC, .deriveMetastableResult, .deriveClusterResult,
   .deriveContourResult, .supplyContourCalculation, .supplyClusterCalculation,
   .supplyMetastableCalculation, .supplyTorusCalculation]

def zeroResultDependencySteps : List StepId :=
  [.deriveZeroResult, .stateCoexistenceSetup, .deriveTorusResult, .stateAssumptionC,
   .deriveMetastableResult, .deriveClusterResult, .deriveContourResult,
   .supplyContourCalculation, .supplyClusterCalculation, .supplyMetastableCalculation,
   .supplyTorusCalculation, .importPreviousZeroTheorem]

def sharedCorrespondenceDependencySteps : List StepId :=
  [.deriveSharedCorrespondence, .deriveTorusResult, .stateAssumptionC,
   .deriveMetastableResult, .deriveClusterResult, .deriveContourResult,
   .supplyContourCalculation, .supplyClusterCalculation, .supplyMetastableCalculation,
   .supplyTorusCalculation, .stateCoexistenceSetup, .deriveCoexistenceResult,
   .supplyPhaseInterpretation, .deriveZeroResult, .importPreviousZeroTheorem,
   .supplySingularityBoundaryBridge]

def isingResultDependencySteps : List StepId :=
  [.deriveIsingResult, .stateIsingSetup, .deriveZeroResult, .stateCoexistenceSetup,
   .deriveTorusResult, .stateAssumptionC, .deriveMetastableResult, .deriveClusterResult,
   .deriveContourResult, .supplyContourCalculation, .supplyClusterCalculation,
   .supplyMetastableCalculation, .supplyTorusCalculation, .importPreviousZeroTheorem,
   .supplyIsingCalculation]

def perturbedResultDependencySteps : List StepId :=
  [.derivePerturbedResult, .statePerturbedSetup, .deriveZeroResult,
   .stateCoexistenceSetup, .deriveTorusResult, .stateAssumptionC,
   .deriveMetastableResult, .deriveClusterResult, .deriveContourResult,
   .supplyContourCalculation, .supplyClusterCalculation, .supplyMetastableCalculation,
   .supplyTorusCalculation, .importPreviousZeroTheorem, .supplyPerturbedCalculation]

def blumeResultDependencySteps : List StepId :=
  [.deriveBlumeResult, .stateBlumeSetup, .deriveZeroResult, .stateCoexistenceSetup,
   .deriveTorusResult, .stateAssumptionC, .deriveMetastableResult, .deriveClusterResult,
   .deriveContourResult, .supplyContourCalculation, .supplyClusterCalculation,
   .supplyMetastableCalculation, .supplyTorusCalculation, .importPreviousZeroTheorem,
   .supplyBlumeCalculation]

def scopeResultDependencySteps : List StepId :=
  [.deriveScopeResult, .stateScopeAssessment]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .modelSetup, expectedSteps := [.stateModelSetup] },
   { claim := .assumptionC, expectedSteps := [.stateAssumptionC] },
   { claim := .contourCalculation, expectedSteps := [.supplyContourCalculation] },
   { claim := .contourResult, expectedSteps := contourResultDependencySteps },
   { claim := .clusterCalculation, expectedSteps := [.supplyClusterCalculation] },
   { claim := .clusterResult, expectedSteps := clusterResultDependencySteps },
   { claim := .metastableCalculation, expectedSteps := [.supplyMetastableCalculation] },
   { claim := .metastableResult, expectedSteps := metastableResultDependencySteps },
   { claim := .coexistenceSetup, expectedSteps := [.stateCoexistenceSetup] },
   { claim := .phaseInterpretation, expectedSteps := [.supplyPhaseInterpretation] },
   { claim := .coexistenceResult, expectedSteps := coexistenceResultDependencySteps },
   { claim := .torusCalculation, expectedSteps := [.supplyTorusCalculation] },
   { claim := .torusResult, expectedSteps := torusResultDependencySteps },
   { claim := .importedZeroTheorem, expectedSteps := [.importPreviousZeroTheorem] },
   { claim := .zeroResult, expectedSteps := zeroResultDependencySteps },
   { claim := .singularityBoundaryBridge, expectedSteps := [.supplySingularityBoundaryBridge] },
   { claim := .sharedCorrespondence, expectedSteps := sharedCorrespondenceDependencySteps },
   { claim := .isingSetup, expectedSteps := [.stateIsingSetup] },
   { claim := .isingCalculation, expectedSteps := [.supplyIsingCalculation] },
   { claim := .isingResult, expectedSteps := isingResultDependencySteps },
   { claim := .perturbedSetup, expectedSteps := [.statePerturbedSetup] },
   { claim := .perturbedCalculation, expectedSteps := [.supplyPerturbedCalculation] },
   { claim := .perturbedResult, expectedSteps := perturbedResultDependencySteps },
   { claim := .blumeSetup, expectedSteps := [.stateBlumeSetup] },
   { claim := .blumeCalculation, expectedSteps := [.supplyBlumeCalculation] },
   { claim := .blumeResult, expectedSteps := blumeResultDependencySteps },
   { claim := .scopeAssessment, expectedSteps := [.stateScopeAssessment] },
   { claim := .scopeResult, expectedSteps := scopeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .modelSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .assumptionC,
     expectedStatuses := [.controlledApproximation] },
   { claim := .contourCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .contourResult,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .clusterCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .clusterResult,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .metastableCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .metastableResult,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .coexistenceSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .phaseInterpretation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .coexistenceResult,
     expectedStatuses := [.interpretiveInference, .paperDerivation, .controlledApproximation, .physicalPrinciple] },
   { claim := .torusCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .torusResult,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .importedZeroTheorem,
     expectedStatuses := [.importedResult] },
   { claim := .zeroResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation, .importedResult] },
   { claim := .singularityBoundaryBridge,
     expectedStatuses := [.interpretiveInference] },
   { claim := .sharedCorrespondence,
     expectedStatuses := [.interpretiveInference, .paperDerivation, .controlledApproximation, .physicalPrinciple, .importedResult] },
   { claim := .isingSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .isingCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .isingResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation, .importedResult] },
   { claim := .perturbedSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .perturbedCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .perturbedResult,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .physicalPrinciple, .importedResult] },
   { claim := .blumeSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .blumeCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .blumeResult,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .physicalPrinciple, .importedResult] },
   { claim := .scopeAssessment,
     expectedStatuses := [.openObligation] },
   { claim := .scopeResult,
     expectedStatuses := [.openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .assumptionsAndContours, expectedRoutes := [] },
   { route := .clusterExpansionAndMetastability, expectedRoutes := [.assumptionsAndContours] },
   { route := .physicalCoexistence, expectedRoutes := [.clusterExpansionAndMetastability] },
   { route := .periodicTorusPhaseSum, expectedRoutes := [.clusterExpansionAndMetastability] },
   { route := .zeroLocationAndPhaseBoundary, expectedRoutes := [.physicalCoexistence, .periodicTorusPhaseSum] },
   { route := .standardIsing, expectedRoutes := [.zeroLocationAndPhaseBoundary] },
   { route := .perturbedIsingAndBlumeCapel, expectedRoutes := [.zeroLocationAndPhaseBoundary] },
   { route := .scope, expectedRoutes := [] }]

inductive BoundaryId where
  | groundStateLabelsNotContourControl
  | peierlsSuppressionNotMetastableAnalyticity
  | phaseSumNotPartitionZero
  | complexZeroNotPhysicalControl
  | circleZeroNotLimitingDensity
  | lowTemperatureNotAllTemperatureControl
  | finitePhysicalFamilyNotBelowThresholdPhaseSum
  | ambientComplexDomainNotAlmostStableSubsetDomain
  | admissibleTorusSizeNotSourceWidth
  | scopedComplexPhaseSumNotThermodynamicRegularity
  | partitionAnalyticityNotFiniteWeightNonvanishing
  | remainderBoundNotFiniteWeightCorrection
  | singlePhaseDerivativeNotOverlapNondegeneracy
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .groundStateLabelsNotContourControl =>
      PaperFidelity.Separates
        (DistinguishableGroundStatesAvailable groundStatesWithoutContourControl)
        (PeierlsSuppressionAvailable groundStatesWithoutContourControl)
  | .peierlsSuppressionNotMetastableAnalyticity =>
      PaperFidelity.Separates
        (PeierlsSuppressionAvailable suppressedContourWithoutAnalyticity)
        (MetastableAnalyticityAvailable suppressedContourWithoutAnalyticity)
  | .phaseSumNotPartitionZero =>
      PaperFidelity.Separates
        (ControlledTwoPhaseSumAvailable controlledPhaseSumWithoutCancellation)
        (PartitionZeroLocated controlledPhaseSumWithoutCancellation)
  | .complexZeroNotPhysicalControl =>
      PaperFidelity.Separates
        (ComplexZeroIsLocalized localizedNonphysicalControl)
        (ControlIsPhysical localizedNonphysicalControl)
  | .circleZeroNotLimitingDensity =>
      PaperFidelity.Separates
        (FiniteZeroLiesOnCircle finiteCircleZeroWithoutDensity)
        (PositiveLimitingZeroDensity finiteCircleZeroWithoutDensity)
  | .lowTemperatureNotAllTemperatureControl =>
      PaperFidelity.Separates
        (LowTemperatureControlAvailable lowTemperatureOnlyControl)
        (AllTemperatureControlAvailable lowTemperatureOnlyControl)
  | .finitePhysicalFamilyNotBelowThresholdPhaseSum =>
      PaperFidelity.Separates
        (FinitePhysicalPartitionFamilyAvailable
          finitePhysicalFamilyBelowTheoremBThreshold)
        (ScopedTheoremBPhaseSumAvailable
          finitePhysicalFamilyBelowTheoremBThreshold)
  | .ambientComplexDomainNotAlmostStableSubsetDomain =>
      PaperFidelity.Separates
        (AmbientComplexControlAvailable
          ambientComplexControlWithExcludedPhaseClosure)
        (TheoremBPhaseSubsetDomainAvailable
          ambientComplexControlWithExcludedPhaseClosure)
  | .admissibleTorusSizeNotSourceWidth =>
      PaperFidelity.Separates
        (TheoremBSizeQualificationAvailable
          validSizeWithIncorrectAlmostStableWidth)
        (TheoremBKappaWidthQualificationAvailable
          validSizeWithIncorrectAlmostStableWidth)
  | .scopedComplexPhaseSumNotThermodynamicRegularity =>
      PaperFidelity.Separates
        (ScopedTheoremBPhaseSumAvailable
          scopedComplexPhaseSumWithoutPhysicalRegularity)
        (FiniteThermodynamicRegularityAvailable
          scopedComplexPhaseSumWithoutPhysicalRegularity)
  | .partitionAnalyticityNotFiniteWeightNonvanishing =>
      PaperFidelity.Separates
        (FinitePartitionAnalyticityAvailable
          analyticPartitionWithVanishingFiniteMetastableWeight)
        (FiniteMetastableWeightNonvanishingAvailable
          analyticPartitionWithVanishingFiniteMetastableWeight)
  | .remainderBoundNotFiniteWeightCorrection =>
      PaperFidelity.Separates
        (PhaseSumRemainderSuppressionAvailable
          sourceRemainderWithIncorrectFiniteWeightCorrection)
        (FiniteWeightLogCorrectionSuppressionAvailable
          sourceRemainderWithIncorrectFiniteWeightCorrection)
  | .singlePhaseDerivativeNotOverlapNondegeneracy =>
      PaperFidelity.Separates
        (FiniteWeightDerivativeBoundAvailable
          controlledSinglePhaseWithoutOverlapSeparation)
        (OverlapLogDerivativeNondegeneracyAvailable
          controlledSinglePhaseWithoutOverlapSeparation)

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
  | groundStateLabelsNotContourControl =>
      exact ground_state_labels_do_not_supply_contour_control
  | peierlsSuppressionNotMetastableAnalyticity =>
      exact peierls_suppression_does_not_supply_metastable_analyticity
  | phaseSumNotPartitionZero =>
      exact controlled_phase_sum_does_not_itself_locate_zeros
  | complexZeroNotPhysicalControl =>
      exact complex_zero_localization_does_not_make_every_control_physical
  | circleZeroNotLimitingDensity =>
      exact circle_location_does_not_supply_zero_density
  | lowTemperatureNotAllTemperatureControl =>
      exact low_temperature_control_does_not_imply_all_temperature_control
  | finitePhysicalFamilyNotBelowThresholdPhaseSum =>
      exact
        finite_physical_partition_family_does_not_extend_theorem_b_below_threshold
  | ambientComplexDomainNotAlmostStableSubsetDomain =>
      exact
        ambient_complex_control_does_not_supply_almost_stable_subset_domain
  | admissibleTorusSizeNotSourceWidth =>
      exact
        valid_torus_size_does_not_fix_the_original_kappa_over_size_width
  | scopedComplexPhaseSumNotThermodynamicRegularity =>
      exact
        scoped_complex_phase_sum_does_not_establish_thermodynamic_regularity
  | partitionAnalyticityNotFiniteWeightNonvanishing =>
      exact
        finite_partition_analyticity_does_not_supply_nonzero_metastable_weights
  | remainderBoundNotFiniteWeightCorrection =>
      exact
        phase_sum_remainder_bound_does_not_supply_finite_weight_correction
  | singlePhaseDerivativeNotOverlapNondegeneracy =>
      exact
        single_phase_derivative_bound_does_not_supply_overlap_nondegeneracy

theorem fidelity_certificate
    {T : PartitionZeroTypes}
    (context : SemanticContext T)
    (assumptionsAndContours : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .assumptionsAndContours)
    (clusterExpansionAndMetastability : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .clusterExpansionAndMetastability)
    (physicalCoexistence : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .physicalCoexistence)
    (periodicTorusPhaseSum : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .periodicTorusPhaseSum)
    (zeroLocationAndPhaseBoundary : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .zeroLocationAndPhaseBoundary)
    (standardIsing : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .standardIsing)
    (perturbedIsingAndBlumeCapel : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .perturbedIsingAndBlumeCapel)
    (scope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scope)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | assumptionsAndContours => exact assumptionsAndContours
  | clusterExpansionAndMetastability => exact clusterExpansionAndMetastability
  | physicalCoexistence => exact physicalCoexistence
  | periodicTorusPhaseSum => exact periodicTorusPhaseSum
  | zeroLocationAndPhaseBoundary => exact zeroLocationAndPhaseBoundary
  | standardIsing => exact standardIsing
  | perturbedIsingAndBlumeCapel => exact perturbedIsingAndBlumeCapel
  | scope => exact scope

end Fidelity

end PhysicsLogic.Papers.BiskupBorgsChayesKotecky2004
