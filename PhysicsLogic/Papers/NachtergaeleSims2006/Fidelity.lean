import PhysicsLogic.Papers.NachtergaeleSims2006.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for NachtergaeleSims2006

Metric-space interaction control, explicit Lieb-Robinson cone formulas, spectral-gap contour estimates, printed clustering rates, connected correlation subtraction, uniform finite-volume transfer, direct infinite volume, and parity-qualified fermionic extensions remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.NachtergaeleSims2006

open PhysicsLogic.Logic

namespace Fidelity

open PaperFramework.Countermodels
open PhysicsLogic.Framework.QuantumGroundSector

def dynamicsResultDependencySteps : List StepId :=
  [.deriveDynamicsResult, .stateDynamicsSetup, .supplyDynamicsConstruction]

def finiteVelocityConeDependencySteps : List StepId :=
  [.deriveFiniteVelocityCone, .stateLocalCommutatorSetup, .supplyCommutatorIdentity,
   .supplyMatrixUnitCalculation, .supplyIntegralInequality, .supplyPositiveIteration,
   .supplyExplicitConeCalculation, .supplyConeInterpretation, .supplyConeScope]

def complexTimeAssessmentDependencySteps : List StepId :=
  [.deriveComplexTimeAssessment, .stateComplexTimeSetup, .supplyComplexTimeSubstitution,
   .supplyComplexTimeOpenBound]

def exponentialClusteringDependencySteps : List StepId :=
  [.deriveExponentialClustering, .stateGappedRepresentationSetup,
   .supplyAnalyticApproximation, .supplyCauchyContour, .supplySpectralGapEstimate,
   .supplyGaussianSplit, .supplyCommutatorIntegral, .supplyCorrelationOptimization]

def connectedClusteringDependencySteps : List StepId :=
  [.deriveConnectedClustering, .stateNondegenerateSetup,
   .supplyConnectedCorrelationInterpretation]

def finiteVolumeLimitResultDependencySteps : List StepId :=
  [.deriveFiniteVolumeLimitResult, .stateFiniteVolumeLimitSetup, .supplyFiniteVolumeTransfer]

def directInfiniteResultDependencySteps : List StepId :=
  [.deriveDirectInfiniteResult, .stateDirectInfiniteSetup, .supplyDirectInfiniteCalculation]

def quasiDegenerateAssessmentDependencySteps : List StepId :=
  [.deriveQuasiDegenerateAssessment, .stateQuasiDegenerateSetup,
   .supplyQuasiDegenerateCalculation, .supplyQuasiDegenerateScope]

def fermionicExtensionDependencySteps : List StepId :=
  [.deriveFermionicExtension, .stateFermionicSetup, .stateSourceEvenParity,
   .stateTargetEvenParity, .supplyFermionicParityCalculation]

def completeResultDependencySteps : List StepId :=
  [.assembleCompleteResult, .deriveDynamicsResult, .stateDynamicsSetup,
   .supplyDynamicsConstruction, .deriveFiniteVelocityCone, .stateLocalCommutatorSetup,
   .supplyCommutatorIdentity, .supplyMatrixUnitCalculation, .supplyIntegralInequality,
   .supplyPositiveIteration, .supplyExplicitConeCalculation, .supplyConeInterpretation,
   .supplyConeScope, .deriveComplexTimeAssessment, .stateComplexTimeSetup,
   .supplyComplexTimeSubstitution, .supplyComplexTimeOpenBound, .deriveExponentialClustering,
   .stateGappedRepresentationSetup, .supplyAnalyticApproximation, .supplyCauchyContour,
   .supplySpectralGapEstimate, .supplyGaussianSplit, .supplyCommutatorIntegral,
   .supplyCorrelationOptimization, .deriveConnectedClustering, .stateNondegenerateSetup,
   .supplyConnectedCorrelationInterpretation, .deriveFiniteVolumeLimitResult,
   .stateFiniteVolumeLimitSetup, .supplyFiniteVolumeTransfer, .deriveDirectInfiniteResult,
   .stateDirectInfiniteSetup, .supplyDirectInfiniteCalculation,
   .deriveQuasiDegenerateAssessment, .stateQuasiDegenerateSetup,
   .supplyQuasiDegenerateCalculation, .supplyQuasiDegenerateScope, .deriveFermionicExtension,
   .stateFermionicSetup, .stateSourceEvenParity, .stateTargetEvenParity,
   .supplyFermionicParityCalculation]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .dynamicsSetup, expectedSteps := [.stateDynamicsSetup] },
   { claim := .dynamicsConstruction, expectedSteps := [.supplyDynamicsConstruction] },
   { claim := .dynamicsResult, expectedSteps := dynamicsResultDependencySteps },
   { claim := .localCommutatorSetup, expectedSteps := [.stateLocalCommutatorSetup] },
   { claim := .commutatorIdentity, expectedSteps := [.supplyCommutatorIdentity] },
   { claim := .matrixUnitCalculation, expectedSteps := [.supplyMatrixUnitCalculation] },
   { claim := .integralInequality, expectedSteps := [.supplyIntegralInequality] },
   { claim := .positiveIteration, expectedSteps := [.supplyPositiveIteration] },
   { claim := .explicitConeCalculation, expectedSteps := [.supplyExplicitConeCalculation] },
   { claim := .coneInterpretation, expectedSteps := [.supplyConeInterpretation] },
   { claim := .coneScope, expectedSteps := [.supplyConeScope] },
   { claim := .finiteVelocityCone, expectedSteps := finiteVelocityConeDependencySteps },
   { claim := .complexTimeSetup, expectedSteps := [.stateComplexTimeSetup] },
   { claim := .complexTimeSubstitution, expectedSteps := [.supplyComplexTimeSubstitution] },
   { claim := .complexTimeOpenBound, expectedSteps := [.supplyComplexTimeOpenBound] },
   { claim := .complexTimeAssessment, expectedSteps := complexTimeAssessmentDependencySteps },
   { claim := .gappedRepresentationSetup, expectedSteps := [.stateGappedRepresentationSetup] },
   { claim := .analyticApproximation, expectedSteps := [.supplyAnalyticApproximation] },
   { claim := .cauchyContour, expectedSteps := [.supplyCauchyContour] },
   { claim := .spectralGapEstimate, expectedSteps := [.supplySpectralGapEstimate] },
   { claim := .gaussianSplit, expectedSteps := [.supplyGaussianSplit] },
   { claim := .commutatorIntegral, expectedSteps := [.supplyCommutatorIntegral] },
   { claim := .correlationOptimization, expectedSteps := [.supplyCorrelationOptimization] },
   { claim := .exponentialClustering, expectedSteps := exponentialClusteringDependencySteps },
   { claim := .nondegenerateSetup, expectedSteps := [.stateNondegenerateSetup] },
   { claim := .connectedCorrelationInterpretation, expectedSteps := [.supplyConnectedCorrelationInterpretation] },
   { claim := .connectedClustering, expectedSteps := connectedClusteringDependencySteps },
   { claim := .finiteVolumeLimitSetup, expectedSteps := [.stateFiniteVolumeLimitSetup] },
   { claim := .finiteVolumeTransfer, expectedSteps := [.supplyFiniteVolumeTransfer] },
   { claim := .finiteVolumeLimitResult, expectedSteps := finiteVolumeLimitResultDependencySteps },
   { claim := .directInfiniteSetup, expectedSteps := [.stateDirectInfiniteSetup] },
   { claim := .directInfiniteCalculation, expectedSteps := [.supplyDirectInfiniteCalculation] },
   { claim := .directInfiniteResult, expectedSteps := directInfiniteResultDependencySteps },
   { claim := .quasiDegenerateSetup, expectedSteps := [.stateQuasiDegenerateSetup] },
   { claim := .quasiDegenerateCalculation, expectedSteps := [.supplyQuasiDegenerateCalculation] },
   { claim := .quasiDegenerateScope, expectedSteps := [.supplyQuasiDegenerateScope] },
   { claim := .quasiDegenerateAssessment, expectedSteps := quasiDegenerateAssessmentDependencySteps },
   { claim := .fermionicSetup, expectedSteps := [.stateFermionicSetup] },
   { claim := .sourceEvenParity, expectedSteps := [.stateSourceEvenParity] },
   { claim := .targetEvenParity, expectedSteps := [.stateTargetEvenParity] },
   { claim := .fermionicParityCalculation, expectedSteps := [.supplyFermionicParityCalculation] },
   { claim := .fermionicExtension, expectedSteps := fermionicExtensionDependencySteps },
   { claim := .completeResult, expectedSteps := completeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .dynamicsSetup,
     expectedStatuses := [.definition] },
   { claim := .dynamicsConstruction,
     expectedStatuses := [.importedResult] },
   { claim := .dynamicsResult,
     expectedStatuses := [.logicalRule, .definition, .importedResult] },
   { claim := .localCommutatorSetup,
     expectedStatuses := [.definition] },
   { claim := .commutatorIdentity,
     expectedStatuses := [.paperDerivation] },
   { claim := .matrixUnitCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .integralInequality,
     expectedStatuses := [.paperDerivation] },
   { claim := .positiveIteration,
     expectedStatuses := [.paperDerivation] },
   { claim := .explicitConeCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .coneInterpretation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .coneScope,
     expectedStatuses := [.paperDerivation] },
   { claim := .finiteVelocityCone,
     expectedStatuses := [.logicalRule, .definition, .paperDerivation, .interpretiveInference] },
   { claim := .complexTimeSetup,
     expectedStatuses := [.definition] },
   { claim := .complexTimeSubstitution,
     expectedStatuses := [.paperDerivation] },
   { claim := .complexTimeOpenBound,
     expectedStatuses := [.openObligation] },
   { claim := .complexTimeAssessment,
     expectedStatuses := [.logicalRule, .definition, .paperDerivation, .openObligation] },
   { claim := .gappedRepresentationSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .analyticApproximation,
     expectedStatuses := [.importedResult] },
   { claim := .cauchyContour,
     expectedStatuses := [.paperDerivation] },
   { claim := .spectralGapEstimate,
     expectedStatuses := [.paperDerivation] },
   { claim := .gaussianSplit,
     expectedStatuses := [.paperDerivation] },
   { claim := .commutatorIntegral,
     expectedStatuses := [.paperDerivation] },
   { claim := .correlationOptimization,
     expectedStatuses := [.paperDerivation] },
   { claim := .exponentialClustering,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .importedResult, .paperDerivation] },
   { claim := .nondegenerateSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .connectedCorrelationInterpretation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .connectedClustering,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .interpretiveInference] },
   { claim := .finiteVolumeLimitSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .finiteVolumeTransfer,
     expectedStatuses := [.paperDerivation] },
   { claim := .finiteVolumeLimitResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation] },
   { claim := .directInfiniteSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .directInfiniteCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .directInfiniteResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation] },
   { claim := .quasiDegenerateSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .quasiDegenerateCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .quasiDegenerateScope,
     expectedStatuses := [.openObligation] },
   { claim := .quasiDegenerateAssessment,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .controlledApproximation, .openObligation] },
   { claim := .fermionicSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .sourceEvenParity,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .targetEvenParity,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .fermionicParityCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .fermionicExtension,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation] },
   { claim := .completeResult,
     expectedStatuses := [.logicalRule, .definition, .importedResult, .paperDerivation, .interpretiveInference, .openObligation, .physicalPrinciple, .controlledApproximation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .quantumDynamics, expectedRoutes := [] },
   { route := .finiteVelocityCommutatorCone, expectedRoutes := [.quantumDynamics] },
   { route := .complexTimeAssessment, expectedRoutes := [.finiteVelocityCommutatorCone] },
   { route := .exponentialClustering, expectedRoutes := [.finiteVelocityCommutatorCone] },
   { route := .connectedEqualTimeClustering, expectedRoutes := [.exponentialClustering] },
   { route := .finiteVolumeThermodynamicLimit, expectedRoutes := [.exponentialClustering] },
   { route := .directInfiniteSystem, expectedRoutes := [] },
   { route := .quasiDegenerateExtension, expectedRoutes := [.finiteVelocityCommutatorCone] },
   { route := .fermionicParityExtension, expectedRoutes := [.finiteVelocityCommutatorCone] },
   { route := .completeScopedResult, expectedRoutes := [.quantumDynamics, .finiteVelocityCommutatorCone, .complexTimeAssessment, .exponentialClustering, .connectedEqualTimeClustering, .finiteVolumeThermodynamicLimit, .directInfiniteSystem, .quasiDegenerateExtension, .fermionicParityExtension] }]

inductive BoundaryId where
  | generalConeNotSeparatedSupportFormula
  | clusteringDomainNotPrintedDecayFormula
  | connectedDomainNotPrintedZeroTimeFormula
  | exponentialClusteringNotSpectralGap
  | metricSeparationNotInteractionDecayControl
  | exponentialCommutatorSuppressionNotExactZero
  | actualWeightedMetricBoundNotExactCone
  | actualInteractionNotAssignedZeroNorm
  | spectralGapNotGroundProjectionCondition
  | actualTargetProjectionNotAdjointCondition
  | degenerateZeroExpectationNotProjectionCondition
  | actualGapLowerBoundNotExactGap
  | finiteVolumeGapNotUniformGap
  | bosonicLocalityNotOddFermionRule
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .generalConeNotSeparatedSupportFormula =>
      PaperFidelity.Separates
        (coneSetupAndGeneralBound generalConeWithoutSeparatedSupportBound)
        (separatedSupportBound generalConeWithoutSeparatedSupportBound)
  | .clusteringDomainNotPrintedDecayFormula =>
      PaperFidelity.Separates
        (clusteringDomainAndRate clusteringDomainWithoutDecayBound)
        (printedImaginaryTimeDecayBound clusteringDomainWithoutDecayBound)
  | .connectedDomainNotPrintedZeroTimeFormula =>
      PaperFidelity.Separates
        (connectedClusteringDomain connectedDomainWithoutZeroTimeBound)
        (printedConnectedZeroTimeBound connectedDomainWithoutZeroTimeBound)
  | .exponentialClusteringNotSpectralGap =>
      PaperFidelity.Separates
        (exponentialClustering exponentiallyClusteredGaplessSystem)
        (hasSpectralGap exponentiallyClusteredGaplessSystem)
  | .metricSeparationNotInteractionDecayControl =>
      PaperFidelity.Separates
        (supportsMetricSeparated separatedSupportsWithUncontrolledInteraction)
        (interactionDecayControlled separatedSupportsWithUncontrolledInteraction)
  | .exponentialCommutatorSuppressionNotExactZero =>
      PaperFidelity.Separates
        (exponentiallySuppressedCommutator exponentiallySmallNonzeroCommutator)
        (exactlyZeroCommutator exponentiallySmallNonzeroCommutator)
  | .actualWeightedMetricBoundNotExactCone =>
      PaperFidelity.Separates
        (TwoSpinMetricControl.ActualFiniteMetricSpinSystemAt 1)
        (TwoSpinMetricControl.ExactSourceConeAt 1)
  | .actualInteractionNotAssignedZeroNorm =>
      PaperFidelity.Separates
        (TwoSpinMetricControl.ActualFiniteMetricSpinSystemAt 1)
        (TwoSpinMetricControl.AssignedWeightedNormAt 1 0)
  | .spectralGapNotGroundProjectionCondition =>
      PaperFidelity.Separates
        (positiveSpectralGap gappedStateWithoutTargetProjection)
        (targetGroundProjectionCondition gappedStateWithoutTargetProjection)
  | .actualTargetProjectionNotAdjointCondition =>
      PaperFidelity.Separates
        (GroundSectorControls.ActualDegenerateGroundSector ∧
          GroundSectorControls.degenerateSector.projectionOperator
            (GroundSectorControls.matrixUnit 0 1 (GroundSectorControls.basisVector 0)) = 0)
        (TargetGroundComponentsVanish (GroundSectorControls.basisVector 0)
          GroundSectorControls.degenerateSector.projectionOperator (GroundSectorControls.matrixUnit 0 1))
  | .degenerateZeroExpectationNotProjectionCondition =>
      PaperFidelity.Separates
        (GroundSectorControls.ActualDegenerateGroundSector ∧
          vectorState (GroundSectorControls.basisVector 0) (GroundSectorControls.matrixUnit 0 1) = 0)
        (TargetGroundComponentsVanish (GroundSectorControls.basisVector 0)
          GroundSectorControls.degenerateSector.projectionOperator (GroundSectorControls.matrixUnit 0 1))
  | .actualGapLowerBoundNotExactGap =>
      PaperFidelity.Separates
        (OneSiteGroundControl.groundData.AdmissibleAt
          OneSiteGroundControl.selectedInteraction OneSiteGroundControl.selectedState
          OneSiteGroundControl.selectedProjection OneSiteGroundControl.exactGap ∧
          GapLowerBoundAt OneSiteGroundControl.groundData.dynamics.hamiltonian (1 / 2))
        (OneSiteGroundControl.groundData.SpectralGapAt ⟨1 / 2⟩)
  | .finiteVolumeGapNotUniformGap =>
      PaperFidelity.Separates
        (positiveSelectedFiniteVolumeGap oneGappedVolumeWithoutUniformGap)
        (uniformFiniteVolumeGap oneGappedVolumeWithoutUniformGap)
  | .bosonicLocalityNotOddFermionRule =>
      PaperFidelity.Separates
        (bosonicCommutatorBound bosonicLocalityWithoutOddFermionRule)
        (oddFermionAnticommutatorBound bosonicLocalityWithoutOddFermionRule)

set_option maxRecDepth 2200000 in
set_option maxHeartbeats 2000000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | generalConeNotSeparatedSupportFormula =>
      exact general_cone_bound_does_not_supply_stronger_separated_support_formula
  | clusteringDomainNotPrintedDecayFormula =>
      exact clustering_domain_and_rate_do_not_supply_printed_decay_formula
  | connectedDomainNotPrintedZeroTimeFormula =>
      exact connected_domain_does_not_supply_printed_zero_time_formula
  | exponentialClusteringNotSpectralGap =>
      exact exponential_clustering_does_not_imply_spectral_gap
  | metricSeparationNotInteractionDecayControl =>
      exact metric_separation_does_not_supply_interaction_decay_control
  | exponentialCommutatorSuppressionNotExactZero =>
      exact exponentially_small_commutator_is_not_exact_zero
  | actualWeightedMetricBoundNotExactCone =>
      exact TwoSpinMetricControl.actual_source_bound_does_not_imply_exact_cone 1 (by norm_num)
  | actualInteractionNotAssignedZeroNorm =>
      exact TwoSpinMetricControl.actual_local_interaction_rejects_zero_weighted_norm
  | spectralGapNotGroundProjectionCondition =>
      exact spectral_gap_does_not_supply_ground_projection_condition
  | actualTargetProjectionNotAdjointCondition =>
      have physical := GroundSectorControls.target_projection_without_adjoint_is_insufficient
      exact ⟨⟨physical.1, physical.2.1⟩, physical.2.2⟩
  | degenerateZeroExpectationNotProjectionCondition =>
      have physical := GroundSectorControls.zero_expectation_in_degenerate_sector_is_insufficient
      exact ⟨⟨physical.1, physical.2.1⟩, physical.2.2⟩
  | actualGapLowerBoundNotExactGap =>
      have physical := OneSiteGroundControl.source_gap_lower_bound_does_not_determine_exact_gap
      exact ⟨⟨physical.1, physical.2.1⟩, physical.2.2⟩
  | finiteVolumeGapNotUniformGap =>
      exact finite_volume_gap_without_uniformity_does_not_transfer
  | bosonicLocalityNotOddFermionRule =>
      exact bosonic_commutator_bound_does_not_supply_odd_fermion_rule

theorem fidelity_certificate
    (context : SemanticContext)
    (quantumDynamics : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .quantumDynamics)
    (finiteVelocityCommutatorCone : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteVelocityCommutatorCone)
    (complexTimeAssessment : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .complexTimeAssessment)
    (exponentialClustering : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .exponentialClustering)
    (connectedEqualTimeClustering : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .connectedEqualTimeClustering)
    (finiteVolumeThermodynamicLimit : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteVolumeThermodynamicLimit)
    (directInfiniteSystem : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .directInfiniteSystem)
    (quasiDegenerateExtension : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .quasiDegenerateExtension)
    (fermionicParityExtension : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .fermionicParityExtension)
    (completeScopedResult : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | quantumDynamics => exact quantumDynamics
  | finiteVelocityCommutatorCone => exact finiteVelocityCommutatorCone
  | complexTimeAssessment => exact complexTimeAssessment
  | exponentialClustering => exact exponentialClustering
  | connectedEqualTimeClustering => exact connectedEqualTimeClustering
  | finiteVolumeThermodynamicLimit => exact finiteVolumeThermodynamicLimit
  | directInfiniteSystem => exact directInfiniteSystem
  | quasiDegenerateExtension => exact quasiDegenerateExtension
  | fermionicParityExtension => exact fermionicParityExtension
  | completeScopedResult => exact completeScopedResult

end Fidelity

end PhysicsLogic.Papers.NachtergaeleSims2006
