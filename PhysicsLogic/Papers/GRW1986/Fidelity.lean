import PhysicsLogic.Papers.GRW1986.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for GRW 1986

The complete source graph separates deterministic ensemble master evolution
from the individual stochastic localization process, constituent-rate
amplification from selected branch decorrelation, rigid-body approximation
from automatic internal protection, mixed states from pointer records,
explicit energy growth from exact conservation, and qualified classical
recovery from an exact classical limit.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.GRW1986

open PhysicsLogic.Logic

namespace Fidelity

open LocalizationFramework.Countermodels
open CoordinateKernel.Countermodels
open SelectiveTrajectoryData.Countermodels
open TimedLocalizationHistory
open TimedLocalizationHistory.Countermodels

def masterFormulaDependencySteps : List StepId :=
  [.retainLocalizationMasterFormulaPackage, .stateMasterSetup]

def masterResultDependencySteps : List StepId :=
  [.deriveMasterResult, .stateMasterSetup, .supplyMasterCalculation,
    .statePureInitialState]

def stochasticResultDependencySteps : List StepId :=
  [.deriveStochasticResult, .deriveMasterResult, .stateMasterSetup,
    .supplyMasterCalculation, .statePureInitialState, .stateStochasticSetup,
    .supplyStochasticCalculation]

def freeResultDependencySteps : List StepId :=
  [.deriveFreeResult, .stateFreeSetup, .supplyFreeCalculation]

def trajectoryResultDependencySteps : List StepId :=
  [.deriveTrajectoryResult, .stateTrajectorySetup,
    .supplyTrajectoryCalculation]

def amplificationResultDependencySteps : List StepId :=
  [.deriveAmplificationResult, .stateConstituentSetup,
    .stateMacroscopicBranchPairSetup, .supplyAmplificationCalculation]

def rigidResultDependencySteps : List StepId :=
  [.deriveRigidResult, .stateRigidSetup, .supplyRigidCalculation]

def parameterSetupDependencySteps : List StepId :=
  [.deriveParameterSetup, .deriveFreeResult, .stateFreeSetup,
    .supplyFreeCalculation, .deriveTrajectoryResult, .stateTrajectorySetup,
    .supplyTrajectoryCalculation, .deriveAmplificationResult,
    .stateConstituentSetup, .stateMacroscopicBranchPairSetup,
    .supplyAmplificationCalculation, .deriveRigidResult, .stateRigidSetup,
    .supplyRigidCalculation, .stateParameterInputs]

def parameterResultDependencySteps : List StepId :=
  [.deriveParameterResult, .stateParameterInputs, .deriveAmplificationResult,
    .stateConstituentSetup, .stateMacroscopicBranchPairSetup,
    .supplyAmplificationCalculation, .deriveParameterSetup, .deriveFreeResult,
    .stateFreeSetup, .supplyFreeCalculation, .deriveTrajectoryResult,
    .stateTrajectorySetup, .supplyTrajectoryCalculation, .deriveRigidResult,
    .stateRigidSetup, .supplyRigidCalculation, .supplyParameterCalculation]

def measurementSetupDependencySteps : List StepId :=
  [.deriveMeasurementSetup, .deriveAmplificationResult, .stateConstituentSetup,
    .stateMacroscopicBranchPairSetup, .supplyAmplificationCalculation,
    .deriveParameterResult, .stateParameterInputs, .deriveParameterSetup,
    .deriveFreeResult, .stateFreeSetup, .supplyFreeCalculation,
    .deriveTrajectoryResult, .stateTrajectorySetup,
    .supplyTrajectoryCalculation, .deriveRigidResult, .stateRigidSetup,
    .supplyRigidCalculation, .supplyParameterCalculation,
    .stateMeasurementInputs]

def measurementResultDependencySteps : List StepId :=
  [.deriveMeasurementResult, .deriveMeasurementSetup,
    .deriveAmplificationResult, .stateConstituentSetup,
    .stateMacroscopicBranchPairSetup, .supplyAmplificationCalculation,
    .deriveParameterResult, .stateParameterInputs, .deriveParameterSetup,
    .deriveFreeResult, .stateFreeSetup, .supplyFreeCalculation,
    .deriveTrajectoryResult, .stateTrajectorySetup,
    .supplyTrajectoryCalculation, .deriveRigidResult, .stateRigidSetup,
    .supplyRigidCalculation, .supplyParameterCalculation,
    .stateMeasurementInputs, .supplyMeasurementCalculation]

def energyResultDependencySteps : List StepId :=
  [.deriveEnergyResult, .stateEnergySetup, .supplyEnergyCalculation]

def phaseSpaceSetupDependencySteps : List StepId :=
  [.derivePhaseSpaceSetup, .deriveFreeResult, .stateFreeSetup,
    .supplyFreeCalculation, .statePhaseSpaceInputs]

def phaseSpaceResultDependencySteps : List StepId :=
  [.derivePhaseSpaceResult, .derivePhaseSpaceSetup, .deriveFreeResult,
    .stateFreeSetup, .supplyFreeCalculation, .statePhaseSpaceInputs,
    .supplyPhaseSpaceCalculation]

def effectiveClassicalResultDependencySteps : List StepId :=
  [.deriveEffectiveClassicalResult, .derivePhaseSpaceSetup, .deriveFreeResult,
    .stateFreeSetup, .supplyFreeCalculation, .statePhaseSpaceInputs,
    .supplyPhaseSpaceCalculation, .supplyPhaseSpaceExactnessBridge]

def scopeResultDependencySteps : List StepId :=
  [.deriveScopeResult, .stateScopeAssessment]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .masterSetup, expectedSteps := [.stateMasterSetup] },
   { claim := .masterFormula, expectedSteps := masterFormulaDependencySteps },
   { claim := .masterCalculation, expectedSteps := [.supplyMasterCalculation] },
   { claim := .pureInitialState, expectedSteps := [.statePureInitialState] },
   { claim := .masterResult, expectedSteps := masterResultDependencySteps },
   { claim := .stochasticSetup, expectedSteps := [.stateStochasticSetup] },
   { claim := .stochasticCalculation, expectedSteps := [.supplyStochasticCalculation] },
   { claim := .stochasticResult, expectedSteps := stochasticResultDependencySteps },
   { claim := .freeSetup, expectedSteps := [.stateFreeSetup] },
   { claim := .freeCalculation, expectedSteps := [.supplyFreeCalculation] },
   { claim := .freeResult, expectedSteps := freeResultDependencySteps },
   { claim := .trajectorySetup, expectedSteps := [.stateTrajectorySetup] },
   { claim := .trajectoryCalculation, expectedSteps := [.supplyTrajectoryCalculation] },
   { claim := .trajectoryResult, expectedSteps := trajectoryResultDependencySteps },
   { claim := .constituentSetup, expectedSteps := [.stateConstituentSetup] },
   { claim := .branchPairSetup, expectedSteps := [.stateMacroscopicBranchPairSetup] },
   { claim := .amplificationCalculation, expectedSteps := [.supplyAmplificationCalculation] },
   { claim := .amplificationResult, expectedSteps := amplificationResultDependencySteps },
   { claim := .rigidSetup, expectedSteps := [.stateRigidSetup] },
   { claim := .rigidCalculation, expectedSteps := [.supplyRigidCalculation] },
   { claim := .rigidResult, expectedSteps := rigidResultDependencySteps },
   { claim := .parameterInputs, expectedSteps := [.stateParameterInputs] },
   { claim := .parameterSetup, expectedSteps := parameterSetupDependencySteps },
   { claim := .parameterCalculation, expectedSteps := [.supplyParameterCalculation] },
   { claim := .parameterResult, expectedSteps := parameterResultDependencySteps },
   { claim := .measurementInputs, expectedSteps := [.stateMeasurementInputs] },
   { claim := .measurementSetup, expectedSteps := measurementSetupDependencySteps },
   { claim := .measurementCalculation, expectedSteps := [.supplyMeasurementCalculation] },
   { claim := .measurementResult, expectedSteps := measurementResultDependencySteps },
   { claim := .energySetup, expectedSteps := [.stateEnergySetup] },
   { claim := .energyCalculation, expectedSteps := [.supplyEnergyCalculation] },
   { claim := .energyResult, expectedSteps := energyResultDependencySteps },
   { claim := .phaseSpaceInputs, expectedSteps := [.statePhaseSpaceInputs] },
   { claim := .phaseSpaceSetup, expectedSteps := phaseSpaceSetupDependencySteps },
   { claim := .phaseSpaceCalculation, expectedSteps := [.supplyPhaseSpaceCalculation] },
   { claim := .phaseSpaceResult, expectedSteps := phaseSpaceResultDependencySteps },
   { claim := .phaseSpaceExactnessBridge, expectedSteps := [.supplyPhaseSpaceExactnessBridge] },
   { claim := .effectiveClassicalResult, expectedSteps := effectiveClassicalResultDependencySteps },
   { claim := .scopeAssessment, expectedSteps := [.stateScopeAssessment] },
   { claim := .scopeResult, expectedSteps := scopeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .masterSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .masterFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .masterCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .pureInitialState,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .masterResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .stochasticSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .stochasticCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .stochasticResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .freeSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .freeCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .freeResult,
     expectedStatuses := [.controlledApproximation, .physicalPrinciple] },
   { claim := .trajectorySetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .trajectoryCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .trajectoryResult,
     expectedStatuses := [.controlledApproximation, .physicalPrinciple] },
   { claim := .constituentSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .branchPairSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .amplificationCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .amplificationResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .rigidSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .rigidCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .rigidResult,
     expectedStatuses := [.controlledApproximation, .physicalPrinciple] },
   { claim := .parameterInputs,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .parameterSetup,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
                           .physicalPrinciple] },
   { claim := .parameterCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .parameterResult,
     expectedStatuses := [.controlledApproximation, .physicalPrinciple,
                           .paperDerivation] },
   { claim := .measurementInputs,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .measurementSetup,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
                           .controlledApproximation] },
   { claim := .measurementCalculation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .measurementResult,
     expectedStatuses := [.interpretiveInference, .paperDerivation,
                           .physicalPrinciple, .controlledApproximation] },
   { claim := .energySetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .energyCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .energyResult,
     expectedStatuses := [.controlledApproximation, .physicalPrinciple] },
   { claim := .phaseSpaceInputs,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .phaseSpaceSetup,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
                           .physicalPrinciple] },
   { claim := .phaseSpaceCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .phaseSpaceResult,
     expectedStatuses := [.controlledApproximation, .paperDerivation,
                           .physicalPrinciple] },
   { claim := .phaseSpaceExactnessBridge,
     expectedStatuses := [.interpretiveInference] },
   { claim := .effectiveClassicalResult,
     expectedStatuses := [.interpretiveInference, .paperDerivation,
                           .controlledApproximation, .physicalPrinciple] },
   { claim := .scopeAssessment,
     expectedStatuses := [.openObligation] },
   { claim := .scopeResult,
     expectedStatuses := [.openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .ensembleMasterEquation,
     expectedRoutes := [] },
   { route := .individualStochasticProcess,
     expectedRoutes := [.ensembleMasterEquation] },
   { route := .freeMacroscopicBehavior,
     expectedRoutes := [] },
   { route := .trajectoryDescription,
     expectedRoutes := [] },
   { route := .constituentAmplification,
     expectedRoutes := [] },
   { route := .rigidBodyReduction,
     expectedRoutes := [] },
   { route := .parameterCalibration,
     expectedRoutes := [.freeMacroscopicBehavior, .trajectoryDescription,
                         .constituentAmplification, .rigidBodyReduction] },
   { route := .measurementReduction,
     expectedRoutes := [.constituentAmplification, .parameterCalibration] },
   { route := .energyAssessment,
     expectedRoutes := [] },
   { route := .phaseSpaceClassicalLimit,
     expectedRoutes := [.freeMacroscopicBehavior] },
   { route := .scope,
     expectedRoutes := [] }]

inductive BoundaryId where
  | testCountNotTubeSurvival
  | testTimeSurvivalNotContinuousConfinement
  | acceptedHistoryNotManyTests
  | densityNotPreparationSupport
  | mixedStateNotExactDiagonalization
  | unitTraceNotPureState
  | unitTraceNotPositiveDensity
  | normalizationNotSurvivalMass
  | upperBoundNotHighSurvival
  | finiteIntervalsNotUniformWidth
  | weightedSubensembleNotUnitTrace
  | zeroWeightNotUnitTraceConditional
  | finiteGaussianNotExactErasure
  | exactErasureNotFiniteGaussian
  | namedEvolutionNotPrintedLocalizationFormulas
  | stochasticDynamicsNotSpontaneousLocalization
  | statisticalMixtureNotDefinitePointerRecord
  | rapidSuppressionNotExactEnergyConservation
  | constituentRateAdditionNotBranchDecorrelation
  | centerOfMassLocalizationNotInternalProtection
  | definitePointerNotExhaustiveMeasurementAnalysis
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .testCountNotTubeSurvival =>
      PaperFidelity.Separates
        ((oneTest 0).WellTimedAt 1 ∧ (oneTest 2).WellTimedAt 1 ∧
          (oneTest 0).count = (oneTest 2).count ∧ (oneTest 0).Survives testTube)
        ((oneTest 2).Survives testTube)
  | .testTimeSurvivalNotContinuousConfinement =>
      PaperFidelity.Separates
        ((oneTest 0).WellTimedAt 1 ∧ (oneTest 0).Survives testTube ∧
          agreesAtTests (oneTest 0) excursionPath ∧ Continuous excursionPath)
        (continuouslyInside 1 testTube excursionPath)
  | .acceptedHistoryNotManyTests =>
      PaperFidelity.Separates
        ((oneTest 0).WellTimedAt 1 ∧ (oneTest 0).Survives testTube ∧
          (oneTest 0).count = 1)
        (2 ≤ (oneTest 0).count)
  | .densityNotPreparationSupport =>
      PaperFidelity.Separates
        (FiniteDensity.IsEqualWeightPureDecomposition FiniteDensity.basisPreparation
            (FiniteDensity.twoBranch 0) ∧
          FiniteDensity.IsEqualWeightPureDecomposition FiniteDensity.phasePreparation
            (FiniteDensity.twoBranch 0))
        (Set.range FiniteDensity.basisPreparation = Set.range FiniteDensity.phasePreparation)
  | .mixedStateNotExactDiagonalization =>
      PaperFidelity.Separates
        (partiallyCoherentMixedReadout.HasStatisticalMixtureAt)
        (partiallyCoherentMixedReadout.interferenceResidualValue = 0)
  | .unitTraceNotPureState =>
      PaperFidelity.Separates
        (FiniteDensity.DensityAt (FiniteDensity.twoBranch 0))
        (FiniteDensity.PureAt (FiniteDensity.twoBranch 0))
  | .unitTraceNotPositiveDensity =>
      PaperFidelity.Separates
        (FiniteDensity.nonpositiveUnitTrace.IsHermitian ∧
          FiniteDensity.nonpositiveUnitTrace.trace = 1)
        (FiniteDensity.DensityAt FiniteDensity.nonpositiveUnitTrace)
  | .normalizationNotSurvivalMass =>
      PaperFidelity.Separates
        ((exponentialSelectedKernel 0).UnitTraceAt ∧
          (exponentialSelectedKernel 1).RealTraceAt ∧
          0 < (exponentialSelectedKernel 1).weightValue ∧
          (exponentialSelectedKernel 1).conditioned.UnitTraceAt)
        ((exponentialSelectedKernel 1).UnitTraceAt)
  | .upperBoundNotHighSurvival =>
      PaperFidelity.Separates
        ((weightedBoxKernel 1).UnitTraceAt ∧
          (weightedBoxKernel (1 / 4)).RealTraceAt ∧
          0 < (weightedBoxKernel (1 / 4)).weightValue ∧
          (weightedBoxKernel (1 / 4)).weightValue ≤ 99 / 100)
        (9 / 10 ≤ (weightedBoxKernel (1 / 4)).weightValue)
  | .finiteIntervalsNotUniformWidth =>
      PaperFidelity.Separates
        (∀ time, 0 ≤ time →
          expandingLowerEndpoint time < expandingUpperEndpoint time ∧
          Bornology.IsBounded (Set.Icc (expandingLowerEndpoint time) (expandingUpperEndpoint time)) ∧
          MeasurableSet (Set.Icc (expandingLowerEndpoint time) (expandingUpperEndpoint time)))
        (∃ maximum : Real, ∀ time, 0 ≤ time →
          expandingUpperEndpoint time - expandingLowerEndpoint time ≤ maximum)
  | .weightedSubensembleNotUnitTrace =>
      PaperFidelity.Separates
        ((weightedBoxKernel 1).UnitTraceAt ∧
          (weightedBoxKernel (1 / 2)).RealTraceAt ∧
          (weightedBoxKernel (1 / 2)).weightValue = 1 / 2 ∧
          (weightedBoxKernel (1 / 2)).conditioned.UnitTraceAt)
        ((weightedBoxKernel (1 / 2)).UnitTraceAt)
  | .zeroWeightNotUnitTraceConditional =>
      PaperFidelity.Separates
        ((weightedBoxKernel 1).UnitTraceAt ∧
          (weightedBoxKernel 0).RealTraceAt ∧
          (weightedBoxKernel 0).weightValue = 0)
        ((weightedBoxKernel 0).conditioned.UnitTraceAt)
  | .finiteGaussianNotExactErasure =>
      PaperFidelity.Separates
        (completeReducedGRWLocalizationReadout.HasNamedModifiedEvolutionEquationAt ∧
          completeReducedGRWLocalizationReadout.HasPrintedLocalizationFormulasAt ∧
          completeReducedGRWLocalizationReadout.densityKernelValue = 1 ∧
          0 < completeReducedGRWLocalizationReadout.localizedDensityKernelValue ∧
          completeReducedGRWLocalizationReadout.localizedDensityKernelValue < 1)
        (completeReducedGRWLocalizationReadout.localizedDensityKernelValue = 0)
  | .exactErasureNotFiniteGaussian =>
      PaperFidelity.Separates
        (exactErasureWithoutFiniteGaussianDamping.HasNamedModifiedEvolutionEquationAt ∧
          exactErasureWithoutFiniteGaussianDamping.coordinateDampingExponentValue = -4 ∧
          exactErasureWithoutFiniteGaussianDamping.densityKernelValue = 1 ∧
          exactErasureWithoutFiniteGaussianDamping.localizedDensityKernelValue = 0)
        (exactErasureWithoutFiniteGaussianDamping.HasPrintedLocalizationFormulasAt)
  | .namedEvolutionNotPrintedLocalizationFormulas =>
      PaperFidelity.Separates
        (ReducedGRWLocalizationReadout.HasNamedModifiedEvolutionEquationAt
          namedModifiedEquationWithoutPrintedFormulas)
        (ReducedGRWLocalizationReadout.HasPrintedLocalizationFormulasAt
          namedModifiedEquationWithoutPrintedFormulas)
  | .stochasticDynamicsNotSpontaneousLocalization =>
      PaperFidelity.Separates
        (ReducedGRWLocalizationReadout.HasStochasticDynamicsAt
          stochasticDynamicsWithoutLocalization)
        (ReducedGRWLocalizationReadout.HasSpontaneousLocalizationAt
          stochasticDynamicsWithoutLocalization)
  | .statisticalMixtureNotDefinitePointerRecord =>
      PaperFidelity.Separates
        (ReducedGRWLocalizationReadout.HasStatisticalMixtureAt
          statisticalMixtureWithoutPointerRecord)
        (ReducedGRWLocalizationReadout.HasDefinitePointerRecordAt
          statisticalMixtureWithoutPointerRecord)
  | .rapidSuppressionNotExactEnergyConservation =>
      PaperFidelity.Separates
        (ReducedGRWLocalizationReadout.HasRapidSuppressionAt
          completeReducedGRWLocalizationReadout ∧
          ReducedGRWLocalizationReadout.HasEnergyIncreaseAt
            completeReducedGRWLocalizationReadout)
        (ReducedGRWLocalizationReadout.HasExactEnergyConservationAt
          completeReducedGRWLocalizationReadout)
  | .constituentRateAdditionNotBranchDecorrelation =>
      PaperFidelity.Separates
        (ReducedGRWLocalizationReadout.HasConstituentRateAdditionAt
          constituentRateAdditionWithoutBranchPair)
        (ReducedGRWLocalizationReadout.HasBranchDecorrelationAt
          constituentRateAdditionWithoutBranchPair)
  | .centerOfMassLocalizationNotInternalProtection =>
      PaperFidelity.Separates
        (ReducedGRWLocalizationReadout.HasCenterOfMassLocalizationAt
          centerOfMassLocalizationWithoutInternalProtection)
        (ReducedGRWLocalizationReadout.HasProtectedInternalStructureAt
          centerOfMassLocalizationWithoutInternalProtection)
  | .definitePointerNotExhaustiveMeasurementAnalysis =>
      PaperFidelity.Separates
        (ReducedGRWLocalizationReadout.HasDefinitePointerRecordAt
          definitePointerWithoutExhaustiveMeasurement)
        (ReducedGRWLocalizationReadout.HasExhaustiveMeasurementAnalysisAt
          definitePointerWithoutExhaustiveMeasurement)

set_option maxRecDepth 600000 in
set_option maxHeartbeats 400000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | testCountNotTubeSurvival => exact identical_test_counts_do_not_fix_survival
  | testTimeSurvivalNotContinuousConfinement =>
      exact passing_tests_does_not_imply_continuous_path_confinement
  | acceptedHistoryNotManyTests => exact an_accepted_single_test_history_does_not_supply_many_tests
  | densityNotPreparationSupport =>
      exact FiniteDensity.the_same_density_does_not_identify_preparation_support
  | mixedStateNotExactDiagonalization =>
      exact a_mixed_state_readout_does_not_require_exact_diagonalization
  | unitTraceNotPureState =>
      exact FiniteDensity.unit_trace_does_not_supply_purity
  | unitTraceNotPositiveDensity =>
      exact FiniteDensity.unit_trace_does_not_supply_a_positive_density
  | normalizationNotSurvivalMass =>
      exact normalized_conditioning_does_not_preserve_survival_mass
  | upperBoundNotHighSurvival =>
      exact a_near_one_upper_bound_does_not_establish_high_survival
  | finiteIntervalsNotUniformWidth =>
      exact finite_intervals_do_not_supply_a_common_width_bound
  | weightedSubensembleNotUnitTrace =>
      have witness := a_half_weight_subensemble_is_not_its_normalized_conditional_kernel
      exact ⟨⟨the_box_preparation_has_unit_trace, witness.1⟩, witness.2⟩
  | zeroWeightNotUnitTraceConditional =>
      have witness := a_zero_weight_selection_does_not_define_a_unit_trace_conditional
      exact ⟨⟨the_box_preparation_has_unit_trace, witness.1⟩, witness.2⟩
  | finiteGaussianNotExactErasure =>
      exact finite_gaussian_localization_is_not_exact_coordinate_erasure
  | exactErasureNotFiniteGaussian =>
      exact exact_erasure_does_not_satisfy_the_finite_gaussian_formula
  | namedEvolutionNotPrintedLocalizationFormulas =>
      exact named_modified_evolution_equation_does_not_supply_printed_localization_formulas
  | stochasticDynamicsNotSpontaneousLocalization =>
      exact stochastic_dynamics_does_not_imply_spontaneous_localization
  | statisticalMixtureNotDefinitePointerRecord =>
      exact statistical_mixture_does_not_by_itself_supply_a_measurement_record
  | rapidSuppressionNotExactEnergyConservation =>
      have witness := rapid_suppression_does_not_imply_exact_energy_conservation
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | constituentRateAdditionNotBranchDecorrelation =>
      have witness :=
        constituent_rate_addition_does_not_by_itself_supply_selected_branch_decorrelation
      exact ⟨witness.1, witness.2.2⟩
  | centerOfMassLocalizationNotInternalProtection =>
      exact center_of_mass_localization_does_not_by_itself_protect_internal_structure
  | definitePointerNotExhaustiveMeasurementAnalysis =>
      exact definite_pointer_record_does_not_make_measurement_analysis_exhaustive

theorem fidelity_certificate
    {T : GRWTypes}
    (context : SemanticContext T)
    (master : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .ensembleMasterEquation)
    (stochastic : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .individualStochasticProcess)
    (free : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .freeMacroscopicBehavior)
    (trajectory : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .trajectoryDescription)
    (amplification : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .constituentAmplification)
    (rigid : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .rigidBodyReduction)
    (parameters : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .parameterCalibration)
    (measurement : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .measurementReduction)
    (energy : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .energyAssessment)
    (classicalLimit : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .phaseSpaceClassicalLimit)
    (scope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scope) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | ensembleMasterEquation => exact master
  | individualStochasticProcess => exact stochastic
  | freeMacroscopicBehavior => exact free
  | trajectoryDescription => exact trajectory
  | constituentAmplification => exact amplification
  | rigidBodyReduction => exact rigid
  | parameterCalibration => exact parameters
  | measurementReduction => exact measurement
  | energyAssessment => exact energy
  | phaseSpaceClassicalLimit => exact classicalLimit
  | scope => exact scope

end Fidelity

end PhysicsLogic.Papers.GRW1986
