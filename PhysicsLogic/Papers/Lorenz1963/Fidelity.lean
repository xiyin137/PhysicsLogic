import PhysicsLogic.Papers.Lorenz1963.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Lorenz's 1963 Nonperiodic Flow

The reviewed ledgers separate mathematical instability, deterministic
finite-resolution prediction, finite-memory numerical recurrence, severe
three-mode truncation, evidence rather than a nonperiodicity proof, and
conditional atmospheric extrapolation.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Lorenz1963

open PhysicsLogic.Logic

namespace Fidelity

def centralNonperiodicInstabilityDependencySteps : List StepId :=
  [.deriveCentralInstability, .stateCentralSetup,
    .supplyCentralCalculations]

def noncentralNonuniformInstabilityDependencySteps : List StepId :=
  [.deriveNoncentralInstability, .stateNoncentralSetup,
    .supplyNoncentralCalculation]

def deterministicFinitePrecisionPredictionDependencySteps : List StepId :=
  [.derivePredictionLimit, .statePredictionSetup,
    .supplyTrajectoryDeterminism, .supplyDivergenceCalculation,
    .supplyPredictionBridge]

def boundedFiniteNumericalMethodDependencySteps : List StepId :=
  [.deriveMethodResult, .stateMethodSetup, .supplyMethodCalculations]

def severeThreeModeReductionDependencySteps : List StepId :=
  [.deriveReductionResult, .stateReductionSetup,
    .supplyReductionCalculation]

def qualifiedNonperiodicEvidenceDependencySteps : List StepId :=
  [.deriveEvidenceResult, .stateEvidenceSetup, .supplyEvidenceCalculation]

def conditionalAtmosphericForecastDependencySteps : List StepId :=
  [.deriveAtmosphericResult, .stateAtmosphericConditional,
    .stateAtmosphericQualifications]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .centralInstability,
     expectedSteps := centralNonperiodicInstabilityDependencySteps },
   { claim := .noncentralInstability,
     expectedSteps := noncentralNonuniformInstabilityDependencySteps },
   { claim := .predictionLimit,
     expectedSteps := deterministicFinitePrecisionPredictionDependencySteps },
   { claim := .methodResult,
     expectedSteps := boundedFiniteNumericalMethodDependencySteps },
   { claim := .reductionResult,
     expectedSteps := severeThreeModeReductionDependencySteps },
   { claim := .evidenceResult,
     expectedSteps := qualifiedNonperiodicEvidenceDependencySteps },
   { claim := .atmosphereResult,
     expectedSteps := conditionalAtmosphericForecastDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .centralInstability,
     expectedStatuses := [.paperDerivation] },
   { claim := .noncentralInstability,
     expectedStatuses := [.paperDerivation] },
   { claim := .predictionLimit,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .importedResult,
         .interpretiveInference] },
   { claim := .methodResult,
     expectedStatuses := [.paperDerivation] },
   { claim := .reductionResult,
     expectedStatuses := [.controlledApproximation, .paperDerivation] },
   { claim := .evidenceResult,
     expectedStatuses := [.interpretiveInference, .paperDerivation] },
   { claim := .atmosphereResult,
     expectedStatuses := [.interpretiveInference, .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .centralNonperiodicInstability, expectedRoutes := [] },
   { route := .noncentralNonuniformInstability, expectedRoutes := [] },
   { route := .finitePrecisionPrediction, expectedRoutes := [] },
   { route := .finiteNumericalMethod, expectedRoutes := [] },
   { route := .threeModeConvectionReduction, expectedRoutes := [] },
   { route := .qualifiedNumericalEvidence, expectedRoutes := [] },
   { route := .atmosphericForecastScope, expectedRoutes := [] }]

inductive BoundaryId where
  | finiteNumericalEvidenceNotContinuumNonperiodicity
  | threeModeTruncationNotStrongConvectionFidelity
  | printedThreeModeEquationsNotStrongConvectionFidelity
  | printedThreeModeEquationsNotOriginalConvectionEquations
  | originalConvectionNotMissingVerticalTemperatureMode
  | originalConvectionNotIncorrectBuoyancyBalance
  | originalConvectionNotIncorrectCriticalRayleighThreshold
  | sourceJacobianTraceNotOmittedThermalDecay
  | phaseVolumeContractionNotTrajectoryConvergence
  | conductionOnsetNotSteadyConvectionInstability
  | exactIdealizedReturnMapNotTotalMidpointContinuation
  | exactIdealizedReturnMapNotInjectiveDynamics
  | correctLeftReturnBranchNotReflectedRightBranch
  | exactSurrogateAndFiniteEvidenceNotContinuumNonperiodicity
  | deterministicFinitePrecisionDivergenceNotOnticIndeterminism
  | deterministicFinitePrecisionDivergenceNotTestedEnsembleAgreement
  | finiteModelInstabilityNotAtmosphericApplicability
  | instabilityNotExactForecastHorizon
deriving DecidableEq, Repr

open LorenzFramework.Countermodels

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .finiteNumericalEvidenceNotContinuumNonperiodicity =>
      PaperFidelity.Separates
        (FiniteNumericalEvidence finiteIrregularReportWithPeriodicContinuation)
        (ContinuumNonperiodicityProven
          finiteIrregularReportWithPeriodicContinuation)
  | .threeModeTruncationNotStrongConvectionFidelity =>
      PaperFidelity.Separates
        (ThreeModeTruncationSelected selectedInitialThreeModeReport)
        (StrongConvectionFidelity selectedInitialThreeModeReport)
  | .printedThreeModeEquationsNotStrongConvectionFidelity =>
      PaperFidelity.Separates
        (satisfiesThreeModeEquations selectedInitialThreeModeReport)
        (StrongConvectionFidelity selectedInitialThreeModeReport)
  | .printedThreeModeEquationsNotOriginalConvectionEquations =>
      PaperFidelity.Separates
        (satisfiesThreeModeEquations selectedInitialThreeModeReport)
        wrongBuoyancyWitness.EquationsAndFourierTruncationAt
  | .originalConvectionNotMissingVerticalTemperatureMode =>
      PaperFidelity.Separates
        sourceConvectionWitness.EquationsAndFourierTruncationAt
        missingVerticalFourierModeWitness.EquationsAndFourierTruncationAt
  | .originalConvectionNotIncorrectBuoyancyBalance =>
      PaperFidelity.Separates
        sourceConvectionWitness.EquationsAndFourierTruncationAt
        wrongBuoyancyWitness.EquationsAndFourierTruncationAt
  | .originalConvectionNotIncorrectCriticalRayleighThreshold =>
      PaperFidelity.Separates
        sourceConvectionWitness.EquationsAndFourierTruncationAt
        wrongCriticalRayleighWitness.EquationsAndFourierTruncationAt
  | .sourceJacobianTraceNotOmittedThermalDecay =>
      PaperFidelity.Separates
        sourceLinearizationWitness.LinearizedSteadyDynamicsAt
        (OmitsThermalDecayFromJacobianTraceAt sourceLinearizationWitness)
  | .phaseVolumeContractionNotTrajectoryConvergence =>
      PaperFidelity.Separates
        sourceLinearizationWitness.PhaseVolumeContractsAt
        sourceLinearizationWitness.SelectedTrajectorySeparationContractsAt
  | .conductionOnsetNotSteadyConvectionInstability =>
      PaperFidelity.Separates
        (CorrectInstabilityThresholdAt onsetWithoutSteadyInstabilityWitness ∧
          ConductionOnsetPassedAt onsetWithoutSteadyInstabilityWitness)
        (SteadyConvectionInstabilityPassedAt
          onsetWithoutSteadyInstabilityWitness)
  | .exactIdealizedReturnMapNotTotalMidpointContinuation =>
      PaperFidelity.Separates
        printedIdealizedReturnMapWitness.EquationThirtyFiveIdealizationAt
        (HasTotalMidpointContinuationAt printedIdealizedReturnMapWitness)
  | .exactIdealizedReturnMapNotInjectiveDynamics =>
      PaperFidelity.Separates
        printedIdealizedReturnMapWitness.EquationThirtyFiveIdealizationAt
        (InjectiveOnDefinedReturnValuesAt printedIdealizedReturnMapWitness)
  | .correctLeftReturnBranchNotReflectedRightBranch =>
      PaperFidelity.Separates
        (PrintedLeftReturnBranchAt wrongReflectedReturnBranchWitness)
        wrongReflectedReturnBranchWitness.EquationThirtyFiveIdealizationAt
  | .exactSurrogateAndFiniteEvidenceNotContinuumNonperiodicity =>
      PaperFidelity.Separates
        (printedIdealizedReturnMapWitness.EquationThirtyFiveIdealizationAt ∧
          FiniteNumericalEvidence finiteIrregularReportWithPeriodicContinuation)
        (ContinuumNonperiodicityProven
          finiteIrregularReportWithPeriodicContinuation)
  | .deterministicFinitePrecisionDivergenceNotOnticIndeterminism =>
      PaperFidelity.Separates
        (lorenzDeterministicPointFailureWithoutEnsembleEvidence.HasFiniteResolutionDivergenceAt ∧
          lorenzDeterministicPointFailureWithoutEnsembleEvidence.HasUniqueReferenceEvolutionAt)
        lorenzDeterministicPointFailureWithoutEnsembleEvidence.HasOnticIndeterminismAt
  | .deterministicFinitePrecisionDivergenceNotTestedEnsembleAgreement =>
      PaperFidelity.Separates
        (lorenzDeterministicPointFailureWithoutEnsembleEvidence.HasFiniteResolutionDivergenceAt ∧
          lorenzDeterministicPointFailureWithoutEnsembleEvidence.HasUniqueReferenceEvolutionAt)
        lorenzDeterministicPointFailureWithoutEnsembleEvidence.HasTestedEnsembleAgreementAt
  | .finiteModelInstabilityNotAtmosphericApplicability =>
      PaperFidelity.Separates
        (FiniteModelInstabilityObserved
          finiteInstabilityWithOpenAtmosphericScope)
        (AtmosphericApplicabilityEstablished
          finiteInstabilityWithOpenAtmosphericScope)
  | .instabilityNotExactForecastHorizon =>
      PaperFidelity.Separates
        (FiniteModelInstabilityObserved
          finiteInstabilityWithOpenAtmosphericScope)
        (ExactForecastHorizonIdentified
          finiteInstabilityWithOpenAtmosphericScope)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | finiteNumericalEvidenceNotContinuumNonperiodicity =>
      exact finite_numerical_evidence_does_not_prove_continuum_nonperiodicity
  | threeModeTruncationNotStrongConvectionFidelity =>
      exact a_three_mode_truncation_does_not_establish_strong_convection_fidelity
  | printedThreeModeEquationsNotStrongConvectionFidelity =>
      exact equations_twenty_five_to_twenty_seven_do_not_supply_strong_convection_fidelity
  | printedThreeModeEquationsNotOriginalConvectionEquations =>
      exact three_mode_equations_do_not_supply_original_convection_equations
  | originalConvectionNotMissingVerticalTemperatureMode =>
      exact omitting_vertical_temperature_mode_violates_source_fourier_truncation
  | originalConvectionNotIncorrectBuoyancyBalance =>
      exact incorrect_buoyancy_balance_violates_original_convection_equation
  | originalConvectionNotIncorrectCriticalRayleighThreshold =>
      exact incorrect_critical_rayleigh_value_violates_original_onset_formula
  | sourceJacobianTraceNotOmittedThermalDecay =>
      exact original_jacobian_trace_requires_the_temperature_decay_channel
  | phaseVolumeContractionNotTrajectoryConvergence =>
      exact selected_phase_volume_contracts_while_trajectory_separation_grows
  | conductionOnsetNotSteadyConvectionInstability =>
      exact conduction_onset_does_not_imply_convective_steady_state_instability
  | exactIdealizedReturnMapNotTotalMidpointContinuation =>
      exact exact_source_return_map_does_not_supply_a_midpoint_continuation
  | exactIdealizedReturnMapNotInjectiveDynamics =>
      exact exact_source_return_map_is_not_injective_on_defined_values
  | correctLeftReturnBranchNotReflectedRightBranch =>
      exact correct_left_return_branch_does_not_determine_the_reflected_branch
  | exactSurrogateAndFiniteEvidenceNotContinuumNonperiodicity =>
      exact exact_surrogate_and_finite_evidence_do_not_prove_flow_nonperiodicity
  | deterministicFinitePrecisionDivergenceNotOnticIndeterminism =>
      obtain ⟨divergence, unique, notIndeterminism, _notEnsemble⟩ :=
        lorenz_realizes_shared_deterministic_point_and_open_ensemble_boundary
      exact ⟨⟨divergence, unique⟩, notIndeterminism⟩
  | deterministicFinitePrecisionDivergenceNotTestedEnsembleAgreement =>
      obtain ⟨divergence, unique, _notIndeterminism, notEnsemble⟩ :=
        lorenz_realizes_shared_deterministic_point_and_open_ensemble_boundary
      exact ⟨⟨divergence, unique⟩, notEnsemble⟩
  | finiteModelInstabilityNotAtmosphericApplicability =>
      exact finite_model_instability_does_not_establish_atmospheric_applicability
  | instabilityNotExactForecastHorizon =>
      exact instability_does_not_identify_an_exact_forecast_horizon

theorem fidelity_certificate
    {T : LorenzTypes}
    (context : SemanticContext T)
    (central : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .centralNonperiodicInstability)
    (noncentral : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .noncentralNonuniformInstability)
    (prediction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finitePrecisionPrediction)
    (method : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteNumericalMethod)
    (reduction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .threeModeConvectionReduction)
    (evidence : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedNumericalEvidence)
    (atmosphere : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .atmosphericForecastScope) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | centralNonperiodicInstability => exact central
  | noncentralNonuniformInstability => exact noncentral
  | finitePrecisionPrediction => exact prediction
  | finiteNumericalMethod => exact method
  | threeModeConvectionReduction => exact reduction
  | qualifiedNumericalEvidence => exact evidence
  | atmosphericForecastScope => exact atmosphere

end Fidelity

end PhysicsLogic.Papers.Lorenz1963
