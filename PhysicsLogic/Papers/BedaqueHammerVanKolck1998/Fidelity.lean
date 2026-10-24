import PhysicsLogic.Papers.BedaqueHammerVanKolck1998.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Bedaque-Hammer-van Kolck 1998

The full ledgers distinguish large-scattering-length resummation,
intermediate-momentum asymptotics, cutoff sensitivity of pairwise forces,
the printed log-periodic sine-ratio counterterm, phase-locked cutoff
independence, one-datum prediction, numerical checks, bound-state scope,
and the qualified triton extension.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.BedaqueHammerVanKolck1998

open PhysicsLogic.Logic

namespace Fidelity

open ThreeBodyRenormalizationFramework.Countermodels
open OriginalThreeBodySourceReadout.Countermodels
open DressedTwoBodyFormulaReadout.Countermodels

def resummationResultDependencySteps : List StepId :=
  [.deriveResummation, .stateLargeLengthSetup, .supplyResummationCalculation]

def cutoffObstructionDependencySteps : List StepId :=
  [.deriveCutoffObstruction, .deriveResummation, .stateLargeLengthSetup,
    .supplyResummationCalculation, .supplyThreeBodyEquation,
    .supplyAsymptoticCalculation]

def sharedPairwiseInsufficiencyDependencySteps : List StepId :=
  [.realizeSharedPairwiseInsufficiency, .deriveCutoffObstruction,
    .deriveResummation, .stateLargeLengthSetup, .supplyResummationCalculation,
    .supplyThreeBodyEquation, .supplyAsymptoticCalculation]

def runningFormulaDependencySteps : List StepId :=
  [.deriveEquationHRunningFormula, .deriveCutoffObstruction,
    .deriveResummation, .stateLargeLengthSetup, .supplyResummationCalculation,
    .supplyThreeBodyEquation, .supplyAsymptoticCalculation,
    .supplyRunningCalculation]

def runningCountertermDependencySteps : List StepId :=
  [.deriveRunningCounterterm, .deriveCutoffObstruction, .deriveResummation,
    .stateLargeLengthSetup, .supplyResummationCalculation,
    .supplyThreeBodyEquation, .supplyAsymptoticCalculation,
    .supplyRunningCalculation, .deriveEquationHRunningFormula]

def cutoffIndependentResultDependencySteps : List StepId :=
  [.deriveCutoffIndependentPredictions, .deriveRunningCounterterm,
    .deriveCutoffObstruction, .deriveResummation, .stateLargeLengthSetup,
    .supplyResummationCalculation, .supplyThreeBodyEquation,
    .supplyAsymptoticCalculation, .supplyRunningCalculation,
    .deriveEquationHRunningFormula, .supplyCancellationCalculation]

def sharedRenormalizationDependencySteps : List StepId :=
  [.realizeSharedRenormalization, .deriveCutoffIndependentPredictions,
    .deriveRunningCounterterm, .deriveCutoffObstruction, .deriveResummation,
    .stateLargeLengthSetup, .supplyResummationCalculation,
    .supplyThreeBodyEquation, .supplyAsymptoticCalculation,
    .supplyRunningCalculation, .deriveEquationHRunningFormula,
    .supplyCancellationCalculation]

def predictiveResultDependencySteps : List StepId :=
  [.derivePredictiveResult, .deriveCutoffIndependentPredictions,
    .deriveRunningCounterterm, .deriveCutoffObstruction, .deriveResummation,
    .stateLargeLengthSetup, .supplyResummationCalculation,
    .supplyThreeBodyEquation, .supplyAsymptoticCalculation,
    .supplyRunningCalculation, .deriveEquationHRunningFormula,
    .supplyCancellationCalculation, .fitThreeBodyDatum,
    .supplyPredictionCalculation, .supplyNumericalCheck]

def boundResultDependencySteps : List StepId :=
  [.deriveBoundResult, .deriveCutoffIndependentPredictions,
    .deriveRunningCounterterm, .deriveCutoffObstruction, .deriveResummation,
    .stateLargeLengthSetup, .supplyResummationCalculation,
    .supplyThreeBodyEquation, .supplyAsymptoticCalculation,
    .supplyRunningCalculation, .deriveEquationHRunningFormula,
    .supplyCancellationCalculation, .supplyBoundCalculation]

def tritonEstimateDependencySteps : List StepId :=
  [.inferTritonEstimate, .deriveBoundResult,
    .deriveCutoffIndependentPredictions, .deriveRunningCounterterm,
    .deriveCutoffObstruction, .deriveResummation, .stateLargeLengthSetup,
    .supplyResummationCalculation, .supplyThreeBodyEquation,
    .supplyAsymptoticCalculation, .supplyRunningCalculation,
    .deriveEquationHRunningFormula, .supplyCancellationCalculation,
    .supplyBoundCalculation, .stateFermionicSimilarity,
    .stateScopeInterpretation]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .largeLengthSetup, expectedSteps := [.stateLargeLengthSetup] },
   { claim := .resummationCalculation, expectedSteps := [.supplyResummationCalculation] },
   { claim := .resummationResult, expectedSteps := resummationResultDependencySteps },
   { claim := .threeBodyEquation, expectedSteps := [.supplyThreeBodyEquation] },
   { claim := .asymptoticCalculation, expectedSteps := [.supplyAsymptoticCalculation] },
   { claim := .cutoffObstruction, expectedSteps := cutoffObstructionDependencySteps },
   { claim := .sharedPairwiseInsufficiency, expectedSteps := sharedPairwiseInsufficiencyDependencySteps },
   { claim := .runningCalculation, expectedSteps := [.supplyRunningCalculation] },
   { claim := .runningFormula, expectedSteps := runningFormulaDependencySteps },
   { claim := .runningCounterterm, expectedSteps := runningCountertermDependencySteps },
   { claim := .cancellationCalculation, expectedSteps := [.supplyCancellationCalculation] },
   { claim := .cutoffIndependentResult, expectedSteps := cutoffIndependentResultDependencySteps },
   { claim := .sharedRenormalization, expectedSteps := sharedRenormalizationDependencySteps },
   { claim := .fittedDatum, expectedSteps := [.fitThreeBodyDatum] },
   { claim := .predictionCalculation, expectedSteps := [.supplyPredictionCalculation] },
   { claim := .numericalCheck, expectedSteps := [.supplyNumericalCheck] },
   { claim := .predictiveResult, expectedSteps := predictiveResultDependencySteps },
   { claim := .boundCalculation, expectedSteps := [.supplyBoundCalculation] },
   { claim := .boundResult, expectedSteps := boundResultDependencySteps },
   { claim := .heliumInput, expectedSteps := [.stateHeliumInput] },
   { claim := .fermionicSimilarity, expectedSteps := [.stateFermionicSimilarity] },
   { claim := .scopeInterpretation, expectedSteps := [.stateScopeInterpretation] },
   { claim := .tritonEstimate, expectedSteps := tritonEstimateDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .largeLengthSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .resummationCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .resummationResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .threeBodyEquation,
     expectedStatuses := [.paperDerivation] },
   { claim := .asymptoticCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .cutoffObstruction,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .sharedPairwiseInsufficiency,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .runningCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .runningFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .runningCounterterm,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .cancellationCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .cutoffIndependentResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
                           .controlledApproximation] },
   { claim := .sharedRenormalization,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
                           .controlledApproximation] },
   { claim := .fittedDatum,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .predictionCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .numericalCheck,
     expectedStatuses := [.paperDerivation] },
   { claim := .predictiveResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
                           .controlledApproximation] },
   { claim := .boundCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .boundResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
                           .controlledApproximation] },
   { claim := .heliumInput,
     expectedStatuses := [.importedResult] },
   { claim := .fermionicSimilarity,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .scopeInterpretation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .tritonEstimate,
     expectedStatuses := [.interpretiveInference, .paperDerivation,
                           .physicalPrinciple, .controlledApproximation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .largeLengthResummation,
     expectedRoutes := [] },
   { route := .cutoffObstruction,
     expectedRoutes := [.largeLengthResummation] },
   { route := .runningRenormalization,
     expectedRoutes := [.cutoffObstruction] },
   { route := .oneDatumPrediction,
     expectedRoutes := [.runningRenormalization] },
   { route := .boundStateScope,
     expectedRoutes := [.runningRenormalization] }]

inductive BoundaryId where
  | principalSquareRootNotRetardedBoundary
  | auxiliaryPropagatorNotPhysicalAmplitude
  | inverseScatteringScaleNotIntermediateWindow
  | matchedRunningFormulaNotPhaseLockedPrediction
  | calibratedUniqueRemedyNotRunningCountertermControl
  | namedRunningFormulaNotPrintedSineRatio
  | calibratedPredictionNotEmpiricalAgreement
  | empiricalDisagreementNotEmpiricalAgreement
  | reportedThresholdNotExactCriticalFormula
  | reportedExponentNotBosonicCalculation
  | bosonicWeightsNotProtectedQuartetForce
  | bosonicEquationNotNuclearDoublet
  | twoBodyLengthNotIndependentThreeBodyDatum
  | fittedDatumNotPredictedEffectiveRange
  | positiveLengthNotNegativeShallowBinding
  | oneDatumNotAllBoundStatesControlled
  | heliumLengthsNotExactFittedRatio
  | heliumRangeNotExactUnroundedPrediction
  | heliumApplicationNotDirectTritonDerivation
  | phasePeriodicityNotNonconstantRunning
  | totalizedPoleValueNotAdmissibleRunning
  | reportedImaginaryPairNotExactCharacteristicRoot
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .principalSquareRootNotRetardedBoundary =>
      PaperFidelity.Separates RetardedUnitMomentumBoundaryAt
        PrincipalCutValueHasRetardedSign
  | .auxiliaryPropagatorNotPhysicalAmplitude =>
      PaperFidelity.Separates
        (unnormalizedDressedControl.DressedPropagatorAt ())
        (unnormalizedDressedControl.LeadingEffectiveRangeRecoveredAt ())
  | .inverseScatteringScaleNotIntermediateWindow =>
      PaperFidelity.Separates
        inverseScaleWithoutAsymptoticWindow.AtInverseScatteringLengthOrder
        inverseScaleWithoutAsymptoticWindow.InIntermediateAsymptoticWindow
  | .matchedRunningFormulaNotPhaseLockedPrediction =>
      PaperFidelity.Separates
        formulaWithoutPhaseLock.RunningFormulaMatching
        formulaWithoutPhaseLock.PhaseLockedTwoCutoffAgreement
  | .calibratedUniqueRemedyNotRunningCountertermControl =>
      PaperFidelity.Separates
        (bedaqueCountertermWithoutPhaseLockReadout.HasCalibratedPairwiseObstructionAt ∧
          bedaqueCountertermWithoutPhaseLockReadout.HasUniqueSelectedRemedyAt ∧
          formulaWithoutPhaseLock.RunningFormulaMatching)
        bedaqueCountertermWithoutPhaseLockReadout.HasRunningCountertermControlAt
  | .namedRunningFormulaNotPrintedSineRatio =>
      PaperFidelity.Separates
        (hasNamedRunningFormula wrongEquationHModel)
        (retainsEquationHSineRatio wrongEquationHModel)
  | .calibratedPredictionNotEmpiricalAgreement =>
      PaperFidelity.Separates
        (bedaquePostCalibrationPredictionModel.MatchesEmpiricalBoundaryAt
          bedaquePostCalibrationEmpiricalReadout)
        bedaquePostCalibrationEmpiricalReadout.HasEmpiricalAgreementAt
  | .empiricalDisagreementNotEmpiricalAgreement =>
      PaperFidelity.Separates
        bedaquePostCalibrationEmpiricalReadout.HasEmpiricalDisagreementAt
        bedaquePostCalibrationEmpiricalReadout.HasEmpiricalAgreementAt
  | .reportedThresholdNotExactCriticalFormula =>
      PaperFidelity.Separates
        (ReportedCriticalThresholdRetainedAt
          zeroExactThresholdWithReportedApproximationReadout)
        (OriginalThreeBodySourceReadout.OriginalCriticalStatisticsThresholdAt
          zeroExactThresholdWithReportedApproximationReadout)
  | .reportedExponentNotBosonicCalculation =>
      PaperFidelity.Separates
        (ReportedPositiveExponentRetainedAt
          fermionicCalculationMistakenForBosonicSourceReadout)
        (OriginalThreeBodySourceReadout.OriginalChannelClassificationAt
          fermionicCalculationMistakenForBosonicSourceReadout)
  | .bosonicWeightsNotProtectedQuartetForce =>
      PaperFidelity.Separates
        (BosonicStatisticsWeightsRetainedAt
          protectedQuartetAssignedLeadingForceReadout)
        (OriginalThreeBodySourceReadout.OriginalChannelClassificationAt
          protectedQuartetAssignedLeadingForceReadout)
  | .bosonicEquationNotNuclearDoublet =>
      PaperFidelity.Separates
        (BosonicStatisticsWeightsRetainedAt
          nuclearDoubletCollapsedToSingleBosonicEquationReadout)
        (OriginalThreeBodySourceReadout.OriginalChannelClassificationAt
          nuclearDoubletCollapsedToSingleBosonicEquationReadout)
  | .twoBodyLengthNotIndependentThreeBodyDatum =>
      PaperFidelity.Separates
        (PositiveTwoBodyScatteringLengthRetainedAt
          missingIndependentThreeBodyDatumReadout)
        (OriginalThreeBodySourceReadout.OriginalOneDatumCalibrationAt
          missingIndependentThreeBodyDatumReadout)
  | .fittedDatumNotPredictedEffectiveRange =>
      PaperFidelity.Separates
        (OneIndependentThreeBodyDatumRetainedAt
          calibratedDatumMistakenForPredictedEffectiveRangeReadout)
        (OriginalThreeBodySourceReadout.OriginalPredictedEffectiveRangeAt
          calibratedDatumMistakenForPredictedEffectiveRangeReadout)
  | .positiveLengthNotNegativeShallowBinding =>
      PaperFidelity.Separates
        (PositiveTwoBodyScatteringLengthRetainedAt
          wrongSignedShallowBindingEnergyReadout)
        (OriginalThreeBodySourceReadout.OriginalShallowBoundStateAt
          wrongSignedShallowBindingEnergyReadout)
  | .oneDatumNotAllBoundStatesControlled =>
      PaperFidelity.Separates
        (OneIndependentThreeBodyDatumRetainedAt
          allCandidateBoundStatesClaimedControlledReadout)
        (OriginalThreeBodySourceReadout.OriginalShallowBoundStateAt
          allCandidateBoundStatesClaimedControlledReadout)
  | .heliumLengthsNotExactFittedRatio =>
      PaperFidelity.Separates
        (ReportedHeliumScatteringLengthsRetainedAt
          heliumFittedRatioResidualErasedReadout)
        (OriginalThreeBodySourceReadout.OriginalHeliumApplicationAt
          heliumFittedRatioResidualErasedReadout)
  | .heliumRangeNotExactUnroundedPrediction =>
      PaperFidelity.Separates
        (ReportedHeliumEffectiveRangeRetainedAt
          heliumEffectiveRangeResidualErasedReadout)
        (OriginalThreeBodySourceReadout.OriginalHeliumApplicationAt
          heliumEffectiveRangeResidualErasedReadout)
  | .heliumApplicationNotDirectTritonDerivation =>
      PaperFidelity.Separates
        (ReportedHeliumEffectiveRangeRetainedAt
          tritonDirectlyDerivedFromBosonicEquationReadout)
        (OriginalThreeBodySourceReadout.OriginalHeliumApplicationAt
          tritonDirectlyDerivedFromBosonicEquationReadout)
  | .phasePeriodicityNotNonconstantRunning =>
      PaperFidelity.Separates
        frozenButPeriodicForceReadout.HasPositivePiPeriodicForce
        frozenButPeriodicForceReadout.HasNonconstantOriginalForce
  | .totalizedPoleValueNotAdmissibleRunning =>
      PaperFidelity.Separates
        totalizedRunningForceAtPoleReadout.HasTotalizedSineRatioValue
        totalizedRunningForceAtPoleReadout.IsAdmissibleNonpole
  | .reportedImaginaryPairNotExactCharacteristicRoot =>
      PaperFidelity.Separates
        reportedPairWithZeroCandidateRootReadout.RetainsReportedImaginaryPair
        reportedPairWithZeroCandidateRootReadout.HasExactPositiveCharacteristicRoot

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
  | principalSquareRootNotRetardedBoundary =>
      exact principal_square_root_on_the_cut_is_not_the_retarded_boundary
  | auxiliaryPropagatorNotPhysicalAmplitude =>
      exact auxiliary_propagator_alone_is_not_the_physical_amplitude
  | inverseScatteringScaleNotIntermediateWindow =>
      exact inverse_scattering_length_momentum_does_not_supply_asymptotic_window
  | matchedRunningFormulaNotPhaseLockedPrediction =>
      exact running_formula_matching_does_not_supply_phase_locked_two_cutoff_agreement
  | calibratedUniqueRemedyNotRunningCountertermControl =>
      have witness := bedaque_realizes_shared_three_body_remedy_boundary
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1⟩, witness.2.2.2.1⟩
  | namedRunningFormulaNotPrintedSineRatio =>
      exact named_running_formula_does_not_supply_equation_h_sine_ratio
  | calibratedPredictionNotEmpiricalAgreement =>
      have witness := bedaque_realizes_shared_post_calibration_empirical_boundary
      exact ⟨witness.1, witness.2.2⟩
  | empiricalDisagreementNotEmpiricalAgreement =>
      have witness := bedaque_realizes_shared_post_calibration_empirical_boundary
      exact ⟨witness.2.1, witness.2.2⟩
  | reportedThresholdNotExactCriticalFormula =>
      exact reported_threshold_does_not_supply_exact_critical_statistics_formula
  | reportedExponentNotBosonicCalculation =>
      exact reported_imaginary_exponent_does_not_identify_bosonic_calculation
  | bosonicWeightsNotProtectedQuartetForce =>
      exact bosonic_statistics_do_not_require_leading_force_in_protected_quartet
  | bosonicEquationNotNuclearDoublet =>
      exact bosonic_equation_does_not_equal_coupled_nuclear_doublet_equations
  | twoBodyLengthNotIndependentThreeBodyDatum =>
      exact large_two_body_scattering_length_does_not_fix_three_body_datum
  | fittedDatumNotPredictedEffectiveRange =>
      exact fitted_three_body_datum_does_not_equal_predicted_effective_range
  | positiveLengthNotNegativeShallowBinding =>
      exact positive_scattering_length_does_not_allow_negative_shallow_binding
  | oneDatumNotAllBoundStatesControlled =>
      exact one_fitted_datum_does_not_control_every_candidate_bound_state
  | heliumLengthsNotExactFittedRatio =>
      exact printed_helium_scattering_lengths_require_nonzero_rounding_residual
  | heliumRangeNotExactUnroundedPrediction =>
      exact printed_helium_effective_range_requires_nonzero_rounding_residual
  | heliumApplicationNotDirectTritonDerivation =>
      exact helium_application_does_not_directly_derive_triton_binding
  | phasePeriodicityNotNonconstantRunning =>
      exact discrete_periodicity_alone_does_not_supply_nonconstant_running
  | totalizedPoleValueNotAdmissibleRunning =>
      exact totalized_running_force_at_pole_is_not_physically_admissible
  | reportedImaginaryPairNotExactCharacteristicRoot =>
      exact reported_imaginary_pair_does_not_supply_exact_characteristic_root

theorem fidelity_certificate
    {T : ThreeBodyTypes}
    (context : SemanticContext T)
    (resummation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .largeLengthResummation)
    (obstruction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .cutoffObstruction)
    (renormalization : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .runningRenormalization)
    (prediction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .oneDatumPrediction)
    (boundState : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .boundStateScope) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | largeLengthResummation => exact resummation
  | cutoffObstruction => exact obstruction
  | runningRenormalization => exact renormalization
  | oneDatumPrediction => exact prediction
  | boundStateScope => exact boundState

end Fidelity

namespace SemanticContext

theorem certified_resummation_retains_actual_elastic_two_body_amplitude
    {T : ThreeBodyTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .largeLengthResummation) :
    context.framework.twoBodyFormulaReadout.DressedPropagatorAt
        context.framework.onShellMomentum ∧
      PhysicsLogic.Framework.ElasticSWave.NonvacuousElasticSWaveAt
        (-context.framework.twoBodyFormulaReadout.scatteringLength⁻¹)
        (context.framework.twoBodyFormulaReadout.momentumValueAt
          context.framework.onShellMomentum)
        (context.framework.twoBodyFormulaReadout.reducedAmplitudeValueAt
          context.framework.onShellMomentum) := by
  have result : context.interpretAtom .establishedResummation :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .largeLengthResummation .resummationResult (.atom .establishedResummation) certificate
      (by change ClaimId.resummationResult ∈ resummationRoute.outputs; decide) (by rfl)
  exact context.resummation_atom_retains_actual_elastic_two_body_amplitude result

end SemanticContext

end PhysicsLogic.Papers.BedaqueHammerVanKolck1998
