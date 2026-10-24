import PhysicsLogic.Papers.LandauDamping1946.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Landau Damping 1946

The independent ledgers preserve collisionless initial-value evolution,
analytic continuation, collective-field damping, initial-data regularity,
retarded half-space response, and qualified penetration asymptotics.
Countermodels prevent damping, determinism, causality, and contour selection
from being conflated.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.LandauDamping1946

open PhysicsLogic.Logic

namespace Fidelity

def dampingDependencySteps : List StepId :=
  [.deriveDampingResult, .deriveAnalyticResult, .deriveInitialResult,
    .deriveNormalResult, .stateCollisionlessSetup, .assessNormalModes,
    .supplyLaplaceCalculation, .stateEntireDatum,
    .supplyAnalyticCalculation, .supplyDampingCalculation]

def regularityDependencySteps : List StepId :=
  [.deriveRegularityResult, .deriveDampingResult, .deriveAnalyticResult,
    .deriveInitialResult, .deriveNormalResult, .stateCollisionlessSetup,
    .assessNormalModes, .supplyLaplaceCalculation, .stateEntireDatum,
    .supplyAnalyticCalculation, .supplyDampingCalculation,
    .supplyRegularityCalculation]

def penetrationDependencySteps : List StepId :=
  [.derivePenetrationResult, .deriveCausalResult, .stateHalfSpaceSetup,
    .supplyCausalCalculation, .supplyPenetrationCalculation,
    .retainGeneralNumericalScope]

def completeResultDependencySteps : List StepId :=
  [.assembleCompleteResult, .deriveNormalResult, .stateCollisionlessSetup,
    .assessNormalModes, .deriveInitialResult, .supplyLaplaceCalculation,
    .deriveAnalyticResult, .stateEntireDatum, .supplyAnalyticCalculation,
    .deriveDampingResult, .supplyDampingCalculation, .deriveLongWaveResult,
    .stateLongWaveSetup, .importVlasovFrequency, .supplyLongWaveCalculation,
    .deriveShortWaveResult, .stateShortWaveSetup, .supplyShortWaveCalculation,
    .deriveRegularityResult, .supplyRegularityCalculation,
    .deriveCausalResult, .stateHalfSpaceSetup, .supplyCausalCalculation,
    .derivePenetrationResult, .supplyPenetrationCalculation,
    .retainGeneralNumericalScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .dampingResult, expectedSteps := dampingDependencySteps },
   { claim := .regularityResult, expectedSteps := regularityDependencySteps },
   { claim := .penetrationResult,
     expectedSteps := penetrationDependencySteps },
   { claim := .completeResult,
     expectedSteps := completeResultDependencySteps },
   { claim := .causalResult,
     expectedSteps :=
       [.deriveCausalResult, .stateHalfSpaceSetup, .supplyCausalCalculation] },
   { claim := .normalResult,
     expectedSteps :=
       [.deriveNormalResult, .stateCollisionlessSetup, .assessNormalModes] },
   { claim := .longResult,
     expectedSteps :=
       [.deriveLongWaveResult, .deriveDampingResult, .deriveAnalyticResult,
        .deriveInitialResult, .deriveNormalResult, .stateCollisionlessSetup,
        .assessNormalModes, .supplyLaplaceCalculation, .stateEntireDatum,
        .supplyAnalyticCalculation, .supplyDampingCalculation, .stateLongWaveSetup,
        .importVlasovFrequency, .supplyLongWaveCalculation] },
   { claim := .analyticResult,
     expectedSteps :=
       [.deriveAnalyticResult, .deriveInitialResult, .deriveNormalResult,
        .stateCollisionlessSetup, .assessNormalModes, .supplyLaplaceCalculation,
        .stateEntireDatum, .supplyAnalyticCalculation] },
   { claim := .shortResult,
     expectedSteps :=
       [.deriveShortWaveResult, .deriveDampingResult, .deriveAnalyticResult,
        .deriveInitialResult, .deriveNormalResult, .stateCollisionlessSetup,
        .assessNormalModes, .supplyLaplaceCalculation, .stateEntireDatum,
        .supplyAnalyticCalculation, .supplyDampingCalculation, .stateShortWaveSetup,
        .supplyShortWaveCalculation] },
   { claim := .separationResult,
     expectedSteps :=
       [.deriveFieldDistributionSeparation, .deriveDampingResult, .deriveAnalyticResult,
        .deriveInitialResult, .deriveNormalResult, .stateCollisionlessSetup,
        .assessNormalModes, .supplyLaplaceCalculation, .stateEntireDatum,
        .supplyAnalyticCalculation, .supplyDampingCalculation, .deriveRegularityResult,
        .supplyRegularityCalculation] },
   { claim := .initialResult,
     expectedSteps :=
       [.deriveInitialResult, .deriveNormalResult, .stateCollisionlessSetup,
        .assessNormalModes, .supplyLaplaceCalculation] }
  ]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .dampingResult,
     expectedStatuses :=
       [.logicalRule, .physicalPrinciple, .paperDerivation,
         .deformationArgument] },
   { claim := .regularityResult,
     expectedStatuses :=
       [.logicalRule, .physicalPrinciple, .paperDerivation,
         .deformationArgument] },
   { claim := .penetrationResult,
     expectedStatuses :=
       [.logicalRule, .physicalPrinciple, .deformationArgument,
         .controlledApproximation, .deferredCalculation] },
   { claim := .completeResult,
     expectedStatuses :=
       [.logicalRule, .physicalPrinciple, .paperDerivation,
         .deformationArgument, .controlledApproximation, .importedResult,
         .deferredCalculation] },
   { claim := .causalResult,
     expectedStatuses :=
       [.logicalRule, .physicalPrinciple, .deformationArgument] },
   { claim := .normalResult,
     expectedStatuses :=
       [.logicalRule, .physicalPrinciple, .paperDerivation] },
   { claim := .longResult,
     expectedStatuses :=
       [.logicalRule, .physicalPrinciple, .paperDerivation, .deformationArgument,
        .controlledApproximation, .importedResult] },
   { claim := .analyticResult,
     expectedStatuses :=
       [.logicalRule, .physicalPrinciple, .paperDerivation, .deformationArgument] },
   { claim := .shortResult,
     expectedStatuses :=
       [.logicalRule, .physicalPrinciple, .paperDerivation, .deformationArgument,
        .controlledApproximation] },
   { claim := .separationResult,
     expectedStatuses :=
       [.logicalRule, .physicalPrinciple, .paperDerivation, .deformationArgument] },
   { claim := .initialResult,
     expectedStatuses :=
       [.logicalRule, .physicalPrinciple, .paperDerivation] }
  ]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .normalModeInsufficiency, expectedRoutes := [] },
   { route := .initialValueSolution,
     expectedRoutes := [.normalModeInsufficiency] },
   { route := .analyticContinuation,
     expectedRoutes := [.initialValueSolution] },
   { route := .collectiveFieldDamping,
     expectedRoutes := [.analyticContinuation] },
   { route := .longWavelength,
     expectedRoutes := [.collectiveFieldDamping] },
   { route := .shortWavelength,
     expectedRoutes := [.collectiveFieldDamping] },
   { route := .regularityAndDistribution,
     expectedRoutes := [.collectiveFieldDamping, .initialValueSolution] },
   { route := .causalHalfSpace, expectedRoutes := [] },
   { route := .penetrationAsymptotics,
     expectedRoutes := [.causalHalfSpace] },
   { route := .completeAssessment,
     expectedRoutes :=
       [.normalModeInsufficiency, .initialValueSolution,
         .analyticContinuation, .collectiveFieldDamping, .longWavelength,
         .shortWavelength, .regularityAndDistribution, .causalHalfSpace,
         .penetrationAsymptotics] }]

inductive BoundaryId where
  | futureSupportNotActualLaplaceIntegral
  | analyticContinuationNotTimeIntegral
  | symmetricInverseLimitNotEndpointValue
  | symmetricContourLimitNotAbsoluteIntegrability
  | oneLaplaceSampleNotHistory
  | selectedFourierModeNotCompletePhysicalState
  | zeroWavePoissonNotPotentialUniqueness
  | controlledFrequencyApproximationNotExactAgreement
  | oddPhaseCongruenceNotPrincipalBranch
  | coarseShortWavePointNotDecrementDominance
  | unboundedRatesNotEventualDominance
  | smallExtrapolatedRateNotLongWaveValidity
  | entireFunctionNotActualInitialMarginal
  | positiveScaleLabelsNotCalibratedMaxwellian
  | nearbyDecayRateNotExactFieldEnvelope
  | denominatorZeroNotUncancelledResidue
  | denominatorZeroNotMarginalNondecay
  | linearizedSolutionNotExactNonlinearSolution
  | dielectricSignNotNegativeFrequencyResponse
  | dielectricSignNotPositiveFrequencyResponse
  | dielectricResponseNotBulkFieldBoundary
  | dielectricResponseNotZeroModeKernelIdentity
  | positiveWaveBypassNotSignDependentContour
  | stretchedAttenuationNameNotTwoThirdsExponent
  | positiveSpatialDecrementNotResonanceOscillation
  | approximateNegativeProfileNotExactWallField
  | approximatePositiveProfileNotExactWallField
  | collectiveFieldDampingNotDistributionDamping
  | shortWaveGrowthNotDecrementDominance
  | shortWaveDominanceNotPrintedEquations
  | smoothDatumDampingNotNonsmoothDatumDamping
  | nonsmoothSingularityNotMovingVelocityPole
  | uniqueForwardEvolutionNotRetardedResponse
  | forwardExistenceNotDeterminism
  | resonantIntegralNotUniqueContourPrescription
deriving DecidableEq, Repr

open PlasmaFramework

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .futureSupportNotActualLaplaceIntegral =>
      PaperFidelity.Separates
        (OperationalIntegrals.FutureSupportedFunctionalAt OperationalIntegrals.zeroTimeFunctional ∧
          OperationalIntegrals.LaplaceExistsAt (OperationalIntegrals.ballisticPhase 0) 1)
        (OperationalIntegrals.zeroTimeFunctional
            (OperationalIntegrals.laplaceIntegrand (OperationalIntegrals.ballisticPhase 0) 1) =
          OperationalIntegrals.laplaceValue (OperationalIntegrals.ballisticPhase 0) 1)
  | .analyticContinuationNotTimeIntegral =>
      PaperFidelity.Separates
        ((∀ parameter : Complex, 0 < parameter.re ->
          OperationalIntegrals.LaplaceExistsAt (OperationalIntegrals.ballisticPhase 0) parameter ∧
            OperationalIntegrals.laplaceValue (OperationalIntegrals.ballisticPhase 0) parameter = 1 / parameter) ∧
          AnalyticAt Complex (fun parameter : Complex => 1 / parameter) (-1) ∧
            (1 / (-1 : Complex)) = -1)
        (OperationalIntegrals.LaplaceExistsAt (OperationalIntegrals.ballisticPhase 0) (-1))
  | .symmetricInverseLimitNotEndpointValue =>
      PaperFidelity.Separates
        (OperationalIntegrals.FiniteContourIntegrableAt (fun parameter => 1 / parameter) 1 0 ∧
          Filter.Tendsto (OperationalIntegrals.bromwichApproximation (fun parameter => 1 / parameter) 1 0)
            Filter.atTop (nhds (1 / 2 : Complex)) ∧ OperationalIntegrals.ballisticPhase 0 0 = 1)
        (Filter.Tendsto (OperationalIntegrals.bromwichApproximation (fun parameter => 1 / parameter) 1 0)
          Filter.atTop (nhds (OperationalIntegrals.ballisticPhase 0 0)))
  | .symmetricContourLimitNotAbsoluteIntegrability =>
      PaperFidelity.Separates
        (OperationalIntegrals.FiniteContourIntegrableAt (fun parameter => 1 / parameter) 1 0 ∧
          Filter.Tendsto (OperationalIntegrals.bromwichApproximation (fun parameter => 1 / parameter) 1 0)
            Filter.atTop (nhds (1 / 2 : Complex)))
        (MeasureTheory.Integrable (fun coordinate : Real =>
          (1 : Complex) / (1 + Complex.I * coordinate) * Complex.I))
  | .controlledFrequencyApproximationNotExactAgreement =>
      PaperFidelity.Separates Wavelength.Controls.PhysicalFrequencyComparisonAt
        Wavelength.Controls.ExactFrequencyComparisonAt
  | .oneLaplaceSampleNotHistory =>
      PaperFidelity.Separates InitialValueControls.SameInitialValueAndLaplaceSampleAt
        (∀ time : Real, 0 ≤ time ->
          InitialValueControls.firstSignal time = InitialValueControls.secondSignal time)
  | .selectedFourierModeNotCompletePhysicalState =>
      PaperFidelity.Separates InitialValueControls.SameSelectedPhysicalModeAt
        (∀ position, InitialValueControls.comparisonField 0 position =
          InitialValueControls.comparisonField 1 position)
  | .zeroWavePoissonNotPotentialUniqueness =>
      PaperFidelity.Separates InitialValueControls.PhysicalZeroWaveGaugeComparisonAt
        ((InitialValueControls.realGaussianMode 0 0).potential =
          (InitialValueControls.realGaussianMode 0 1).potential)
  | .oddPhaseCongruenceNotPrincipalBranch =>
      PaperFidelity.Separates Wavelength.Controls.PhysicalHigherPhaseControlAt
        (Wavelength.PrincipalPhaseAt KineticFormulaReadout.normalizedEquilibriumControl
          (Wavelength.shortBranchFrequencyEstimate KineticFormulaReadout.normalizedEquilibriumControl
            Wavelength.Controls.higherPhaseXi 1 Wavelength.Controls.higherPhaseWaveNumber)
          (Wavelength.shortDecrementEstimate KineticFormulaReadout.normalizedEquilibriumControl
            Wavelength.Controls.higherPhaseXi Wavelength.Controls.higherPhaseWaveNumber)
          Wavelength.Controls.higherPhaseWaveNumber)
  | .coarseShortWavePointNotDecrementDominance =>
      PaperFidelity.Separates Wavelength.Controls.PhysicalFiniteShortWavePointAt
        (Wavelength.shortFrequencyEstimate KineticFormulaReadout.normalizedEquilibriumControl
            Wavelength.Controls.finiteShortXi Wavelength.Controls.finiteShortWaveNumber <
          Wavelength.shortDecrementEstimate KineticFormulaReadout.normalizedEquilibriumControl
            Wavelength.Controls.finiteShortXi Wavelength.Controls.finiteShortWaveNumber)
  | .unboundedRatesNotEventualDominance =>
      PaperFidelity.Separates Wavelength.Controls.PhysicalGrowingRatesAt
        (∀ᶠ waveNumber in Filter.atTop,
          Wavelength.Controls.growingFrequency waveNumber < Wavelength.Controls.growingDecrement waveNumber)
  | .smallExtrapolatedRateNotLongWaveValidity =>
      PaperFidelity.Separates Wavelength.Controls.PhysicalExtrapolatedSmallRelativeRateAt
        (Filter.Tendsto (fun waveNumber : Real =>
          waveNumber * KineticFormulaReadout.normalizedEquilibriumControl.debyeLength) Filter.atTop (nhds 0))
  | .entireFunctionNotActualInitialMarginal =>
      PaperFidelity.Separates
        (KineticFormulaReadout.normalizedEquilibriumControl.SourceFormulaAt /\
          ∀ parameter : Complex, AnalyticAt Complex (fun _ : Complex => (1 : Complex)) parameter)
        (KineticFormulaReadout.normalizedEquilibriumControl.EntireInitialMarginalExtensionAt (fun _ => 1))
  | .positiveScaleLabelsNotCalibratedMaxwellian =>
      PaperFidelity.Separates
        (KineticFormulaReadout.normalizedEquilibriumControl.SourceFormulaAt /\ (0 : Real) < 1)
        (KineticFormulaReadout.normalizedEquilibriumControl.PhysicalScaleValuesAt 1 1)
  | .nearbyDecayRateNotExactFieldEnvelope =>
      PaperFidelity.Separates
        (LateTime.ExponentialEnvelope (LateTime.dampedMode 1 1) 1 /\
          LateTime.ExponentialEnvelope (LateTime.dampedMode 1 (1 + 1 / 10)) (1 + 1 / 10) /\
          |LateTime.logarithmicDecayRate (LateTime.dampedMode 1 (1 + 1 / 10)) -
            LateTime.logarithmicDecayRate (LateTime.dampedMode 1 1)| = 1 / 10)
        (LateTime.ExponentialEnvelope (LateTime.dampedMode 1 1) (1 + 1 / 10))
  | .denominatorZeroNotUncancelledResidue =>
      PaperFidelity.Separates LateTimeControls.PhysicalCancelledCandidateAt
        (KineticFormulaReadout.normalizedEquilibriumControl.longitudinalResidue (fun _ => 0) 1 ≠ 0)
  | .denominatorZeroNotMarginalNondecay =>
      PaperFidelity.Separates LateTimeControls.PhysicalCancelledCandidateAt
        (¬Filter.Tendsto (fun time =>
          KineticFormulaReadout.normalizedEquilibriumControl.longitudinalDistribution time 1)
          Filter.atTop (nhds 0))
  | .linearizedSolutionNotExactNonlinearSolution =>
      PaperFidelity.Separates ActualKineticControls.PhysicalFirstOrderControlAt
        ActualKineticControls.ExactNonlinearControlAt
  | .dielectricSignNotNegativeFrequencyResponse =>
      PaperFidelity.Separates
        Countermodels.dielectricSignsWithoutCorrectResonanceFrequencies.HasNamedNegativeDielectricAt
        Countermodels.dielectricSignsWithoutCorrectResonanceFrequencies.HasNegativeDielectricResponseFormulaAt
  | .dielectricSignNotPositiveFrequencyResponse =>
      PaperFidelity.Separates
        Countermodels.dielectricSignsWithoutCorrectResonanceFrequencies.HasNamedPositiveDielectricAt
        Countermodels.dielectricSignsWithoutCorrectResonanceFrequencies.HasPositiveDielectricResponseFormulaAt
  | .dielectricResponseNotBulkFieldBoundary =>
      PaperFidelity.Separates
        (Countermodels.dielectricResponseWithoutBulkBoundary.HasNegativeDielectricResponseFormulaAt ∧
          Countermodels.dielectricResponseWithoutBulkBoundary.HasPositiveDielectricResponseFormulaAt)
        Countermodels.dielectricResponseWithoutBulkBoundary.HasBothDielectricBulkBoundariesAt
  | .dielectricResponseNotZeroModeKernelIdentity =>
      PaperFidelity.Separates
        (Countermodels.dielectricResponseWithoutZeroModeIdentity.HasPositiveDielectricResponseFormulaAt ∧
          Countermodels.dielectricResponseWithoutZeroModeIdentity.HasBothDielectricBulkBoundariesAt)
        Countermodels.dielectricResponseWithoutZeroModeIdentity.HasZeroModeDielectricIdentityAt
  | .positiveWaveBypassNotSignDependentContour =>
      PaperFidelity.Separates
        Countermodels.oneSidedContourWithoutSignDependentBypass.HasPositiveWaveBelowPoleAt
        Countermodels.oneSidedContourWithoutSignDependentBypass.HasSignDependentContourBypassAt
  | .stretchedAttenuationNameNotTwoThirdsExponent =>
      PaperFidelity.Separates
        Countermodels.namedFarAttenuationWithoutSourceExponent.HasNamedStretchedAttenuationAt
        Countermodels.namedFarAttenuationWithoutSourceExponent.HasSourceTwoThirdsAttenuationAt
  | .positiveSpatialDecrementNotResonanceOscillation =>
      PaperFidelity.Separates
        Countermodels.positiveDampingWithoutSpatialOscillation.HasPrintedPositiveSpatialDecrementAt
        Countermodels.positiveDampingWithoutSpatialOscillation.HasDampedPositiveSpatialOscillationAt
  | .approximateNegativeProfileNotExactWallField =>
      PaperFidelity.Separates
        (Countermodels.sourceHalfSpaceDielectricAndPenetrationReadout.HasApproximateNearResonanceWallValuesAt ∧
          Countermodels.sourceHalfSpaceDielectricAndPenetrationReadout.HasNonzeroExactWallBoundaryAt)
        (Countermodels.sourceHalfSpaceDielectricAndPenetrationReadout.negativeApproximateWallFieldValue =
          Countermodels.sourceHalfSpaceDielectricAndPenetrationReadout.exactWallFieldValue)
  | .approximatePositiveProfileNotExactWallField =>
      PaperFidelity.Separates
        (Countermodels.sourceHalfSpaceDielectricAndPenetrationReadout.HasApproximateNearResonanceWallValuesAt ∧
          Countermodels.sourceHalfSpaceDielectricAndPenetrationReadout.HasNonzeroExactWallBoundaryAt)
        (Countermodels.sourceHalfSpaceDielectricAndPenetrationReadout.positiveApproximateWallFieldValue =
          Countermodels.sourceHalfSpaceDielectricAndPenetrationReadout.exactWallFieldValue)
  | .collectiveFieldDampingNotDistributionDamping =>
      PaperFidelity.Separates
        (Countermodels.HasCollectiveFieldDampingAt
            Countermodels.dampedFieldWithUndampedDistribution ∧
          Countermodels.HasMovingVelocityPoleAt
            Countermodels.dampedFieldWithUndampedDistribution)
        (Countermodels.HasVelocityDistributionDampingAt
          Countermodels.dampedFieldWithUndampedDistribution)
  | .shortWaveGrowthNotDecrementDominance =>
      PaperFidelity.Separates
        (Countermodels.HasGrowingShortWaveFrequencyAt
            Countermodels.growingShortWaveWithoutDecrementDominance ∧
          Countermodels.HasGrowingShortWaveDecrementAt
            Countermodels.growingShortWaveWithoutDecrementDominance)
        (Countermodels.HasShortWaveDecrementDominanceAt
          Countermodels.growingShortWaveWithoutDecrementDominance)
  | .shortWaveDominanceNotPrintedEquations =>
      PaperFidelity.Separates
        (Countermodels.hasDominantShortWaveDampingAt
          Countermodels.dominantShortWaveDampingWithoutSourceFormulas)
        (Countermodels.retainsEquationsNineteenAndTwenty
          Countermodels.dominantShortWaveDampingWithoutSourceFormulas)
  | .smoothDatumDampingNotNonsmoothDatumDamping =>
      PaperFidelity.Separates
        (Countermodels.HasSmoothInitialDatumAt
            Countermodels.smoothDampingWithUndampedNonsmoothDatum ∧
          Countermodels.SmoothDatumFieldDampsAt
            Countermodels.smoothDampingWithUndampedNonsmoothDatum)
        (Countermodels.NonsmoothDatumFieldDampsAt
          Countermodels.smoothDampingWithUndampedNonsmoothDatum)
  | .nonsmoothSingularityNotMovingVelocityPole =>
      PaperFidelity.Separates
        (Countermodels.HasNonsmoothInitialDataSingularityAt
          Countermodels.nonsmoothSingularityWithoutMovingPole)
        (Countermodels.HasCalculatedMovingVelocityPoleAt
          Countermodels.nonsmoothSingularityWithoutMovingPole)
  | .uniqueForwardEvolutionNotRetardedResponse =>
      PaperFidelity.Separates
        (Countermodels.uniqueTestEvolution.UniqueForwardEvolutionAt
          .later 1)
        (Countermodels.futureInitialValueResponse.RetardedResponseAt
          .oneSidedOperationalMethod 1 1 0 0)
  | .forwardExistenceNotDeterminism =>
      PaperFidelity.Separates
        (Countermodels.branchingEvolution.HasForwardEvolutionAt .later 1)
        Countermodels.branchingEvolution.ForwardDeterministic
  | .resonantIntegralNotUniqueContourPrescription =>
      PaperFidelity.Separates
        (∃ contour, Countermodels.admissibleUnprescribedContour contour)
        Countermodels.UniqueContourSelected

set_option maxRecDepth 100000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | futureSupportNotActualLaplaceIntegral =>
      have control := OperationalIntegrals.future_support_does_not_identify_the_actual_laplace_integral
      exact ⟨⟨control.1, control.2.1⟩, control.2.2⟩
  | analyticContinuationNotTimeIntegral =>
      have control := OperationalIntegrals.the_continued_resolvent_is_not_a_left_half_plane_time_integral
      exact ⟨⟨control.1, OperationalIntegrals.the_reciprocal_continuation_is_analytic_at_minus_one,
        control.2.2⟩, control.2.1⟩
  | symmetricInverseLimitNotEndpointValue =>
      exact ⟨⟨OperationalIntegrals.the_constant_signal_has_genuine_finite_contour_integrals,
        OperationalIntegrals.the_constant_signal_bromwich_endpoint_is_half,
        OperationalIntegrals.the_endpoint_limit_is_not_the_initial_value.1⟩,
        OperationalIntegrals.the_endpoint_limit_is_not_the_initial_value.2⟩
  | symmetricContourLimitNotAbsoluteIntegrability =>
      exact ⟨⟨OperationalIntegrals.the_constant_signal_has_genuine_finite_contour_integrals,
        OperationalIntegrals.the_constant_signal_bromwich_endpoint_is_half⟩,
        OperationalIntegrals.the_vertical_inverse_integrand_is_not_absolutely_integrable⟩
  | controlledFrequencyApproximationNotExactAgreement =>
      exact Wavelength.Controls.physical_frequency_approximation_does_not_give_exact_agreement
  | oneLaplaceSampleNotHistory =>
      exact InitialValueControls.one_laplace_sample_and_the_initial_value_do_not_determine_the_history
  | selectedFourierModeNotCompletePhysicalState =>
      exact InitialValueControls.one_selected_fourier_mode_does_not_determine_the_complete_physical_field
  | zeroWavePoissonNotPotentialUniqueness =>
      exact InitialValueControls.zero_wave_poisson_does_not_fix_the_constant_potential_but_the_fields_agree
  | oddPhaseCongruenceNotPrincipalBranch =>
      exact Wavelength.Controls.physical_higher_phase_does_not_select_the_principal_branch
  | coarseShortWavePointNotDecrementDominance =>
      exact Wavelength.Controls.coarse_short_wave_point_does_not_have_decrement_dominance
  | unboundedRatesNotEventualDominance =>
      exact Wavelength.Controls.unbounded_rate_growth_does_not_give_eventual_decrement_dominance
  | smallExtrapolatedRateNotLongWaveValidity =>
      exact Wavelength.Controls.small_extrapolated_relative_damping_does_not_select_long_wavelengths
  | entireFunctionNotActualInitialMarginal =>
      exact KineticFormulaReadout.entire_extension_needs_actual_initial_values
  | positiveScaleLabelsNotCalibratedMaxwellian =>
      exact KineticFormulaReadout.positive_scale_labels_do_not_calibrate_the_maxwellian
  | nearbyDecayRateNotExactFieldEnvelope =>
      exact LateTime.arbitrarily_close_decay_rates_do_not_supply_an_exact_envelope (1 / 10)
        (by norm_num)
  | denominatorZeroNotUncancelledResidue =>
      exact LateTimeControls.denominator_zero_does_not_establish_an_uncancelled_residue
  | denominatorZeroNotMarginalNondecay =>
      exact LateTimeControls.denominator_zero_does_not_establish_marginal_nondecay
  | linearizedSolutionNotExactNonlinearSolution =>
      exact
        ActualKineticControls.positive_integrable_first_order_solution_is_not_an_exact_nonlinear_solution
  | dielectricSignNotNegativeFrequencyResponse =>
      obtain ⟨negative, _positive, notResponse, _notPositive, _notSeparated⟩ :=
        Countermodels.dielectric_signs_do_not_supply_frequency_response_formulas
      exact ⟨negative, notResponse⟩
  | dielectricSignNotPositiveFrequencyResponse =>
      obtain ⟨_negative, positive, _notNegative, notResponse, _notSeparated⟩ :=
        Countermodels.dielectric_signs_do_not_supply_frequency_response_formulas
      exact ⟨positive, notResponse⟩
  | dielectricResponseNotBulkFieldBoundary =>
      obtain ⟨negative, positive, notBoundary⟩ :=
        Countermodels.dielectric_response_does_not_supply_bulk_field_boundary
      exact ⟨⟨negative, positive⟩, notBoundary⟩
  | dielectricResponseNotZeroModeKernelIdentity =>
      obtain ⟨response, bulk, notIdentity⟩ :=
        Countermodels.dielectric_response_does_not_supply_zero_mode_kernel_identity
      exact ⟨⟨response, bulk⟩, notIdentity⟩
  | positiveWaveBypassNotSignDependentContour =>
      obtain ⟨positive, _separated, notSignDependent⟩ :=
        Countermodels.a_single_contour_choice_does_not_supply_sign_dependent_bypass
      exact ⟨positive, notSignDependent⟩
  | stretchedAttenuationNameNotTwoThirdsExponent =>
      obtain ⟨attenuation, _separated, notExponent⟩ :=
        Countermodels.named_far_attenuation_does_not_supply_two_thirds_exponent
      exact ⟨attenuation, notExponent⟩
  | positiveSpatialDecrementNotResonanceOscillation =>
      obtain ⟨_response, decrement, notOscillation⟩ :=
        Countermodels.positive_spatial_damping_does_not_supply_resonance_oscillation
      exact ⟨decrement, notOscillation⟩
  | approximateNegativeProfileNotExactWallField =>
      obtain ⟨approximation, exactBoundary, notNegative, _notPositive⟩ :=
        Countermodels.near_resonance_profile_values_are_not_the_exact_wall_boundary
      exact ⟨⟨approximation, exactBoundary⟩, notNegative⟩
  | approximatePositiveProfileNotExactWallField =>
      obtain ⟨approximation, exactBoundary, _notNegative, notPositive⟩ :=
        Countermodels.near_resonance_profile_values_are_not_the_exact_wall_boundary
      exact ⟨⟨approximation, exactBoundary⟩, notPositive⟩
  | collectiveFieldDampingNotDistributionDamping =>
      obtain ⟨field, pole, notDistribution⟩ :=
        Countermodels.collective_field_damping_does_not_entail_distribution_damping
      exact ⟨⟨field, pole⟩, notDistribution⟩
  | shortWaveGrowthNotDecrementDominance =>
      obtain ⟨frequency, decrement, _ratio, notDominance⟩ :=
        Countermodels.short_wave_growth_does_not_supply_decrement_dominance
      exact ⟨⟨frequency, decrement⟩, notDominance⟩
  | shortWaveDominanceNotPrintedEquations =>
      exact
        Countermodels.dominant_short_wave_damping_does_not_supply_equations_nineteen_and_twenty
  | smoothDatumDampingNotNonsmoothDatumDamping =>
      obtain ⟨smooth, damping, _nonsmooth, notDamping⟩ :=
        Countermodels.smooth_data_damping_does_not_generalize_to_nonsmooth_data
      exact ⟨⟨smooth, damping⟩, notDamping⟩
  | nonsmoothSingularityNotMovingVelocityPole =>
      exact
        Countermodels.nonsmooth_data_analysis_does_not_supply_moving_velocity_pole
  | uniqueForwardEvolutionNotRetardedResponse =>
      exact
        Countermodels.unique_forward_evolution_does_not_establish_retarded_response
  | forwardExistenceNotDeterminism =>
      exact Countermodels.forward_existence_does_not_establish_determinism
  | resonantIntegralNotUniqueContourPrescription =>
      exact
        Countermodels.resonant_integral_without_prescription_does_not_select_unique_contour

theorem fidelity_certificate
    {T : Landau1946Types}
    (context : SemanticContext T)
    (normal : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .normalModeInsufficiency)
    (initial : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .initialValueSolution)
    (analytic : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .analyticContinuation)
    (damping : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .collectiveFieldDamping)
    (longWave : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .longWavelength)
    (shortWave : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .shortWavelength)
    (regularity : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .regularityAndDistribution)
    (causal : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .causalHalfSpace)
    (penetration : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .penetrationAsymptotics)
    (complete : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | normalModeInsufficiency => exact normal
  | initialValueSolution => exact initial
  | analyticContinuation => exact analytic
  | collectiveFieldDamping => exact damping
  | longWavelength => exact longWave
  | shortWavelength => exact shortWave
  | regularityAndDistribution => exact regularity
  | causalHalfSpace => exact causal
  | penetrationAsymptotics => exact penetration
  | completeAssessment => exact complete

end Fidelity

namespace SemanticContext

theorem certified_long_wave_route_retains_actual_parameter_family
    {T : Landau1946Types} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .longWavelength) :
    context.framework.frequencyValueAt context.framework.longWaveFrequency =
        Wavelength.longFrequencyEstimate context.framework.kineticFormulaReadout
          (context.framework.waveNumberValueAt context.framework.longWaveVector) /\
      context.framework.decrementValueAt context.framework.longWaveDecrement =
        Wavelength.longDecrementEstimate context.framework.kineticFormulaReadout
          (context.framework.waveNumberValueAt context.framework.longWaveVector) /\
      Wavelength.LongWaveLimitsAt context.framework.kineticFormulaReadout := by
  have result : context.interpretAtom .longWaveResult :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .longWavelength .longResult (.atom .longWaveResult) certificate
      (by change ClaimId.longResult ∈ longWaveRoute.outputs; decide) (by rfl)
  exact context.framework.long_wave_result_retains_actual_parameter_family result

theorem certified_short_wave_route_retains_actual_parameter_family
    {T : Landau1946Types} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .shortWavelength) :
    context.framework.frequencyValueAt context.framework.shortWaveFrequency =
        context.framework.shortWaveFrequencyFamily
          (context.framework.waveNumberValueAt context.framework.shortWaveVector) /\
      context.framework.decrementValueAt context.framework.shortWaveDecrement =
        context.framework.shortWaveDecrementFamily
          (context.framework.waveNumberValueAt context.framework.shortWaveVector) /\
      Wavelength.PrincipalPhaseAt context.framework.kineticFormulaReadout
        (context.framework.frequencyValueAt context.framework.shortWaveFrequency)
        (context.framework.decrementValueAt context.framework.shortWaveDecrement)
        (context.framework.waveNumberValueAt context.framework.shortWaveVector) /\
      Wavelength.ShortWaveXiEquationFamilyAt context.framework.kineticFormulaReadout
        context.framework.shortWaveAuxiliaryParameter /\
      Wavelength.ShortWaveLimitsAt context.framework.kineticFormulaReadout
        context.framework.shortWaveAuxiliaryParameter := by
  have result : context.interpretAtom .shortWaveResult :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .shortWavelength .shortResult (.atom .shortWaveResult) certificate
      (by change ClaimId.shortResult ∈ shortWaveRoute.outputs; decide) (by rfl)
  exact context.framework.short_wave_result_retains_actual_parameter_family result

/-- A nonempty comparison of the two retained frequency estimates, not an
accuracy theorem for the exact Vlasov solution. -/
theorem certified_long_wave_route_realizes_nonempty_frequency_approximation
    {T : Landau1946Types} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .longWavelength) (accuracy : Real) (positive : 0 < accuracy) :
    (Wavelength.frequencyApproximationContext context.framework.kineticFormulaReadout).ControlledApproximation
        (Wavelength.longFrequencyEstimate context.framework.kineticFormulaReadout)
        (Wavelength.leadingFrequencyEstimate context.framework.kineticFormulaReadout)
        (Set.Ioo 0 (Wavelength.frequencyComparisonCutoff context.framework.kineticFormulaReadout accuracy))
        (fun waveNumber => 0 < waveNumber) accuracy /\
      ∃ waveNumber target approximate,
        0 < waveNumber /\
        waveNumber < Wavelength.frequencyComparisonCutoff context.framework.kineticFormulaReadout accuracy /\
        target = context.framework.kineticFormulaReadout.plasmaFrequency /\
        approximate = Wavelength.longFrequencyEstimate context.framework.kineticFormulaReadout waveNumber /\
        |approximate - target| <= accuracy * |target| := by
  have result : context.interpretAtom .longWaveResult :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .longWavelength .longResult (.atom .longWaveResult) certificate
      (by change ClaimId.longResult ∈ longWaveRoute.outputs; decide) (by rfl)
  have physical := (context.framework.long_wave_result_retains_maxwellian_scale_calibration result).1
  exact ⟨Wavelength.long_wave_frequency_estimates_realize_controlled_approximation
      context.framework.kineticFormulaReadout physical accuracy positive,
    Wavelength.controlled_frequency_comparison_has_a_matched_prediction
      context.framework.kineticFormulaReadout physical accuracy positive⟩

theorem certified_analytic_route_retains_actual_entire_initial_data
    {T : Landau1946Types} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .analyticContinuation) :
    ∃ extension : Complex -> Complex,
      context.framework.kineticFormulaReadout.EntireInitialMarginalExtensionAt extension /\
        context.framework.operationalTransformFormulaReadout.reducedInitialDistributionValueAt =
          context.framework.kineticFormulaReadout.longitudinalDistribution 0 := by
  have result : context.interpretAtom .analyticContinuationResult :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .analyticContinuation .analyticResult (.atom .analyticContinuationResult) certificate
      (by change ClaimId.analyticResult ∈ analyticRoute.outputs; decide) (by rfl)
  exact context.framework.analytic_result_retains_an_entire_extension_of_the_actual_marginal result

theorem certified_long_wave_route_retains_calibrated_estimated_mode
    {T : Landau1946Types} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .longWavelength) :
    context.framework.PlasmaScaleCalibrationAt context.framework.plasmaScale /\
      LateTime.ExponentialEnvelope
        (context.framework.wavelengthModeEstimate context.framework.longWaveFrequency
          context.framework.longWaveDecrement)
        (context.framework.decrementValueAt context.framework.longWaveDecrement) /\
      Filter.Tendsto (context.framework.wavelengthModeEstimate context.framework.longWaveFrequency
        context.framework.longWaveDecrement) Filter.atTop (nhds 0) := by
  have result : context.interpretAtom .longWaveResult :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .longWavelength .longResult (.atom .longWaveResult) certificate
      (by change ClaimId.longResult ∈ longWaveRoute.outputs; decide) (by rfl)
  exact ⟨context.framework.long_wave_result_retains_maxwellian_scale_calibration result,
    result.2.2.2.1, result.2.2.2.2.1⟩

theorem certified_short_wave_route_retains_calibrated_estimated_mode
    {T : Landau1946Types} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .shortWavelength) :
    context.framework.PlasmaScaleCalibrationAt context.framework.plasmaScale /\
      LateTime.ExponentialEnvelope
        (context.framework.wavelengthModeEstimate context.framework.shortWaveFrequency
          context.framework.shortWaveDecrement)
        (context.framework.decrementValueAt context.framework.shortWaveDecrement) /\
      Filter.Tendsto (context.framework.wavelengthModeEstimate context.framework.shortWaveFrequency
        context.framework.shortWaveDecrement) Filter.atTop (nhds 0) := by
  have result : context.interpretAtom .shortWaveResult :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .shortWavelength .shortResult (.atom .shortWaveResult) certificate
      (by change ClaimId.shortResult ∈ shortWaveRoute.outputs; decide) (by rfl)
  exact ⟨context.framework.short_wave_result_retains_maxwellian_scale_calibration result,
    result.2.2.1, result.2.2.2.1⟩

theorem certified_half_space_route_retains_calibrated_equilibrium
    {T : Landau1946Types} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .causalHalfSpace) :
    context.framework.PlasmaScaleCalibrationAt context.framework.plasmaScale := by
  have result : context.interpretAtom .causalHalfSpaceResult :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .causalHalfSpace .causalResult (.atom .causalHalfSpaceResult) certificate
      (by change ClaimId.causalResult ∈ halfSpaceRoute.outputs; decide) (by rfl)
  exact context.framework.half_space_source_retains_maxwellian_scale_calibration
    (context.framework.causal_half_space_result_retains_source_fourier_and_contour_formulas result).1

theorem certified_collective_route_retains_actual_electric_field_decay
    {T : Landau1946Types} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .collectiveFieldDamping) (position : Real) :
    Filter.Tendsto (fun time => -deriv (fun x =>
      PhysicsLogic.Framework.ElectrostaticKinetic.fourierPhase
        context.framework.kineticFormulaReadout.waveNumber x *
        context.framework.kineticFormulaReadout.potential time) position)
      Filter.atTop (nhds 0) := by
  have result : context.interpretAtom .fieldDampingResult :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .collectiveFieldDamping .dampingResult (.atom .fieldDampingResult) certificate
      (by change ClaimId.dampingResult ∈ dampingRoute.outputs; decide) (by rfl)
  exact context.framework.collective_damping_retains_actual_spatial_electric_field_limit result position

theorem certified_distribution_route_retains_actual_marginal_nondecay
    {T : Landau1946Types} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .regularityAndDistribution) :
    ¬Filter.Tendsto (fun time => context.framework.kineticFormulaReadout.longitudinalDistribution time
      (context.framework.cartesianVelocityValueAt context.framework.selectedVelocity 0))
      Filter.atTop (nhds 0) := by
  have result : context.interpretAtom .regularityDistributionResult :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .regularityAndDistribution .regularityResult (.atom .regularityDistributionResult) certificate
      (by change ClaimId.regularityResult ∈ regularityRoute.outputs; decide) (by rfl)
  exact context.framework.velocity_pole_result_retains_actual_marginal_nondecay result.2

theorem certified_initial_setup_retains_actual_kinetic_and_poisson_equations
    {T : Landau1946Types} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .normalModeInsufficiency) :
    context.framework.EquationsOneThroughFiveFormulaAt := by
  have result : context.interpretAtom .normalModeResult :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .normalModeInsufficiency .normalResult (.atom .normalModeResult) certificate
      (by change ClaimId.normalResult ∈ normalModeRoute.outputs; decide) (by rfl)
  exact context.framework
    |>.collisionless_initial_value_setup_retains_actual_kinetic_and_poisson_equations result.1

theorem certified_initial_route_retains_the_actual_selected_mode_and_field
    {T : Landau1946Types} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .initialValueSolution) :
    context.framework.selectedDynamics.evolves context.framework.selectedTimeValue
      context.framework.initialModeState context.framework.evolvedModeState ∧
    context.framework.evolvedModeState.distribution =
      context.framework.kineticFormulaReadout.distribution context.framework.selectedTimeValue ∧
    context.framework.evolvedModeState.electricField
      context.framework.operationalTransformFormulaReadout.waveNumberValue =
      context.framework.electricFieldAmplitudeValueAt context.framework.initialPerturbation
        context.framework.selectedElectricField context.framework.selectedTimeValue := by
  have result : context.interpretAtom .initialValueResult :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .initialValueSolution .initialResult (.atom .initialValueResult) certificate
      (by change ClaimId.initialResult ∈ initialValueRoute.outputs; decide) (by rfl)
  exact context.initial_value_atom_retains_the_actual_selected_mode_and_field result

theorem certified_initial_route_identifies_every_admissible_selected_mode
    {T : Landau1946Types} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .initialValueSolution)
    (candidate : FourierModeState)
    (evolution : context.framework.selectedDynamics.evolves context.framework.selectedTimeValue
      context.framework.initialModeState candidate) :
    candidate = context.framework.evolvedModeState := by
  have result : context.interpretAtom .initialValueResult :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .initialValueSolution .initialResult (.atom .initialValueResult) certificate
      (by change ClaimId.initialResult ∈ initialValueRoute.outputs; decide) (by rfl)
  exact context.initial_value_atom_identifies_every_admissible_selected_mode result candidate evolution

end SemanticContext

end PhysicsLogic.Papers.LandauDamping1946
