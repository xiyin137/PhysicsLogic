import PhysicsLogic.Papers.PortegiesZwartBoekholt2014.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for PortegiesZwartBoekholt2014

Arbitrary-precision three-body reference trajectories, finite-precision divergence, exact phase-space distance, conserved energy, selected ensemble comparisons, deterministic evolution, and qualified statistical reliability remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.PortegiesZwartBoekholt2014

open PhysicsLogic.Logic

namespace Fidelity

open PZBFramework.Countermodels

def convergedReferenceDependencySteps : List StepId :=
  [.deriveConvergedReference, .stateConvergenceSetup, .supplyValidationCalculation]

def individualSetupDependencySteps : List StepId :=
  [.deriveIndividualSetup, .deriveConvergedReference, .stateConvergenceSetup,
   .supplyValidationCalculation, .stateIndividualConditions]

def individualDisagreementDependencySteps : List StepId :=
  [.deriveIndividualDisagreement, .deriveIndividualSetup, .deriveConvergedReference,
   .stateConvergenceSetup, .supplyValidationCalculation, .stateIndividualConditions,
   .supplyDivergenceCalculation]

def pointPredictionFailureDependencySteps : List StepId :=
  [.derivePointPredictionFailure, .deriveIndividualDisagreement, .deriveIndividualSetup,
   .deriveConvergedReference, .stateConvergenceSetup, .supplyValidationCalculation,
   .stateIndividualConditions, .supplyDivergenceCalculation, .supplyPredictionBridge]

def sharedLimitDependencySteps : List StepId :=
  [.realizeSharedPredictabilityLimit, .deriveIndividualSetup, .deriveConvergedReference,
   .stateConvergenceSetup, .supplyValidationCalculation, .stateIndividualConditions,
   .supplyTrajectoryDeterminism, .supplyDivergenceCalculation, .supplyPredictionBridge]

def ensembleSetupDependencySteps : List StepId :=
  [.deriveEnsembleSetup, .deriveConvergedReference, .stateConvergenceSetup,
   .supplyValidationCalculation, .stateEnsembleConditions]

def statisticalAgreementDependencySteps : List StepId :=
  [.deriveStatisticalAgreement, .deriveEnsembleSetup, .deriveConvergedReference,
   .stateConvergenceSetup, .supplyValidationCalculation, .stateEnsembleConditions,
   .supplyDistributionCalculation]

def ensembleRecoveryDependencySteps : List StepId :=
  [.deriveEnsembleRecovery, .deriveEnsembleSetup, .deriveConvergedReference,
   .stateConvergenceSetup, .supplyValidationCalculation, .stateEnsembleConditions,
   .supplyDistributionCalculation, .deriveStatisticalAgreement, .supplyEnsembleBridge]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .convergenceSetup, expectedSteps := [.stateConvergenceSetup] },
   { claim := .validationCalculation, expectedSteps := [.supplyValidationCalculation] },
   { claim := .convergedReference, expectedSteps := convergedReferenceDependencySteps },
   { claim := .individualConditions, expectedSteps := [.stateIndividualConditions] },
   { claim := .individualSetup, expectedSteps := individualSetupDependencySteps },
   { claim := .trajectoryDeterminism, expectedSteps := [.supplyTrajectoryDeterminism] },
   { claim := .divergenceCalculation, expectedSteps := [.supplyDivergenceCalculation] },
   { claim := .individualDisagreement, expectedSteps := individualDisagreementDependencySteps },
   { claim := .predictionBridge, expectedSteps := [.supplyPredictionBridge] },
   { claim := .pointPredictionFailure, expectedSteps := pointPredictionFailureDependencySteps },
   { claim := .sharedLimit, expectedSteps := sharedLimitDependencySteps },
   { claim := .ensembleConditions, expectedSteps := [.stateEnsembleConditions] },
   { claim := .ensembleSetup, expectedSteps := ensembleSetupDependencySteps },
   { claim := .distributionCalculation, expectedSteps := [.supplyDistributionCalculation] },
   { claim := .statisticalAgreement, expectedSteps := statisticalAgreementDependencySteps },
   { claim := .ensembleBridge, expectedSteps := [.supplyEnsembleBridge] },
   { claim := .ensembleRecovery, expectedSteps := ensembleRecoveryDependencySteps },
   { claim := .scopeQualification, expectedSteps := [.stateScopeQualification] }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .convergenceSetup,
     expectedStatuses := [.definition] },
   { claim := .validationCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .convergedReference,
     expectedStatuses := [.paperDerivation, .definition] },
   { claim := .individualConditions,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .individualSetup,
     expectedStatuses := [.logicalRule, .paperDerivation, .definition, .physicalPrinciple] },
   { claim := .trajectoryDeterminism,
     expectedStatuses := [.importedResult] },
   { claim := .divergenceCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .individualDisagreement,
     expectedStatuses := [.paperDerivation, .logicalRule, .definition, .physicalPrinciple] },
   { claim := .predictionBridge,
     expectedStatuses := [.interpretiveInference] },
   { claim := .pointPredictionFailure,
     expectedStatuses := [.interpretiveInference, .paperDerivation, .logicalRule, .definition, .physicalPrinciple] },
   { claim := .sharedLimit,
     expectedStatuses := [.paperDerivation, .logicalRule, .definition, .physicalPrinciple, .importedResult, .interpretiveInference] },
   { claim := .ensembleConditions,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .ensembleSetup,
     expectedStatuses := [.logicalRule, .paperDerivation, .definition, .physicalPrinciple] },
   { claim := .distributionCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .statisticalAgreement,
     expectedStatuses := [.paperDerivation, .logicalRule, .definition, .physicalPrinciple] },
   { claim := .ensembleBridge,
     expectedStatuses := [.interpretiveInference] },
   { claim := .ensembleRecovery,
     expectedStatuses := [.interpretiveInference, .logicalRule, .paperDerivation, .definition, .physicalPrinciple] },
   { claim := .scopeQualification,
     expectedStatuses := [.openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .arbitraryPrecisionConvergence, expectedRoutes := [] },
   { route := .individualTrajectoryComparison, expectedRoutes := [.arbitraryPrecisionConvergence] },
   { route := .ensembleStatisticalRecovery, expectedRoutes := [.arbitraryPrecisionConvergence] },
   { route := .extrapolationScope, expectedRoutes := [] }]

inductive BoundaryId where
  | energyConservationNotEnsembleAgreement
  | individualUnreliabilityNotEnsembleDisagreement
  | finiteResolutionDivergenceNotOnticIndeterminism
  | namedPhaseSpaceDistanceNotEquationOne
  | unboundEnergyNotTwiceVirialEscapeRadius
  | unboundRemoteParticleNotOutwardEscape
  | qualifyingIntegralStepNotFirstDissolution
  | escapingParticleNotBoundSurvivingBinary
  | fourInitialFamiliesNotFortyThousandRealizations
  | majorityEnergyControlNotUniversalEnergyControl
  | positiveTimestepNotReliableOneEighthThreshold
  | fourEnsembleProtocolNotEqualSurvivalHalfLives
  | reportedHalfLivesNotArbitraryLateTimeFits
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .energyConservationNotEnsembleAgreement =>
      PaperFidelity.Separates
        (EnergyConservedWithinTolerance energyControlWithoutStatisticalAgreement)
        (SelectedDistributionsStatisticallyAgree energyControlWithoutStatisticalAgreement)
  | .individualUnreliabilityNotEnsembleDisagreement =>
      PaperFidelity.Separates
        (IndividualTrajectoryIsUnreliable pointwiseFailureAndEnsembleSuccess)
        (¬SelectedDistributionsStatisticallyAgree pointwiseFailureAndEnsembleSuccess)
  | .finiteResolutionDivergenceNotOnticIndeterminism =>
      PaperFidelity.Separates
        (pzbDeterministicPointFailureWithEnsembleAgreement.HasFiniteResolutionDivergenceAt)
        (pzbDeterministicPointFailureWithEnsembleAgreement.HasOnticIndeterminismAt)
  | .namedPhaseSpaceDistanceNotEquationOne =>
      PaperFidelity.Separates
        (PhaseSpaceComparisonAvailable wrongPhaseSpaceDistanceReadout)
        (PrintedPhaseSpaceDistanceEquation wrongPhaseSpaceDistanceReadout)
  | .unboundEnergyNotTwiceVirialEscapeRadius =>
      PaperFidelity.Separates
        (unboundEscaperInsideSourceRadius.EscaperUnboundAt 1)
        (unboundEscaperInsideSourceRadius.OutsideTwiceInitialVirialRadiusAt 1)
  | .unboundRemoteParticleNotOutwardEscape =>
      PaperFidelity.Separates
        (inwardMovingUnboundRemoteEscaper.EscaperUnboundAt 1 ∧
          inwardMovingUnboundRemoteEscaper.OutsideTwiceInitialVirialRadiusAt 1)
        (inwardMovingUnboundRemoteEscaper.RecedingFromCenterOfMassAt 1)
  | .qualifyingIntegralStepNotFirstDissolution =>
      PaperFidelity.Separates
        (lateQualifiedDissolutionStep.EscaperQualifiesAt
          lateQualifiedDissolutionStep.selectedIntegralStep)
        lateQualifiedDissolutionStep.FirstQualifiedIntegralStepAt
  | .escapingParticleNotBoundSurvivingBinary =>
      PaperFidelity.Separates
        (qualifyingEscaperWithoutBoundBinary.EscaperQualifiesAt 1)
        qualifyingEscaperWithoutBoundBinary.SurvivingBinaryBoundAt
  | .fourInitialFamiliesNotFortyThousandRealizations =>
      PaperFidelity.Separates
        fourFamiliesWithoutFortyThousandRealizations.FourInitialConditionFamiliesAt
        fourFamiliesWithoutFortyThousandRealizations.OriginalSampleCountsAt
  | .majorityEnergyControlNotUniversalEnergyControl =>
      PaperFidelity.Separates
        (EnsembleProtocolReadout.originalEnsembleProtocolReadout
          |>.OriginalNumericalControlAt)
        (EveryRealizationMeetsEnergyToleranceAt
          EnsembleProtocolReadout.originalEnsembleProtocolReadout)
  | .positiveTimestepNotReliableOneEighthThreshold =>
      PaperFidelity.Separates
        ((0 : Real) < (1 / 4 : Real))
        (WithinReportedReliableTimestepAt (1 / 4 : Real))
  | .fourEnsembleProtocolNotEqualSurvivalHalfLives =>
      PaperFidelity.Separates
        EnsembleProtocolReadout.originalEnsembleProtocolReadout.SourceProtocolAt
        (EqualSurvivalHalfLivesAt
          EnsembleProtocolReadout.originalEnsembleProtocolReadout)
  | .reportedHalfLivesNotArbitraryLateTimeFits =>
      PaperFidelity.Separates
        (EnsembleProtocolReadout.originalEnsembleProtocolReadout
          |>.OriginalSurvivalHalfLivesAt)
        (ExponentialFitAppliesAt
          EnsembleProtocolReadout.originalEnsembleProtocolReadout 60)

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
  | energyConservationNotEnsembleAgreement =>
      exact energy_conservation_alone_does_not_supply_statistical_agreement
  | individualUnreliabilityNotEnsembleDisagreement =>
      have witness := unreliable_individual_trajectory_is_compatible_with_reliable_ensemble
      exact ⟨witness.2.1, fun disagree => disagree witness.2.2⟩
  | finiteResolutionDivergenceNotOnticIndeterminism =>
      have witness := pzb_realizes_shared_deterministic_point_and_ensemble_boundary
      exact ⟨witness.1, witness.2.2.1⟩
  | namedPhaseSpaceDistanceNotEquationOne =>
      exact named_phase_space_distance_does_not_supply_equation_one
  | unboundEnergyNotTwiceVirialEscapeRadius =>
      exact unbound_energy_does_not_establish_twice_virial_escape_radius
  | unboundRemoteParticleNotOutwardEscape =>
      exact energy_and_radius_do_not_establish_outward_escape
  | qualifyingIntegralStepNotFirstDissolution =>
      exact qualifying_escape_step_does_not_establish_first_dissolution
  | escapingParticleNotBoundSurvivingBinary =>
      exact qualifying_escaper_does_not_establish_surviving_bound_binary
  | fourInitialFamiliesNotFortyThousandRealizations =>
      exact four_initial_condition_classes_do_not_fix_total_sample_count
  | majorityEnergyControlNotUniversalEnergyControl =>
      exact majority_energy_control_does_not_bound_every_realization
  | positiveTimestepNotReliableOneEighthThreshold =>
      exact positive_timestep_does_not_establish_reported_reliable_threshold
  | fourEnsembleProtocolNotEqualSurvivalHalfLives =>
      exact four_ensemble_protocol_does_not_imply_equal_survival_half_lives
  | reportedHalfLivesNotArbitraryLateTimeFits =>
      exact reported_survival_fit_does_not_extend_to_arbitrary_late_times

theorem fidelity_certificate
    {T : PZBTypes}
    (context : SemanticContext T)
    (arbitraryPrecisionConvergence : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .arbitraryPrecisionConvergence)
    (individualTrajectoryComparison : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .individualTrajectoryComparison)
    (ensembleStatisticalRecovery : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .ensembleStatisticalRecovery)
    (extrapolationScope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .extrapolationScope)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | arbitraryPrecisionConvergence => exact arbitraryPrecisionConvergence
  | individualTrajectoryComparison => exact individualTrajectoryComparison
  | ensembleStatisticalRecovery => exact ensembleStatisticalRecovery
  | extrapolationScope => exact extrapolationScope

end Fidelity

end PhysicsLogic.Papers.PortegiesZwartBoekholt2014
