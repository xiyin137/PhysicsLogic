import PhysicsLogic.Papers.Metropolis1953.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for the 1953 Metropolis Algorithm

The reviewed ledgers retain finite periodic idealization, the canonical
configuration target, the acceptance rule, detailed balance and accessibility,
asymptotic equilibration, hard-core specialization, imported virial formulas,
finite numerical evidence, and unresolved mixing and finite-size scope.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Metropolis1953

open PhysicsLogic.Logic

namespace Fidelity

def finitePeriodicModelDependencySteps : List StepId :=
  [.deriveFiniteResult, .stateFiniteSetup, .supplyFiniteCalculation]

def canonicalTargetDependencySteps : List StepId :=
  [.deriveTargetResult, .deriveFiniteResult, .stateFiniteSetup,
    .supplyFiniteCalculation, .stateTargetSetup, .supplyTargetCalculation]

def naiveSamplingAssessmentDependencySteps : List StepId :=
  [.assessNaiveMethod, .deriveTargetResult, .deriveFiniteResult,
    .stateFiniteSetup, .supplyFiniteCalculation, .stateTargetSetup,
    .supplyTargetCalculation, .stateNaiveSetup, .supplyNaiveCalculation]

def modifiedImportanceUpdateDependencySteps : List StepId :=
  [.deriveUpdateResult, .deriveTargetResult, .deriveFiniteResult,
    .stateFiniteSetup, .supplyFiniteCalculation, .stateTargetSetup,
    .supplyTargetCalculation, .stateUpdateSetup,
    .supplyAcceptanceCalculation]

def detailedBalanceAndAccessibilityDependencySteps : List StepId :=
  [.deriveBalanceResult, .deriveFiniteResult, .stateFiniteSetup,
    .supplyFiniteCalculation, .deriveUpdateResult, .deriveTargetResult,
    .stateTargetSetup, .supplyTargetCalculation, .stateUpdateSetup,
    .supplyAcceptanceCalculation, .supplyBalanceCalculation,
    .supplyAccessibilityCalculation]

def canonicalEquilibrationDependencySteps : List StepId :=
  [.deriveSamplingResult, .deriveTargetResult, .deriveFiniteResult,
    .stateFiniteSetup, .supplyFiniteCalculation, .stateTargetSetup,
    .supplyTargetCalculation, .deriveBalanceResult, .deriveUpdateResult,
    .stateUpdateSetup, .supplyAcceptanceCalculation,
    .supplyBalanceCalculation, .supplyAccessibilityCalculation,
    .supplyEquilibrationCalculation, .supplyEnsembleInterpretation]

def rigidSphereSpecializationDependencySteps : List StepId :=
  [.deriveRigidResult, .deriveUpdateResult, .deriveTargetResult,
    .deriveFiniteResult, .stateFiniteSetup, .supplyFiniteCalculation,
    .stateTargetSetup, .supplyTargetCalculation, .stateUpdateSetup,
    .supplyAcceptanceCalculation, .stateRigidSetup,
    .supplyRigidCalculation]

def virialSourceFormulaDependencySteps : List StepId :=
  [.retainVirialSourceFormula, .deriveRigidResult, .deriveUpdateResult,
    .deriveTargetResult, .deriveFiniteResult, .stateFiniteSetup,
    .supplyFiniteCalculation, .stateTargetSetup, .supplyTargetCalculation,
    .stateUpdateSetup, .supplyAcceptanceCalculation, .stateRigidSetup,
    .supplyRigidCalculation, .stateVirialSetup, .supplyVirialCalculation]

def virialPressureDependencySteps : List StepId :=
  [.deriveVirialResult, .deriveRigidResult, .deriveUpdateResult,
    .deriveTargetResult, .deriveFiniteResult, .stateFiniteSetup,
    .supplyFiniteCalculation, .stateTargetSetup, .supplyTargetCalculation,
    .stateUpdateSetup, .supplyAcceptanceCalculation, .stateRigidSetup,
    .supplyRigidCalculation, .stateVirialSetup, .supplyVirialCalculation]

def finiteEquationOfStateEvidenceDependencySteps : List StepId :=
  [.deriveNumericalEvidence, .deriveSamplingResult, .deriveTargetResult,
    .deriveFiniteResult, .stateFiniteSetup, .supplyFiniteCalculation,
    .stateTargetSetup, .supplyTargetCalculation, .deriveBalanceResult,
    .deriveUpdateResult, .stateUpdateSetup, .supplyAcceptanceCalculation,
    .supplyBalanceCalculation, .supplyAccessibilityCalculation,
    .supplyEquilibrationCalculation, .supplyEnsembleInterpretation,
    .deriveVirialResult, .deriveRigidResult, .stateRigidSetup,
    .supplyRigidCalculation, .stateVirialSetup, .supplyVirialCalculation,
    .stateNumericalSetup, .supplyNumericalCalculation]

def qualifiedFiniteSamplingConclusionDependencySteps : List StepId :=
  [.retainQualifiedConclusion, .deriveSamplingResult, .deriveTargetResult,
    .deriveFiniteResult, .stateFiniteSetup, .supplyFiniteCalculation,
    .stateTargetSetup, .supplyTargetCalculation, .deriveBalanceResult,
    .deriveUpdateResult, .stateUpdateSetup, .supplyAcceptanceCalculation,
    .supplyBalanceCalculation, .supplyAccessibilityCalculation,
    .supplyEquilibrationCalculation, .supplyEnsembleInterpretation,
    .deriveNumericalEvidence, .deriveVirialResult, .deriveRigidResult,
    .stateRigidSetup, .supplyRigidCalculation, .stateVirialSetup,
    .supplyVirialCalculation, .stateNumericalSetup,
    .supplyNumericalCalculation, .stateScopeAssessment]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .finiteResult,
     expectedSteps := finitePeriodicModelDependencySteps },
   { claim := .targetResult,
     expectedSteps := canonicalTargetDependencySteps },
   { claim := .naiveAssessment,
     expectedSteps := naiveSamplingAssessmentDependencySteps },
   { claim := .updateResult,
     expectedSteps := modifiedImportanceUpdateDependencySteps },
   { claim := .balanceResult,
     expectedSteps := detailedBalanceAndAccessibilityDependencySteps },
   { claim := .samplingResult,
     expectedSteps := canonicalEquilibrationDependencySteps },
   { claim := .rigidResult,
     expectedSteps := rigidSphereSpecializationDependencySteps },
   { claim := .virialFormula,
     expectedSteps := virialSourceFormulaDependencySteps },
   { claim := .virialResult,
     expectedSteps := virialPressureDependencySteps },
   { claim := .numericalEvidence,
     expectedSteps := finiteEquationOfStateEvidenceDependencySteps },
   { claim := .qualifiedConclusion,
     expectedSteps := qualifiedFiniteSamplingConclusionDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .finiteResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .targetResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .naiveAssessment,
     expectedStatuses :=
       [.interpretiveInference, .paperDerivation, .physicalPrinciple] },
   { claim := .updateResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .balanceResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .samplingResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .interpretiveInference] },
   { claim := .rigidResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .virialFormula,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .importedResult] },
   { claim := .virialResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .importedResult] },
   { claim := .numericalEvidence,
     expectedStatuses :=
       [.controlledApproximation, .paperDerivation, .physicalPrinciple,
         .interpretiveInference, .importedResult] },
   { claim := .qualifiedConclusion,
     expectedStatuses :=
       [.openObligation, .paperDerivation, .physicalPrinciple,
         .interpretiveInference, .controlledApproximation,
         .importedResult] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .finitePeriodicModel, expectedRoutes := [] },
   { route := .canonicalConfigurationTarget,
     expectedRoutes := [.finitePeriodicModel] },
   { route := .modifiedImportanceUpdate,
     expectedRoutes := [.canonicalConfigurationTarget] },
   { route := .canonicalEquilibration,
     expectedRoutes := [.modifiedImportanceUpdate] },
   { route := .rigidSphereSpecialization,
     expectedRoutes := [.modifiedImportanceUpdate] },
   { route := .virialPressure,
     expectedRoutes := [.rigidSphereSpecialization] },
   { route := .numericalEquationOfState,
     expectedRoutes := [.canonicalEquilibration, .virialPressure] },
   { route := .scope,
     expectedRoutes := [.numericalEquationOfState] }]

inductive BoundaryId where
  | namedVirialCalculationNotPrintedSourceFormulas
  | canonicalTargetNotNaiveImpracticality
  | symmetricProposalNotDetailedBalance
  | discardedRejectedAttemptsNotCanonicalPopulationBalance
  | correctAcceptanceWithoutCanonicalPopulationNotFluxBalance
  | pairwiseBalanceNotConfigurationAccessibility
  | globalDetailedBalanceNotFinitePositivePathConnectivity
  | localProposalNotPositiveProposalWindow
  | localProposalNotPeriodicWrap
  | localProposalNotFiniteMoveProbability
  | localProposalNotSuccessiveParticleAttempts
  | asymptoticEquilibrationNotFiniteMixingRate
  | canonicalSamplingNotAdjacentStepCorrelations
  | canonicalSamplingNotDeterministicConfigurationStep
  | oneStepRealizationNotFullCanonicalHistory
  | finitePressureEvidenceNotThermodynamicLimit
  | statisticalErrorNotFiniteSizeControl
  | onePhasePeriodicCellNotTwoPhaseCoverage
  | periodicReplicaNotRapidPotentialFalloff
  | periodicReplicaNotMinimumImageReduction
deriving DecidableEq, Repr

open RigidSphereVirialFormulaReadout.Countermodels
open ModifiedMonteCarloFramework.Countermodels

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedVirialCalculationNotPrintedSourceFormulas =>
      PaperFidelity.Separates
        (NamedVirialPressureCalculationAt wrongNamedVirialPressureCalculation)
        wrongNamedVirialPressureCalculation.SourceFormulaAt
  | .canonicalTargetNotNaiveImpracticality =>
      PaperFidelity.Separates
        (canonicalTargetAndNaiveSetup practicalNaiveCanonicalSampling)
        (¬naiveSamplingPractical practicalNaiveCanonicalSampling)
  | .symmetricProposalNotDetailedBalance =>
      PaperFidelity.Separates
        (symmetricProposal symmetricProposalWithoutBalance)
        (detailedBalance symmetricProposalWithoutBalance)
  | .discardedRejectedAttemptsNotCanonicalPopulationBalance =>
      PaperFidelity.Separates
        (rejectionDiscardingPopulationFlow.HasPositiveProbabilityDomain /\
          rejectionDiscardingPopulationFlow.HasSymmetricProposal /\
            rejectionDiscardingPopulationFlow.HasBoltzmannPopulationRatio /\
              rejectionDiscardingPopulationFlow.RetainsDownhillTransition)
        (rejectionDiscardingPopulationFlow.RetainsUphillRejectedAttempts /\
          rejectionDiscardingPopulationFlow.BalancesPopulationFlux)
  | .correctAcceptanceWithoutCanonicalPopulationNotFluxBalance =>
      PaperFidelity.Separates
        (noncanonicalEqualPopulationFlow.HasPositiveProbabilityDomain /\
          noncanonicalEqualPopulationFlow.HasSymmetricProposal /\
            noncanonicalEqualPopulationFlow.RetainsUphillRejectedAttempts /\
              noncanonicalEqualPopulationFlow.RetainsDownhillTransition)
        (noncanonicalEqualPopulationFlow.HasBoltzmannPopulationRatio /\
          noncanonicalEqualPopulationFlow.BalancesPopulationFlux)
  | .pairwiseBalanceNotConfigurationAccessibility =>
      PaperFidelity.Separates
        (pairwiseBalanced balancedDisconnectedUpdate)
        (configurationAccessible balancedDisconnectedUpdate)
  | .globalDetailedBalanceNotFinitePositivePathConnectivity =>
      PaperFidelity.Separates
        disconnectedTwoStateGlobalDetailedBalanceAt
        (disconnectedTwoStateFinitePositiveReachabilityAt false true)
  | .localProposalNotPositiveProposalWindow =>
      PaperFidelity.Separates
        (localProposalSpecified bareLocalProposal)
        (positiveProposalWindow bareLocalProposal)
  | .localProposalNotPeriodicWrap =>
      PaperFidelity.Separates
        (localProposalSpecified bareLocalProposal)
        (periodicWrapImplemented bareLocalProposal)
  | .localProposalNotFiniteMoveProbability =>
      PaperFidelity.Separates
        (localProposalSpecified bareLocalProposal)
        (finiteLocalMoveProbability bareLocalProposal)
  | .localProposalNotSuccessiveParticleAttempts =>
      PaperFidelity.Separates
        (localProposalSpecified bareLocalProposal)
        (successiveParticleAttempts bareLocalProposal)
  | .asymptoticEquilibrationNotFiniteMixingRate =>
      PaperFidelity.Separates
        (asymptoticallyUnbiased asymptoticSamplingWithoutFiniteRate)
        (selectedFiniteRunConverged asymptoticSamplingWithoutFiniteRate)
  | .canonicalSamplingNotAdjacentStepCorrelations =>
      PaperFidelity.Separates
        (samplesSameCanonicalEnsemble canonicalSamplersWithDifferentDynamics)
        (sameAdjacentStepCorrelation canonicalSamplersWithDifferentDynamics)
  | .canonicalSamplingNotDeterministicConfigurationStep =>
      PaperFidelity.Separates
        (FiniteMetropolisRun.EquilibratingCanonicalSampler (3 / 8) ∧
          (FiniteMetropolisRun.kernel (3 / 8)).NonvacuousDistributionEvolutionWithRetainedBranchingAt
            FiniteMetropolisRun.target false ∧
          (FiniteMetropolisRun.kernel (3 / 8)).DeterministicOneStepRealizationAt FiniteMetropolisRun.target)
        ((FiniteMetropolisRun.kernel (3 / 8)).retainedStepDynamics.ForwardDeterministic)
  | .oneStepRealizationNotFullCanonicalHistory =>
      PaperFidelity.Separates
        (FiniteMetropolisRun.EquilibratingCanonicalSampler (3 / 8) ∧
          (FiniteMetropolisRun.kernel (3 / 8)).DeterministicOneStepRealizationAt FiniteMetropolisRun.target)
        ((FiniteMetropolisRun.kernel (3 / 8)).twoCoordinateObservedJoint FiniteMetropolisRun.target 2 =
          ((FiniteMetropolisRun.kernel (3 / 8)).followedBy (FiniteMetropolisRun.kernel (3 / 8))).stepJointLaw
            FiniteMetropolisRun.target)
  | .finitePressureEvidenceNotThermodynamicLimit =>
      PaperFidelity.Separates
        (finiteEquationOfStateEvidence finitePressureEvidenceWithSizeShift)
        (exactThermodynamicLimit finitePressureEvidenceWithSizeShift)
  | .statisticalErrorNotFiniteSizeControl =>
      PaperFidelity.Separates
        (statisticalErrorAssessed finitePressureEvidenceWithSizeShift)
        (finiteSizeSystematicsControlled finitePressureEvidenceWithSizeShift)
  | .onePhasePeriodicCellNotTwoPhaseCoverage =>
      PaperFidelity.Separates
        (onePhasePeriodicRepresentation onePhasePeriodicCell)
        (coversTwoPhaseSystem onePhasePeriodicCell)
  | .periodicReplicaNotRapidPotentialFalloff =>
      PaperFidelity.Separates
        (periodicReplicaDefined periodicReplicaWithoutFalloff)
        (potentialFallsOffRapidly periodicReplicaWithoutFalloff)
  | .periodicReplicaNotMinimumImageReduction =>
      PaperFidelity.Separates
        (periodicReplicaDefined periodicReplicaWithoutFalloff)
        (minimumImageSufficient periodicReplicaWithoutFalloff)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedVirialCalculationNotPrintedSourceFormulas =>
      exact named_virial_pressure_calculation_does_not_supply_source_formulas
  | canonicalTargetNotNaiveImpracticality =>
      obtain ⟨target, practical⟩ :=
        canonical_target_and_naive_setup_do_not_supply_impracticality
      exact ⟨target, fun impractical => impractical practical⟩
  | symmetricProposalNotDetailedBalance =>
      exact symmetric_proposal_does_not_supply_detailed_balance
  | discardedRejectedAttemptsNotCanonicalPopulationBalance =>
      obtain ⟨retained, _notCounted, notBalanced⟩ :=
        discarding_rejected_attempts_destroys_canonical_population_balance
      exact ⟨retained, fun alleged => notBalanced alleged.2⟩
  | correctAcceptanceWithoutCanonicalPopulationNotFluxBalance =>
      obtain ⟨retained, _notCanonical, notBalanced⟩ :=
        correct_acceptance_without_canonical_population_does_not_balance_flux
      exact ⟨retained, fun alleged => notBalanced alleged.2⟩
  | pairwiseBalanceNotConfigurationAccessibility =>
      exact pairwise_balance_does_not_supply_configuration_accessibility
  | globalDetailedBalanceNotFinitePositivePathConnectivity =>
      exact
        global_detailed_balance_does_not_connect_disconnected_markov_components
  | localProposalNotPositiveProposalWindow =>
      obtain ⟨proposal, notPositive, _notWrapped, _notMove, _notAttempts⟩ :=
        local_proposal_alone_does_not_supply_metropolis_accessibility_inputs
      exact ⟨proposal, notPositive⟩
  | localProposalNotPeriodicWrap =>
      obtain ⟨proposal, _notPositive, notWrapped, _notMove, _notAttempts⟩ :=
        local_proposal_alone_does_not_supply_metropolis_accessibility_inputs
      exact ⟨proposal, notWrapped⟩
  | localProposalNotFiniteMoveProbability =>
      obtain ⟨proposal, _notPositive, _notWrapped, notMove, _notAttempts⟩ :=
        local_proposal_alone_does_not_supply_metropolis_accessibility_inputs
      exact ⟨proposal, notMove⟩
  | localProposalNotSuccessiveParticleAttempts =>
      obtain ⟨proposal, _notPositive, _notWrapped, _notMove, notAttempts⟩ :=
        local_proposal_alone_does_not_supply_metropolis_accessibility_inputs
      exact ⟨proposal, notAttempts⟩
  | asymptoticEquilibrationNotFiniteMixingRate =>
      exact asymptotic_convergence_does_not_determine_a_finite_rate
  | canonicalSamplingNotAdjacentStepCorrelations =>
      exact canonical_sampling_does_not_determine_adjacent_step_correlations
  | canonicalSamplingNotDeterministicConfigurationStep =>
      exact FiniteMetropolisRun.canonical_branching_has_a_deterministic_larger_state_realization _ (by norm_num)
  | oneStepRealizationNotFullCanonicalHistory =>
      exact FiniteMetropolisRun.one_step_realization_does_not_supply_the_next_canonical_joint_law
  | finitePressureEvidenceNotThermodynamicLimit =>
      exact finite_equation_of_state_evidence_does_not_establish_thermodynamic_limit
  | statisticalErrorNotFiniteSizeControl =>
      exact statistical_error_assessment_does_not_control_finite_size_systematics
  | onePhasePeriodicCellNotTwoPhaseCoverage =>
      exact one_phase_periodic_representation_does_not_cover_two_phase_systems
  | periodicReplicaNotRapidPotentialFalloff =>
      obtain ⟨replica, notFalloff, _notMinimumImage⟩ :=
        periodic_replica_construction_does_not_supply_minimum_image_reduction
      exact ⟨replica, notFalloff⟩
  | periodicReplicaNotMinimumImageReduction =>
      obtain ⟨replica, _notFalloff, notMinimumImage⟩ :=
        periodic_replica_construction_does_not_supply_minimum_image_reduction
      exact ⟨replica, notMinimumImage⟩

theorem fidelity_certificate
    {T : MetropolisTypes}
    (context : SemanticContext T)
    (finite : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finitePeriodicModel)
    (target : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .canonicalConfigurationTarget)
    (update : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .modifiedImportanceUpdate)
    (equilibrium : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .canonicalEquilibration)
    (rigid : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .rigidSphereSpecialization)
    (virial : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .virialPressure)
    (numerical : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .numericalEquationOfState)
    (scope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scope) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | finitePeriodicModel => exact finite
  | canonicalConfigurationTarget => exact target
  | modifiedImportanceUpdate => exact update
  | canonicalEquilibration => exact equilibrium
  | rigidSphereSpecialization => exact rigid
  | virialPressure => exact virial
  | numericalEquationOfState => exact numerical
  | scope => exact scope

end Fidelity

end PhysicsLogic.Papers.Metropolis1953
