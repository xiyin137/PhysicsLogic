import PhysicsLogic.Papers.Bohm1952.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Bohm1952

All original source claims preserve printed polar Schrödinger formulas, separately postulated actual configuration and deterministic guidance, equivariance without nonequilibrium relaxation, effective measurement branches without fundamental collapse, and nonlocality without controllable signalling.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Bohm1952

open PhysicsLogic.Logic

namespace Fidelity

open HiddenVariableFramework.Countermodels
open BohmGuidanceKinematicsReadout
open BohmStationaryStateReadout
open BohmApparatusPacketReadout
open BohmContextualMeasurementReadout
open BohmEPRCorrelationReadout

def polarFormulaDependencySteps : List StepId :=
  [.retainPolarFormula, .statePolarSetup, .supplyPolarCalculation]

def polarConclusionDependencySteps : List StepId :=
  [.derivePolarConclusion, .statePolarSetup, .supplyPolarCalculation, .retainPolarFormula]

def deterministicMotionDependencySteps : List StepId :=
  [.deriveDeterministicMotion, .stateGuidancePostulates, .supplyTrajectoryCalculation]

def examplesConclusionDependencySteps : List StepId :=
  [.deriveExamplesConclusion, .stateStationarySetup, .supplyStationaryCalculation,
   .stateSlitSetup, .supplySlitCalculation]

def nonlocalManyBodyDependencySteps : List StepId :=
  [.deriveManyBodyNonlocality, .stateManyBodySetup, .supplyManyBodyCalculation]

def transitionConclusionDependencySteps : List StepId :=
  [.deriveTransitionConclusion, .stateTransitionSetup, .supplyTransitionCalculation]

def effectiveCollapseDependencySteps : List StepId :=
  [.deriveEffectiveCollapse, .stateMeasurementSetup, .supplyMeasurementCalculation]

def equilibriumPreservedDependencySteps : List StepId :=
  [.deriveEquilibriumPreservation, .stateEquilibriumSetup, .supplyEquivarianceCalculation]

def relaxationQualifiedDependencySteps : List StepId :=
  [.retainQualifiedRelaxation, .deriveEquilibriumPreservation, .stateEquilibriumSetup,
   .supplyEquivarianceCalculation, .stateRelaxationAssessment]

def contextualConclusionDependencySteps : List StepId :=
  [.deriveContextualConclusion, .stateMomentumRun, .supplyContextualCalculation]

def eprConclusionDependencySteps : List StepId :=
  [.deriveEprConclusion, .stateEprSetup, .supplyEprCalculation]

def radiationConclusionDependencySteps : List StepId :=
  [.deriveRadiationConclusion, .stateRadiationSetup, .supplyRadiationCalculation]

def completionConclusionDependencySteps : List StepId :=
  [.deriveCompletionConclusion, .stateCompletionSetup, .deriveDeterministicMotion,
   .stateGuidancePostulates, .supplyTrajectoryCalculation]

def statisticalDeterminismDependencySteps : List StepId :=
  [.deriveStatisticalDeterminism, .stateBranchingSetup, .stateOutcomeDetermination]

def scopeConclusionDependencySteps : List StepId :=
  [.retainQualifiedScope, .stateScopeAssessment]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .polarSetup, expectedSteps := [.statePolarSetup] },
   { claim := .polarCalculation, expectedSteps := [.supplyPolarCalculation] },
   { claim := .polarFormula, expectedSteps := polarFormulaDependencySteps },
   { claim := .polarConclusion, expectedSteps := polarConclusionDependencySteps },
   { claim := .guidancePostulates, expectedSteps := [.stateGuidancePostulates] },
   { claim := .trajectoryCalculation, expectedSteps := [.supplyTrajectoryCalculation] },
   { claim := .deterministicMotion, expectedSteps := deterministicMotionDependencySteps },
   { claim := .stationarySetup, expectedSteps := [.stateStationarySetup] },
   { claim := .stationaryCalculation, expectedSteps := [.supplyStationaryCalculation] },
   { claim := .slitSetup, expectedSteps := [.stateSlitSetup] },
   { claim := .slitCalculation, expectedSteps := [.supplySlitCalculation] },
   { claim := .examplesConclusion, expectedSteps := examplesConclusionDependencySteps },
   { claim := .manyBodySetup, expectedSteps := [.stateManyBodySetup] },
   { claim := .manyBodyCalculation, expectedSteps := [.supplyManyBodyCalculation] },
   { claim := .nonlocalManyBody, expectedSteps := nonlocalManyBodyDependencySteps },
   { claim := .transitionSetup, expectedSteps := [.stateTransitionSetup] },
   { claim := .transitionCalculation, expectedSteps := [.supplyTransitionCalculation] },
   { claim := .transitionConclusion, expectedSteps := transitionConclusionDependencySteps },
   { claim := .measurementSetup, expectedSteps := [.stateMeasurementSetup] },
   { claim := .measurementCalculation, expectedSteps := [.supplyMeasurementCalculation] },
   { claim := .effectiveCollapse, expectedSteps := effectiveCollapseDependencySteps },
   { claim := .equilibriumSetup, expectedSteps := [.stateEquilibriumSetup] },
   { claim := .equilibriumCalculation, expectedSteps := [.supplyEquivarianceCalculation] },
   { claim := .equilibriumPreserved, expectedSteps := equilibriumPreservedDependencySteps },
   { claim := .relaxationAssessment, expectedSteps := [.stateRelaxationAssessment] },
   { claim := .relaxationQualified, expectedSteps := relaxationQualifiedDependencySteps },
   { claim := .momentumRun, expectedSteps := [.stateMomentumRun] },
   { claim := .contextualCalculation, expectedSteps := [.supplyContextualCalculation] },
   { claim := .contextualConclusion, expectedSteps := contextualConclusionDependencySteps },
   { claim := .eprSetup, expectedSteps := [.stateEprSetup] },
   { claim := .eprCalculation, expectedSteps := [.supplyEprCalculation] },
   { claim := .eprConclusion, expectedSteps := eprConclusionDependencySteps },
   { claim := .radiationSetup, expectedSteps := [.stateRadiationSetup] },
   { claim := .radiationCalculation, expectedSteps := [.supplyRadiationCalculation] },
   { claim := .radiationConclusion, expectedSteps := radiationConclusionDependencySteps },
   { claim := .completionSetup, expectedSteps := [.stateCompletionSetup] },
   { claim := .completionConclusion, expectedSteps := completionConclusionDependencySteps },
   { claim := .branchingSetup, expectedSteps := [.stateBranchingSetup] },
   { claim := .outcomeDetermination, expectedSteps := [.stateOutcomeDetermination] },
   { claim := .statisticalDeterminism, expectedSteps := statisticalDeterminismDependencySteps },
   { claim := .scopeAssessment, expectedSteps := [.stateScopeAssessment] },
   { claim := .scopeConclusion, expectedSteps := scopeConclusionDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .polarSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .polarCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .polarFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .polarConclusion,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .guidancePostulates,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .trajectoryCalculation,
     expectedStatuses := [.importedResult] },
   { claim := .deterministicMotion,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult] },
   { claim := .stationarySetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .stationaryCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .slitSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .slitCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .examplesConclusion,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .manyBodySetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .manyBodyCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .nonlocalManyBody,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .transitionSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .transitionCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .transitionConclusion,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .measurementSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .measurementCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .effectiveCollapse,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .equilibriumSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .equilibriumCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .equilibriumPreserved,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .relaxationAssessment,
     expectedStatuses := [.authorExpectation] },
   { claim := .relaxationQualified,
     expectedStatuses := [.interpretiveInference, .paperDerivation, .physicalPrinciple, .authorExpectation] },
   { claim := .momentumRun,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .contextualCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .contextualConclusion,
     expectedStatuses := [.interpretiveInference, .physicalPrinciple, .paperDerivation] },
   { claim := .eprSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .eprCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .eprConclusion,
     expectedStatuses := [.interpretiveInference, .physicalPrinciple, .paperDerivation] },
   { claim := .radiationSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .radiationCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .radiationConclusion,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .completionSetup,
     expectedStatuses := [.interpretiveInference] },
   { claim := .completionConclusion,
     expectedStatuses := [.interpretiveInference, .paperDerivation, .physicalPrinciple, .importedResult] },
   { claim := .branchingSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .outcomeDetermination,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .statisticalDeterminism,
     expectedStatuses := [.interpretiveInference, .physicalPrinciple] },
   { claim := .scopeAssessment,
     expectedStatuses := [.openObligation] },
   { claim := .scopeConclusion,
     expectedStatuses := [.interpretiveInference, .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .schrodingerDecomposition, expectedRoutes := [] },
   { route := .configurationGuidance, expectedRoutes := [] },
   { route := .oneParticleExamples, expectedRoutes := [] },
   { route := .manyBodyTransitions, expectedRoutes := [] },
   { route := .measurementPackets, expectedRoutes := [] },
   { route := .equilibriumStatistics, expectedRoutes := [] },
   { route := .contextualObservables, expectedRoutes := [] },
   { route := .eprNonlocality, expectedRoutes := [] },
   { route := .radiationField, expectedRoutes := [] },
   { route := .completionAndScope, expectedRoutes := [.configurationGuidance] }]

inductive BoundaryId where
  | actualGuidanceExistenceNotUniqueHistory
  | uniqueEncodedStateNotConfigurationRecovery
  | endpointBornTransportNotGuidanceHistory
  | conservedBornDensityNotNodeFreePolarChart
  | namedPolarReductionNotPrintedEquations
  | continuityEquationNotActualConfiguration
  | equivarianceNotArbitraryNonequilibriumRelaxation
  | effectiveBranchSelectionNotFundamentalCollapse
  | instantaneousConfigurationInfluenceNotSignal
  | phaseGradientMomentumNotMassNormalizedVelocity
  | positiveStationaryEnergyNotParticleMotion
  | stationaryRestNotPositiveEnergyOrigin
  | stationaryRestNotVanishingQuantumPotential
  | stationaryRestNotClassicalQuantumForceBalance
  | correlatedPacketCentersNotSeparatedBranches
  | separatedPacketsNotActualOccupiedBranch
  | occupiedPacketNotFundamentalWaveCollapse
  | bornWeightedBranchesNotOnticOutcomeBranching
  | waveSquaredWeightsNotEnsembleProbabilityAgreement
  | sameSystemConfigurationNotSameContextualOutcome
  | apparatusConfigurationDifferenceNotDistinctDistributions
  | apparatusContextNotOneHiddenVariableDistribution
  | measuredMomentumNotPremeasurementParticleMomentum
  | eprCorrelationsNotRemoteConfigurationInfluence
  | unchangedMarginalNotLocalParticleMotion
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .actualGuidanceExistenceNotUniqueHistory =>
      PaperFidelity.Separates
        ((GuidanceFlow.Countermodels.squareRootHistory (fun _ => 0)).SolvesOn 0 0 1 ∧
          (GuidanceFlow.Countermodels.squareRootHistory (fun time => time ^ 2)).SolvesOn 0 0 1)
        (Set.EqOn (fun _ : ℝ => (0 : ℝ)) (fun time => time ^ 2) (Set.uIcc (0 : ℝ) 1))
  | .uniqueEncodedStateNotConfigurationRecovery =>
      PaperFidelity.Separates
        (GuidanceFlow.Countermodels.stateDynamics.UniqueForwardEvolutionAt 1 (GuidanceFlow.Countermodels.squaredState 1) ∧
          GuidanceFlow.Countermodels.squaredState 1 = GuidanceFlow.Countermodels.squaredState (-1) ∧ (1 : ℝ) ≠ -1)
        (∃ decode : ℝ → ℝ, Function.LeftInverse decode GuidanceFlow.Countermodels.squaredState)
  | .endpointBornTransportNotGuidanceHistory =>
      PaperFidelity.Separates
        (GuidanceTransportCountermodels.endpointModel.NonvacuousBornEquivarianceAt 0 1)
        ((GuidanceFlow.Countermodels.closedExcursion 0).SolvesOn 0 0 1)
  | .conservedBornDensityNotNodeFreePolarChart =>
      PaperFidelity.Separates
        ((∀ point, PolarCurrent.Countermodels.nodeProfile.density point =
          Complex.normSq (PolarCurrent.Countermodels.nodeProfile.wave point)) ∧
          PhysicsLogic.Framework.CoordinateCurrent.NonvacuousLocalBalance
            PolarCurrent.Countermodels.nodeProfile.probabilityCurrent
            PolarCurrent.Countermodels.nodeProfile.domain)
        PolarCurrent.Countermodels.nodeProfile.BornCurrentResult
  | .namedPolarReductionNotPrintedEquations =>
      PaperFidelity.Separates
        (hasNamedPolarReductionCalculation wrongPolarReductionFormulaModel)
        (realizesPrintedPolarReductionEquations wrongPolarReductionFormulaModel)
  | .continuityEquationNotActualConfiguration =>
      PaperFidelity.Separates
        (continuityEquationDerived conservedDensityWithoutActualConfiguration)
        (actualConfigurationPostulated conservedDensityWithoutActualConfiguration)
  | .equivarianceNotArbitraryNonequilibriumRelaxation =>
      PaperFidelity.Separates
        (StationaryGaussianOscillator.StationaryDynamicsAt ∧
          (StationaryGaussianOscillator.model 0).NonvacuousBornEquivarianceAt 0 1 ∧
            ∀ time, (StationaryGaussianOscillator.model 1).CommonTransportAt 0 time)
        (∃ time, (StationaryGaussianOscillator.model 1).QuantumEquilibriumAt time)
  | .effectiveBranchSelectionNotFundamentalCollapse =>
      PaperFidelity.Separates
        (branchPacketsSeparated occupiedSeparatedBranchWithoutFundamentalCollapse)
        (fundamentalCollapse occupiedSeparatedBranchWithoutFundamentalCollapse)
  | .instantaneousConfigurationInfluenceNotSignal =>
      PaperFidelity.Separates
        (instantaneousInfluence instantaneousInfluenceWithoutControllableSignal)
        (controllableSignal instantaneousInfluenceWithoutControllableSignal)
  | .phaseGradientMomentumNotMassNormalizedVelocity =>
      PaperFidelity.Separates
        (0 < wronglyNormalizedGuidanceVelocity.particleMass ∧
          wronglyNormalizedGuidanceVelocity.actualParticleMomentum =
            wronglyNormalizedGuidanceVelocity.phaseGradient)
        wronglyNormalizedGuidanceVelocity.HasSourceGuidanceKinematics
  | .positiveStationaryEnergyNotParticleMotion =>
      PaperFidelity.Separates
        (StationaryGaussianOscillator.StationaryDynamicsAt ∧
          (StationaryGaussianOscillator.model 0).NormalizedBornStateAt 0 ∧
            0 < StationaryGaussianOscillator.energy 0)
        (StationaryGaussianOscillator.guidanceVelocity 0 0 ≠ 0)
  | .stationaryRestNotVanishingQuantumPotential =>
      PaperFidelity.Separates
        (StationaryGaussianOscillator.StationaryDynamicsAt ∧
          (StationaryGaussianOscillator.model 0).NormalizedBornStateAt 0 ∧
            StationaryGaussianOscillator.guidanceVelocity 0 0 = 0)
        (StationaryGaussianOscillator.quantumPotential 0 = 0)
  | .stationaryRestNotPositiveEnergyOrigin =>
      PaperFidelity.Separates
        (StationaryGaussianOscillator.EnergyShiftedStationaryDynamicsAt (-1) ∧
          PhysicsLogic.Framework.GuidedDensityTransport.bornMeasure MeasureTheory.volume
            (StationaryGaussianOscillator.shiftedWave (-1) 0) =
          PhysicsLogic.Framework.GuidedDensityTransport.bornMeasure MeasureTheory.volume
            (StationaryGaussianOscillator.wave 0))
        (0 < StationaryGaussianOscillator.shiftedEnergy (-1) 0)
  | .stationaryRestNotClassicalQuantumForceBalance =>
      PaperFidelity.Separates
        (unbalancedStationaryQuantumForce.particleVelocity = 0 ∧
          0 < unbalancedStationaryQuantumForce.totalEnergy)
        unbalancedStationaryQuantumForce.HasSourceStationaryEnergyBalance
  | .correlatedPacketCentersNotSeparatedBranches =>
      PaperFidelity.Separates
        (correlatedButOverlappingApparatusPackets.leftPacketCenter =
            correlatedButOverlappingApparatusPackets.couplingStrength *
              correlatedButOverlappingApparatusPackets.interactionDuration *
                correlatedButOverlappingApparatusPackets.leftEigenvalue ∧
          correlatedButOverlappingApparatusPackets.rightPacketCenter =
            correlatedButOverlappingApparatusPackets.couplingStrength *
              correlatedButOverlappingApparatusPackets.interactionDuration *
                correlatedButOverlappingApparatusPackets.rightEigenvalue)
        correlatedButOverlappingApparatusPackets.HasSeparatedSourcePacketBranches
  | .separatedPacketsNotActualOccupiedBranch =>
      PaperFidelity.Separates
        (separatedPacketsWithoutActualOccupancy.HasSeparatedSourcePacketBranches ∧
          separatedPacketsWithoutActualOccupancy.HasSourceBornEnsembleWeights)
        separatedPacketsWithoutActualOccupancy.HasOneActualOccupiedBranch
  | .occupiedPacketNotFundamentalWaveCollapse =>
      PaperFidelity.Separates
        sourceSeparatedApparatusPackets.HasOneActualOccupiedBranch
        sourceSeparatedApparatusPackets.HasFundamentalWaveCollapse
  | .bornWeightedBranchesNotOnticOutcomeBranching =>
      PaperFidelity.Separates
        sourceSeparatedApparatusPackets.HasSourceBornEnsembleWeights
        sourceSeparatedApparatusPackets.HasOnticallyMultipleOutcomes
  | .waveSquaredWeightsNotEnsembleProbabilityAgreement =>
      PaperFidelity.Separates
        (wrongApparatusEnsembleWeights.leftBornWeight =
            wrongApparatusEnsembleWeights.leftWaveCoefficientMagnitude ^ 2 ∧
          wrongApparatusEnsembleWeights.rightBornWeight =
            wrongApparatusEnsembleWeights.rightWaveCoefficientMagnitude ^ 2)
        wrongApparatusEnsembleWeights.HasSourceBornEnsembleWeights
  | .sameSystemConfigurationNotSameContextualOutcome =>
      PaperFidelity.Separates
        sourceContextualMeasurement.HasSourceSystemApparatusOutcomeDetermination
        (sourceContextualMeasurement.recordedPositionOutcome =
          sourceContextualMeasurement.recordedMomentumOutcome)
  | .apparatusConfigurationDifferenceNotDistinctDistributions =>
      PaperFidelity.Separates
        (falselyApparatusIndependentDistribution.positionApparatusConfiguration ≠
          falselyApparatusIndependentDistribution.momentumApparatusConfiguration)
        falselyApparatusIndependentDistribution.HasSourceApparatusDependentContexts
  | .apparatusContextNotOneHiddenVariableDistribution =>
      PaperFidelity.Separates
        sourceContextualMeasurement.HasSourceApparatusDependentContexts
        sourceContextualMeasurement.HasOneApparatusIndependentHiddenDistribution
  | .measuredMomentumNotPremeasurementParticleMomentum =>
      PaperFidelity.Separates
        sourceContextualMeasurement.HasSourceSystemApparatusOutcomeDetermination
        (sourceContextualMeasurement.recordedMomentumOutcome =
          sourceContextualMeasurement.premeasurementParticleMomentum)
  | .eprCorrelationsNotRemoteConfigurationInfluence =>
      PaperFidelity.Separates
        sourceCorrelationsWithoutRemoteResponse.HasSourceEPRStateCorrelations
        sourceCorrelationsWithoutRemoteResponse.HasInstantaneousRemoteConfigurationResponse
  | .unchangedMarginalNotLocalParticleMotion =>
      PaperFidelity.Separates
        sourceEPRCorrelations.HasNoOperationalMarginalSignal
        (sourceEPRCorrelations.remoteMomentumBeforeChoice =
          sourceEPRCorrelations.remoteMomentumAfterChoice)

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
  | actualGuidanceExistenceNotUniqueHistory =>
      have witness := GuidanceFlow.Countermodels.actual_guidance_existence_does_not_establish_uniqueness
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2.1⟩
  | uniqueEncodedStateNotConfigurationRecovery =>
      have witness := GuidanceFlow.Countermodels.unique_encoded_state_does_not_recover_a_unique_configuration
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1⟩, witness.2.2.2⟩
  | endpointBornTransportNotGuidanceHistory =>
      have witness := GuidanceTransportCountermodels.correct_born_pushforwards_do_not_establish_guidance
      exact ⟨witness.1, witness.2 0⟩
  | conservedBornDensityNotNodeFreePolarChart =>
      have witness := PolarCurrent.Countermodels.smooth_conserved_born_density_does_not_remove_nodes
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | namedPolarReductionNotPrintedEquations =>
      exact named_polar_reduction_does_not_supply_printed_equations
  | continuityEquationNotActualConfiguration =>
      exact continuity_equation_does_not_supply_an_actual_configuration
  | equivarianceNotArbitraryNonequilibriumRelaxation =>
      have displaced := StationaryGaussianOscillator.the_actual_displaced_ensemble_never_reaches_exact_born_equilibrium
      exact ⟨⟨StationaryGaussianOscillator.the_same_stationary_wave_and_flow_realize_the_dynamics,
        StationaryGaussianOscillator.the_actual_stationary_ensemble_has_nonvacuous_born_equivariance,
        displaced.1⟩, displaced.2⟩
  | effectiveBranchSelectionNotFundamentalCollapse =>
      exact effective_branch_selection_does_not_require_fundamental_collapse
  | instantaneousConfigurationInfluenceNotSignal =>
      exact instantaneous_configuration_influence_does_not_itself_supply_a_signal
  | phaseGradientMomentumNotMassNormalizedVelocity =>
      rcases phase_gradient_momentum_does_not_supply_mass_normalized_velocity with
        ⟨positiveMass, phaseMomentum, wrongVelocity⟩
      exact ⟨⟨positiveMass, phaseMomentum⟩, wrongVelocity⟩
  | positiveStationaryEnergyNotParticleMotion =>
      have witness := StationaryGaussianOscillator.actual_positive_energy_does_not_require_particle_motion
      exact ⟨⟨StationaryGaussianOscillator.the_same_stationary_wave_and_flow_realize_the_dynamics,
        witness.1, witness.2.1⟩, witness.2.2⟩
  | stationaryRestNotVanishingQuantumPotential =>
      have witness := StationaryGaussianOscillator.actual_stationary_rest_does_not_remove_the_quantum_potential
      exact ⟨⟨StationaryGaussianOscillator.the_same_stationary_wave_and_flow_realize_the_dynamics,
        witness.1, witness.2.1⟩, witness.2.2⟩
  | stationaryRestNotPositiveEnergyOrigin =>
      have witness := StationaryGaussianOscillator.normalized_stationary_rest_does_not_require_positive_total_energy
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | stationaryRestNotClassicalQuantumForceBalance =>
      rcases stationary_rest_does_not_supply_classical_quantum_force_balance with
        ⟨atRest, positiveEnergy, unbalanced⟩
      exact ⟨⟨atRest, positiveEnergy⟩, unbalanced⟩
  | correlatedPacketCentersNotSeparatedBranches =>
      rcases correlated_packet_centers_do_not_supply_nonoverlap with
        ⟨leftCenter, rightCenter, overlap⟩
      exact ⟨⟨leftCenter, rightCenter⟩, overlap⟩
  | separatedPacketsNotActualOccupiedBranch =>
      rcases separated_packets_do_not_select_an_actual_occupied_branch with
        ⟨separated, bornWeights, unoccupied⟩
      exact ⟨⟨separated, bornWeights⟩, unoccupied⟩
  | occupiedPacketNotFundamentalWaveCollapse =>
      exact occupied_packet_does_not_remove_the_other_wave_branch
  | bornWeightedBranchesNotOnticOutcomeBranching =>
      exact born_weighted_branches_do_not_imply_multiple_actual_outcomes
  | waveSquaredWeightsNotEnsembleProbabilityAgreement =>
      rcases squared_wave_weights_do_not_supply_ensemble_probability_agreement with
        ⟨leftWeight, rightWeight, wrongEnsemble⟩
      exact ⟨⟨leftWeight, rightWeight⟩, wrongEnsemble⟩
  | sameSystemConfigurationNotSameContextualOutcome =>
      exact identical_system_configuration_does_not_determine_contextual_outcome
  | apparatusConfigurationDifferenceNotDistinctDistributions =>
      exact different_apparatus_configurations_do_not_fix_distribution_context
  | apparatusContextNotOneHiddenVariableDistribution =>
      exact contextual_apparatuses_do_not_share_one_hidden_variable_distribution
  | measuredMomentumNotPremeasurementParticleMomentum =>
      exact measured_momentum_need_not_equal_premeasurement_particle_momentum
  | eprCorrelationsNotRemoteConfigurationInfluence =>
      exact epr_state_correlations_do_not_supply_remote_configuration_influence
  | unchangedMarginalNotLocalParticleMotion =>
      exact unchanged_operational_marginal_does_not_imply_local_particle_motion

theorem fidelity_certificate
    {T : BohmTypes}
    (context : SemanticContext T)
    (schrodingerDecomposition : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .schrodingerDecomposition)
    (configurationGuidance : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .configurationGuidance)
    (oneParticleExamples : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .oneParticleExamples)
    (manyBodyTransitions : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .manyBodyTransitions)
    (measurementPackets : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .measurementPackets)
    (equilibriumStatistics : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .equilibriumStatistics)
    (contextualObservables : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .contextualObservables)
    (eprNonlocality : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .eprNonlocality)
    (radiationField : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .radiationField)
    (completionAndScope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completionAndScope)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | schrodingerDecomposition => exact schrodingerDecomposition
  | configurationGuidance => exact configurationGuidance
  | oneParticleExamples => exact oneParticleExamples
  | manyBodyTransitions => exact manyBodyTransitions
  | measurementPackets => exact measurementPackets
  | equilibriumStatistics => exact equilibriumStatistics
  | contextualObservables => exact contextualObservables
  | eprNonlocality => exact eprNonlocality
  | radiationField => exact radiationField
  | completionAndScope => exact completionAndScope

end Fidelity

namespace SemanticContext

theorem certified_guidance_route_retains_actual_selected_trajectory
    {T : BohmTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .configurationGuidance) : context.framework.ActualSelectedTrajectory := by
  have conclusion : context.interpretAtom .deterministicContinuousMotion :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .configurationGuidance .deterministicMotion (.atom .deterministicContinuousMotion)
      certificate
      (by change ClaimId.deterministicMotion ∈ guidanceRoute.outputs; decide)
      (by rfl)
  exact conclusion.2.2.2.2.2.2.2

theorem certified_equilibrium_route_retains_actual_guidance
    {T : BohmTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .equilibriumStatistics) :
    context.framework.ActualGuidedEnsemble := by
  have conclusion : context.interpretAtom .equilibriumPreservation :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .equilibriumStatistics .equilibriumPreserved (.atom .equilibriumPreservation)
      certificate
      (by change ClaimId.equilibriumPreserved ∈ equilibriumRoute.outputs; decide)
      (by rfl)
  exact conclusion.2

theorem certified_polar_route_retains_actual_born_current
    {T : BohmTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .schrodingerDecomposition) :
    context.framework.coordinatePolarModel.BornCurrentResult := by
  have conclusion : context.interpretAtom .continuityAndQuantumHamiltonJacobi :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .schrodingerDecomposition .polarConclusion (.atom .continuityAndQuantumHamiltonJacobi)
      certificate
      (by change ClaimId.polarConclusion ∈ schrodingerRoute.outputs; decide)
      (by rfl)
  exact context.framework.printed_polar_equations_give_actual_born_current conclusion.2.2.2.2

end SemanticContext

end PhysicsLogic.Papers.Bohm1952
