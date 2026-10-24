import PhysicsLogic.Philosophy.DescriptiveCompleteness
import PhysicsLogic.Philosophy.MathematicsAndNature
import PhysicsLogic.Philosophy.Measurement
import PhysicsLogic.Philosophy.Probability
import PhysicsLogic.Philosophy.ProbabilityRoles
import PhysicsLogic.Paradigm.Dynamics
import PhysicsLogic.Paradigm.QuantumInterpretiveCommitments
import PhysicsLogic.Framework.GuidedDensityEquivariance
import PhysicsLogic.Papers.Bohm1952.PolarCurrent
import PhysicsLogic.Papers.Bohm1952.GuidanceFlow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Bohm 1952

This module parses the central logic of both 1952 papers, *A Suggested
Interpretation of the Quantum Theory in Terms of "Hidden" Variables. I* and
*II*. It separates consequences of the Schrödinger equation from the added
physical postulates about actual configurations, guidance, ensemble
equilibrium, apparatus configurations, and the physical status of the wave.

Differential-equation manipulations, packet calculations, scattering
calculations, electromagnetic-field calculations, and the proposed
relaxation argument remain explicit proposition-valued hypotheses. The Lean
theorems expose exactly which of those inputs are used in each conclusion.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Bohm1952

open PhysicsLogic.Philosophy
open PhysicsLogic.Philosophy.DescriptiveCompleteness
open PhysicsLogic.Philosophy.MathematicsAndNature
open PhysicsLogic.Philosophy.Measurement
open PhysicsLogic.Philosophy.Probability
open PhysicsLogic.Philosophy.ProbabilityRoles
open PhysicsLogic.Philosophy.Representation
open PhysicsLogic.Paradigm
open PhysicsLogic.Paradigm.Dynamics
open PhysicsLogic.Paradigm.QuantumInterpretiveCommitments
open PhysicsLogic.Framework

universe u

structure BohmTypes where
  Description : Type u
  PhysicalElement : Type u
  Wave : Type u
  Amplitude : Type u
  Phase : Type u
  Density : Type u
  Configuration : Type u
  configurationMeasurable : MeasurableSpace Configuration
  Momentum : Type u
  Potential : Type u
  State : Type u
  Time : Type u
  System : Type u
  Apparatus : Type u
  Intervention : Type u
  Procedure : Type u
  Quantity : Type u
  Value : Type u
  Record : Type u
  Observable : Type u
  Outcome : Type u
  Ensemble : Type u
  Regime : Type u
  Supplement : Type u
  Branch : Type u
  RadiationMode : Type u

attribute [instance] BohmTypes.configurationMeasurable

/-- Bohm's continuity-equation route to equilibrium preservation. -/
inductive BohmGuidedDensityEquivarianceDerivation where
  | schrodingerContinuityGuidanceAndEnsembleConservation
deriving DecidableEq, Repr

/-- Part I's actual configuration, phase-gradient momentum, and guided motion. -/
structure BohmGuidanceKinematicsReadout where
  particleMass : Real
  phaseGradient : Real
  actualParticleMomentum : Real
  guidanceVelocity : Real
  initialConfiguration : Real
  laterConfiguration : Real
  elapsedTime : Real

namespace BohmGuidanceKinematicsReadout

def HasSourceGuidanceKinematics
    (readout : BohmGuidanceKinematicsReadout) : Prop :=
  0 < readout.particleMass ∧
    readout.actualParticleMomentum = readout.phaseGradient ∧
      readout.guidanceVelocity =
          readout.phaseGradient / readout.particleMass ∧
        0 < readout.elapsedTime ∧
          readout.laterConfiguration =
            readout.initialConfiguration +
              readout.guidanceVelocity * readout.elapsedTime

noncomputable def sourceMovingGuidance : BohmGuidanceKinematicsReadout where
  particleMass := 2
  phaseGradient := 4
  actualParticleMomentum := 4
  guidanceVelocity := 2
  initialConfiguration := 1
  laterConfiguration := 3
  elapsedTime := 1

noncomputable def wronglyNormalizedGuidanceVelocity :
    BohmGuidanceKinematicsReadout :=
  { sourceMovingGuidance with guidanceVelocity := 4 }

theorem source_guidance_retains_phase_gradient_momentum_and_velocity :
    sourceMovingGuidance.HasSourceGuidanceKinematics := by
  norm_num [HasSourceGuidanceKinematics, sourceMovingGuidance]
  rfl

theorem phase_gradient_momentum_does_not_supply_mass_normalized_velocity :
    0 < wronglyNormalizedGuidanceVelocity.particleMass ∧
      wronglyNormalizedGuidanceVelocity.actualParticleMomentum =
          wronglyNormalizedGuidanceVelocity.phaseGradient ∧
        ¬wronglyNormalizedGuidanceVelocity.HasSourceGuidanceKinematics := by
  norm_num [HasSourceGuidanceKinematics,
    wronglyNormalizedGuidanceVelocity, sourceMovingGuidance]

end BohmGuidanceKinematicsReadout

/-- The stationary `s`-state has zero particle motion but nonzero total energy. -/
structure BohmStationaryStateReadout where
  particleMass : Real
  phaseGradient : Real
  particleMomentum : Real
  particleVelocity : Real
  particleKineticEnergy : Real
  classicalPotentialEnergy : Real
  quantumPotentialEnergy : Real
  totalEnergy : Real
  classicalForce : Real
  quantumForce : Real

namespace BohmStationaryStateReadout

def HasSourceStationaryEnergyBalance
    (readout : BohmStationaryStateReadout) : Prop :=
  0 < readout.particleMass ∧
    readout.phaseGradient = 0 ∧
      readout.particleMomentum = readout.phaseGradient ∧
        readout.particleVelocity =
            readout.particleMomentum / readout.particleMass ∧
          readout.particleKineticEnergy =
              readout.particleMomentum ^ 2 /
                (2 * readout.particleMass) ∧
            readout.totalEnergy =
                  readout.particleKineticEnergy +
                    readout.classicalPotentialEnergy +
                      readout.quantumPotentialEnergy ∧
                readout.classicalForce + readout.quantumForce = 0

noncomputable def sourceStationaryState : BohmStationaryStateReadout where
  particleMass := 2
  phaseGradient := 0
  particleMomentum := 0
  particleVelocity := 0
  particleKineticEnergy := 0
  classicalPotentialEnergy := -1
  quantumPotentialEnergy := 3
  totalEnergy := 2
  classicalForce := -4
  quantumForce := 4

noncomputable def unbalancedStationaryQuantumForce :
    BohmStationaryStateReadout :=
  { sourceStationaryState with quantumForce := 0 }

theorem source_stationary_particle_has_zero_motion_and_positive_energy :
    sourceStationaryState.HasSourceStationaryEnergyBalance ∧
      sourceStationaryState.particleVelocity = 0 ∧
        0 < sourceStationaryState.totalEnergy := by
  norm_num [HasSourceStationaryEnergyBalance, sourceStationaryState]
  rfl

theorem positive_stationary_energy_does_not_require_particle_motion :
    0 < sourceStationaryState.totalEnergy ∧
      ¬(sourceStationaryState.particleVelocity ≠ 0) := by
  norm_num [sourceStationaryState]

theorem stationary_rest_does_not_remove_the_quantum_potential :
    sourceStationaryState.particleVelocity = 0 ∧
      ¬(sourceStationaryState.quantumPotentialEnergy = 0) := by
  norm_num [sourceStationaryState]

theorem stationary_rest_does_not_supply_classical_quantum_force_balance :
    unbalancedStationaryQuantumForce.particleVelocity = 0 ∧
      0 < unbalancedStationaryQuantumForce.totalEnergy ∧
        ¬unbalancedStationaryQuantumForce.HasSourceStationaryEnergyBalance := by
  norm_num [HasSourceStationaryEnergyBalance,
    unbalancedStationaryQuantumForce, sourceStationaryState]

end BohmStationaryStateReadout

/-- Part II's separated apparatus packets, actual occupancy, and Born weights. -/
structure BohmApparatusPacketReadout where
  couplingStrength : Real
  interactionDuration : Real
  initialPacketWidth : Real
  leftEigenvalue : Real
  rightEigenvalue : Real
  leftPacketCenter : Real
  rightPacketCenter : Real
  actualApparatusConfiguration : Real
  leftWaveCoefficientMagnitude : Real
  rightWaveCoefficientMagnitude : Real
  leftBornWeight : Real
  rightBornWeight : Real
  leftEnsembleProbability : Real
  rightEnsembleProbability : Real
  actualOccupiedOutcomeCount : Nat

namespace BohmApparatusPacketReadout

def HasSeparatedSourcePacketBranches
    (readout : BohmApparatusPacketReadout) : Prop :=
  0 < readout.couplingStrength ∧
    0 < readout.interactionDuration ∧
      0 < readout.initialPacketWidth ∧
        readout.leftEigenvalue ≠ readout.rightEigenvalue ∧
          readout.leftPacketCenter =
              readout.couplingStrength * readout.interactionDuration *
                readout.leftEigenvalue ∧
            readout.rightPacketCenter =
                readout.couplingStrength * readout.interactionDuration *
                  readout.rightEigenvalue ∧
              readout.initialPacketWidth <
                |readout.rightPacketCenter - readout.leftPacketCenter|

def HasOneActualOccupiedBranch
    (readout : BohmApparatusPacketReadout) : Prop :=
  |readout.actualApparatusConfiguration - readout.leftPacketCenter| <
      readout.initialPacketWidth / 2 ∧
    readout.initialPacketWidth / 2 ≤
        |readout.actualApparatusConfiguration - readout.rightPacketCenter| ∧
      readout.actualOccupiedOutcomeCount = 1

def HasSourceBornEnsembleWeights
    (readout : BohmApparatusPacketReadout) : Prop :=
  0 < readout.leftWaveCoefficientMagnitude ∧
    0 < readout.rightWaveCoefficientMagnitude ∧
      readout.leftBornWeight =
          readout.leftWaveCoefficientMagnitude ^ 2 ∧
        readout.rightBornWeight =
            readout.rightWaveCoefficientMagnitude ^ 2 ∧
          readout.leftBornWeight + readout.rightBornWeight = 1 ∧
            readout.leftEnsembleProbability = readout.leftBornWeight ∧
              readout.rightEnsembleProbability = readout.rightBornWeight

def HasSourcePacketMeasurement
    (readout : BohmApparatusPacketReadout) : Prop :=
  readout.HasSeparatedSourcePacketBranches ∧
    readout.HasOneActualOccupiedBranch ∧
      readout.HasSourceBornEnsembleWeights

def HasFundamentalWaveCollapse
    (readout : BohmApparatusPacketReadout) : Prop :=
  readout.rightWaveCoefficientMagnitude = 0

def HasOnticallyMultipleOutcomes
    (readout : BohmApparatusPacketReadout) : Prop :=
  2 ≤ readout.actualOccupiedOutcomeCount

noncomputable def sourceSeparatedApparatusPackets :
    BohmApparatusPacketReadout where
  couplingStrength := 1
  interactionDuration := 1
  initialPacketWidth := 1
  leftEigenvalue := 0
  rightEigenvalue := 2
  leftPacketCenter := 0
  rightPacketCenter := 2
  actualApparatusConfiguration := 1 / 4
  leftWaveCoefficientMagnitude := 3 / 5
  rightWaveCoefficientMagnitude := 4 / 5
  leftBornWeight := 9 / 25
  rightBornWeight := 16 / 25
  leftEnsembleProbability := 9 / 25
  rightEnsembleProbability := 16 / 25
  actualOccupiedOutcomeCount := 1

noncomputable def separatedPacketsWithoutActualOccupancy :
    BohmApparatusPacketReadout :=
  { sourceSeparatedApparatusPackets with
    actualApparatusConfiguration := 1 }

noncomputable def correlatedButOverlappingApparatusPackets :
    BohmApparatusPacketReadout :=
  { sourceSeparatedApparatusPackets with initialPacketWidth := 3 }

noncomputable def wrongApparatusEnsembleWeights :
    BohmApparatusPacketReadout :=
  { sourceSeparatedApparatusPackets with leftEnsembleProbability := 1 }

theorem source_packets_have_one_actual_outcome_and_two_born_weights :
    sourceSeparatedApparatusPackets.HasSourcePacketMeasurement ∧
      sourceSeparatedApparatusPackets.leftBornWeight = (9 / 25 : Real) ∧
        sourceSeparatedApparatusPackets.rightBornWeight =
          (16 / 25 : Real) := by
  norm_num [HasSourcePacketMeasurement, HasSeparatedSourcePacketBranches,
    HasOneActualOccupiedBranch, HasSourceBornEnsembleWeights,
    sourceSeparatedApparatusPackets, abs_of_nonneg, abs_of_nonpos]
  rfl

theorem separated_packets_do_not_select_an_actual_occupied_branch :
    separatedPacketsWithoutActualOccupancy.HasSeparatedSourcePacketBranches ∧
      separatedPacketsWithoutActualOccupancy.HasSourceBornEnsembleWeights ∧
        ¬separatedPacketsWithoutActualOccupancy.HasOneActualOccupiedBranch := by
  norm_num [HasSeparatedSourcePacketBranches, HasOneActualOccupiedBranch,
    HasSourceBornEnsembleWeights, separatedPacketsWithoutActualOccupancy,
    sourceSeparatedApparatusPackets, abs_of_nonneg, abs_of_nonpos]
  rfl

theorem correlated_packet_centers_do_not_supply_nonoverlap :
    correlatedButOverlappingApparatusPackets.leftPacketCenter =
        correlatedButOverlappingApparatusPackets.couplingStrength *
          correlatedButOverlappingApparatusPackets.interactionDuration *
            correlatedButOverlappingApparatusPackets.leftEigenvalue ∧
      correlatedButOverlappingApparatusPackets.rightPacketCenter =
        correlatedButOverlappingApparatusPackets.couplingStrength *
          correlatedButOverlappingApparatusPackets.interactionDuration *
            correlatedButOverlappingApparatusPackets.rightEigenvalue ∧
        ¬correlatedButOverlappingApparatusPackets.HasSeparatedSourcePacketBranches := by
  norm_num [HasSeparatedSourcePacketBranches,
    correlatedButOverlappingApparatusPackets,
    sourceSeparatedApparatusPackets, abs_of_nonneg]

theorem occupied_packet_does_not_remove_the_other_wave_branch :
    sourceSeparatedApparatusPackets.HasOneActualOccupiedBranch ∧
      ¬sourceSeparatedApparatusPackets.HasFundamentalWaveCollapse := by
  norm_num [HasOneActualOccupiedBranch, HasFundamentalWaveCollapse,
    sourceSeparatedApparatusPackets, abs_of_nonneg, abs_of_nonpos]

theorem born_weighted_branches_do_not_imply_multiple_actual_outcomes :
    sourceSeparatedApparatusPackets.HasSourceBornEnsembleWeights ∧
      ¬sourceSeparatedApparatusPackets.HasOnticallyMultipleOutcomes := by
  norm_num [HasSourceBornEnsembleWeights, HasOnticallyMultipleOutcomes,
    sourceSeparatedApparatusPackets]
  rfl

theorem squared_wave_weights_do_not_supply_ensemble_probability_agreement :
    wrongApparatusEnsembleWeights.leftBornWeight =
        wrongApparatusEnsembleWeights.leftWaveCoefficientMagnitude ^ 2 ∧
      wrongApparatusEnsembleWeights.rightBornWeight =
        wrongApparatusEnsembleWeights.rightWaveCoefficientMagnitude ^ 2 ∧
        ¬wrongApparatusEnsembleWeights.HasSourceBornEnsembleWeights := by
  norm_num [HasSourceBornEnsembleWeights, wrongApparatusEnsembleWeights,
    sourceSeparatedApparatusPackets]

end BohmApparatusPacketReadout

/-- Part II's apparatus-dependent contexts evade a system-only value assignment. -/
structure BohmContextualMeasurementReadout where
  initialElectronConfiguration : Real
  premeasurementParticleMomentum : Real
  positionApparatusConfiguration : Real
  momentumApparatusConfiguration : Real
  positionContextDistributionWeight : Real
  momentumContextDistributionWeight : Real
  recordedPositionOutcome : Real
  recordedMomentumOutcome : Real

namespace BohmContextualMeasurementReadout

def HasSourceApparatusDependentContexts
    (readout : BohmContextualMeasurementReadout) : Prop :=
  readout.positionApparatusConfiguration ≠
      readout.momentumApparatusConfiguration ∧
    0 < readout.positionContextDistributionWeight ∧
      readout.positionContextDistributionWeight < 1 ∧
        0 < readout.momentumContextDistributionWeight ∧
          readout.momentumContextDistributionWeight < 1 ∧
            readout.positionContextDistributionWeight ≠
              readout.momentumContextDistributionWeight

def HasSourceSystemApparatusOutcomeDetermination
    (readout : BohmContextualMeasurementReadout) : Prop :=
  readout.recordedPositionOutcome =
      readout.initialElectronConfiguration +
        readout.positionApparatusConfiguration ∧
    readout.recordedMomentumOutcome =
      readout.initialElectronConfiguration +
        readout.momentumApparatusConfiguration

def HasSourceContextualMomentumMeasurement
    (readout : BohmContextualMeasurementReadout) : Prop :=
  readout.HasSourceApparatusDependentContexts ∧
    readout.HasSourceSystemApparatusOutcomeDetermination ∧
      readout.recordedMomentumOutcome ≠
        readout.premeasurementParticleMomentum

def HasOneApparatusIndependentHiddenDistribution
    (readout : BohmContextualMeasurementReadout) : Prop :=
  readout.positionContextDistributionWeight =
    readout.momentumContextDistributionWeight

noncomputable def sourceContextualMeasurement :
    BohmContextualMeasurementReadout where
  initialElectronConfiguration := 0
  premeasurementParticleMomentum := 0
  positionApparatusConfiguration := 1
  momentumApparatusConfiguration := 2
  positionContextDistributionWeight := 1 / 4
  momentumContextDistributionWeight := 3 / 4
  recordedPositionOutcome := 1
  recordedMomentumOutcome := 2

noncomputable def falselyApparatusIndependentDistribution :
    BohmContextualMeasurementReadout :=
  { sourceContextualMeasurement with
    momentumContextDistributionWeight := 1 / 4 }

theorem source_contextual_measurement_retains_apparatus_hidden_variables :
    sourceContextualMeasurement.HasSourceContextualMomentumMeasurement := by
  norm_num [HasSourceContextualMomentumMeasurement,
    HasSourceApparatusDependentContexts,
    HasSourceSystemApparatusOutcomeDetermination,
    sourceContextualMeasurement]

theorem identical_system_configuration_does_not_determine_contextual_outcome :
    sourceContextualMeasurement.HasSourceSystemApparatusOutcomeDetermination ∧
      sourceContextualMeasurement.recordedPositionOutcome ≠
        sourceContextualMeasurement.recordedMomentumOutcome := by
  norm_num [HasSourceSystemApparatusOutcomeDetermination,
    sourceContextualMeasurement]

theorem contextual_apparatuses_do_not_share_one_hidden_variable_distribution :
    sourceContextualMeasurement.HasSourceApparatusDependentContexts ∧
      ¬sourceContextualMeasurement.HasOneApparatusIndependentHiddenDistribution := by
  norm_num [HasSourceApparatusDependentContexts,
    HasOneApparatusIndependentHiddenDistribution,
    sourceContextualMeasurement]

theorem different_apparatus_configurations_do_not_fix_distribution_context :
    falselyApparatusIndependentDistribution.positionApparatusConfiguration ≠
        falselyApparatusIndependentDistribution.momentumApparatusConfiguration ∧
      ¬falselyApparatusIndependentDistribution.HasSourceApparatusDependentContexts := by
  norm_num [HasSourceApparatusDependentContexts,
    falselyApparatusIndependentDistribution,
    sourceContextualMeasurement]

theorem measured_momentum_need_not_equal_premeasurement_particle_momentum :
    sourceContextualMeasurement.HasSourceSystemApparatusOutcomeDetermination ∧
      ¬(sourceContextualMeasurement.recordedMomentumOutcome =
          sourceContextualMeasurement.premeasurementParticleMomentum) := by
  norm_num [HasSourceSystemApparatusOutcomeDetermination,
    sourceContextualMeasurement]

end BohmContextualMeasurementReadout

/-- The original EPR position/momentum correlations and unchanged signal marginal. -/
structure BohmEPRCorrelationReadout where
  firstParticlePosition : Real
  secondParticlePosition : Real
  fixedPositionSeparation : Real
  firstParticleMomentum : Real
  secondParticleMomentum : Real
  remoteMomentumBeforeChoice : Real
  remoteMomentumAfterChoice : Real
  remoteOperationalMarginalBefore : Real
  remoteOperationalMarginalAfter : Real

namespace BohmEPRCorrelationReadout

def HasSourceEPRStateCorrelations
    (readout : BohmEPRCorrelationReadout) : Prop :=
  readout.firstParticlePosition - readout.secondParticlePosition =
      readout.fixedPositionSeparation ∧
    readout.firstParticleMomentum + readout.secondParticleMomentum = 0

def HasInstantaneousRemoteConfigurationResponse
    (readout : BohmEPRCorrelationReadout) : Prop :=
  readout.remoteMomentumBeforeChoice ≠ readout.remoteMomentumAfterChoice

def HasNoOperationalMarginalSignal
    (readout : BohmEPRCorrelationReadout) : Prop :=
  0 ≤ readout.remoteOperationalMarginalBefore ∧
    readout.remoteOperationalMarginalBefore ≤ 1 ∧
      readout.remoteOperationalMarginalAfter =
        readout.remoteOperationalMarginalBefore

def HasSourceNonlocalNonsignallingEPRAnalysis
    (readout : BohmEPRCorrelationReadout) : Prop :=
  readout.HasSourceEPRStateCorrelations ∧
    readout.HasInstantaneousRemoteConfigurationResponse ∧
      readout.HasNoOperationalMarginalSignal

noncomputable def sourceEPRCorrelations : BohmEPRCorrelationReadout where
  firstParticlePosition := 2
  secondParticlePosition := 1
  fixedPositionSeparation := 1
  firstParticleMomentum := 0
  secondParticleMomentum := 0
  remoteMomentumBeforeChoice := 0
  remoteMomentumAfterChoice := 1
  remoteOperationalMarginalBefore := 1 / 2
  remoteOperationalMarginalAfter := 1 / 2

noncomputable def sourceCorrelationsWithoutRemoteResponse :
    BohmEPRCorrelationReadout :=
  { sourceEPRCorrelations with remoteMomentumAfterChoice := 0 }

theorem source_epr_correlations_change_motion_without_changing_signal_marginal :
    sourceEPRCorrelations.HasSourceNonlocalNonsignallingEPRAnalysis := by
  norm_num [HasSourceNonlocalNonsignallingEPRAnalysis,
    HasSourceEPRStateCorrelations,
    HasInstantaneousRemoteConfigurationResponse,
    HasNoOperationalMarginalSignal, sourceEPRCorrelations]
  rfl

theorem epr_state_correlations_do_not_supply_remote_configuration_influence :
    sourceCorrelationsWithoutRemoteResponse.HasSourceEPRStateCorrelations ∧
      ¬sourceCorrelationsWithoutRemoteResponse.HasInstantaneousRemoteConfigurationResponse := by
  norm_num [HasSourceEPRStateCorrelations,
    HasInstantaneousRemoteConfigurationResponse,
    sourceCorrelationsWithoutRemoteResponse, sourceEPRCorrelations]
  rfl

theorem unchanged_operational_marginal_does_not_imply_local_particle_motion :
    sourceEPRCorrelations.HasNoOperationalMarginalSignal ∧
      ¬(sourceEPRCorrelations.remoteMomentumBeforeChoice =
          sourceEPRCorrelations.remoteMomentumAfterChoice) := by
  norm_num [HasNoOperationalMarginalSignal, sourceEPRCorrelations]

end BohmEPRCorrelationReadout

/-!
A constructed stationary oscillator tests Part I's stationary-state and
equilibrium logic. Units are hbar = mass = frequency = 1. This isolated
system does not model the chaotic macroscopic couplings of Part II section 7.
-/
namespace StationaryGaussianOscillator

open MeasureTheory ProbabilityTheory

noncomputable section

def amplitude (position : Real) : Real :=
  Real.sqrt ((Real.sqrt Real.pi)⁻¹) * Real.exp (-position ^ 2 / 2)

def phase (time : Real) : Real := -time / 2

def phaseFactor (time : Real) : Complex := Complex.exp (Complex.I * (phase time : Complex))

def wave (time position : Real) : Complex := (amplitude position : Complex) * phaseFactor time

theorem the_actual_amplitude_is_positive (position : Real) : 0 < amplitude position := by
  unfold amplitude
  positivity

theorem the_squared_amplitude_is_the_gaussian_density (position : Real) :
    amplitude position ^ 2 = gaussianPDFReal 0 (1 / 2) position := by
  have scale : 2 * Real.pi * (((1 / 2 : NNReal) : Real)) = Real.pi := by
    norm_num
    ring
  have varianceScale : 2 * (((1 / 2 : NNReal) : Real)) = 1 := by
    norm_num
    rfl
  simp only [gaussianPDFReal_def, sub_zero, scale, varianceScale, div_one]
  rw [amplitude, mul_pow, Real.sq_sqrt (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  congr 1
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

theorem the_actual_wave_has_the_stationary_born_density (time position : Real) :
    Complex.normSq (wave time position) = gaussianPDFReal 0 (1 / 2) position := by
  have unit : Complex.normSq (phaseFactor time) = 1 := by
    simp [phaseFactor, Complex.normSq_eq_norm_sq, Complex.norm_exp]
  rw [wave, Complex.normSq_mul, unit, mul_one]
  simpa [Complex.normSq_apply, pow_two] using the_squared_amplitude_is_the_gaussian_density position

theorem the_actual_wave_is_square_integrable (time : Real) : MemLp (wave time) 2 volume := by
  have measurable : AEStronglyMeasurable (wave time) volume := by
    unfold wave phaseFactor phase amplitude
    fun_prop
  apply (memLp_two_iff_integrable_sq_norm measurable).mpr
  have norms : (fun position => ‖wave time position‖ ^ 2) = gaussianPDFReal 0 (1 / 2) := by
    funext position
    rw [← Complex.normSq_eq_norm_sq, the_actual_wave_has_the_stationary_born_density]
  rw [norms]
  exact integrable_gaussianPDFReal _ _

theorem the_actual_born_measure_is_the_stationary_gaussian (time : Real) :
    GuidedDensityTransport.bornMeasure volume (wave time) = gaussianReal 0 (1 / 2) := by
  rw [gaussianReal_of_var_ne_zero _ (by norm_num)]
  unfold GuidedDensityTransport.bornMeasure
  congr 1
  funext position
  rw [the_actual_wave_has_the_stationary_born_density]
  rfl

theorem the_amplitude_has_its_actual_derivative (position : Real) :
    HasDerivAt amplitude (-position * amplitude position) position := by
  have exponent := (((hasDerivAt_id position).pow 2).neg).div_const 2
  convert exponent.exp.const_mul (Real.sqrt ((Real.sqrt Real.pi)⁻¹)) using 1
  simp [amplitude]
  ring

theorem the_amplitude_has_its_actual_second_derivative (position : Real) :
    HasDerivAt (deriv amplitude) ((position ^ 2 - 1) * amplitude position) position := by
  have actual : deriv amplitude = fun point => -point * amplitude point :=
    funext (fun point => (the_amplitude_has_its_actual_derivative point).deriv)
  rw [actual]
  convert ((hasDerivAt_id position).neg).mul
    (the_amplitude_has_its_actual_derivative position) using 1
  simp only [id_eq, Pi.neg_apply]
  ring

theorem the_wave_has_its_actual_spatial_derivative (time position : Real) :
    HasDerivAt (wave time) (-(position : Complex) * wave time position) position := by
  convert (the_amplitude_has_its_actual_derivative position).ofReal_comp.mul_const
    (phaseFactor time) using 1
  simp only [wave, Complex.ofReal_mul, Complex.ofReal_neg]
  ring

theorem the_wave_has_its_actual_second_spatial_derivative (time position : Real) :
    HasDerivAt (deriv (wave time))
      (((position ^ 2 - 1 : Real) : Complex) * wave time position) position := by
  have actual : deriv (wave time) = fun point : Real => -(point : Complex) * wave time point :=
    funext (fun point => (the_wave_has_its_actual_spatial_derivative time point).deriv)
  rw [actual]
  convert ((hasDerivAt_id position).ofReal_comp.neg).mul
    (the_wave_has_its_actual_spatial_derivative time position) using 1
  simp only [id_eq, Pi.neg_apply]
  push_cast
  ring

theorem the_phase_has_its_actual_derivative (time : Real) :
    HasDerivAt phase (-1 / 2) time :=
  ((hasDerivAt_id time).neg).div_const 2

theorem the_wave_has_its_actual_time_derivative (time position : Real) :
    HasDerivAt (fun later => wave later position)
      (-Complex.I / 2 * wave time position) time := by
  have phaseDerivative := ((the_phase_has_its_actual_derivative time).ofReal_comp.const_mul Complex.I).cexp
  convert phaseDerivative.const_mul (amplitude position : Complex) using 1
  simp only [wave, phaseFactor, Complex.ofReal_div, Complex.ofReal_neg,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

def energy (time : Real) : Real := -deriv phase time

theorem the_actual_phase_has_positive_stationary_energy (time : Real) : energy time = 1 / 2 := by
  rw [energy, (the_phase_has_its_actual_derivative time).deriv]
  ring

theorem the_actual_wave_is_an_energy_eigenstate (time position : Real) :
    -(1 / 2 : Complex) * deriv (deriv (wave time)) position +
      ((position ^ 2 / 2 : Real) : Complex) * wave time position =
        (energy time : Complex) * wave time position := by
  rw [(the_wave_has_its_actual_second_spatial_derivative time position).deriv,
    the_actual_phase_has_positive_stationary_energy]
  push_cast
  ring

theorem the_actual_wave_satisfies_schrodinger_evolution (time position : Real) :
    Complex.I * deriv (fun later => wave later position) time =
      -(1 / 2 : Complex) * deriv (deriv (wave time)) position +
        ((position ^ 2 / 2 : Real) : Complex) * wave time position := by
  rw [the_actual_wave_is_an_energy_eigenstate,
    (the_wave_has_its_actual_time_derivative time position).deriv,
    the_actual_phase_has_positive_stationary_energy]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

theorem the_actual_wave_has_no_nodes (time position : Real) : wave time position ≠ 0 := by
  intro zero
  have positive := gaussianPDFReal_pos 0 (1 / 2) position (by norm_num)
  rw [← the_actual_wave_has_the_stationary_born_density time, zero] at positive
  norm_num at positive

def guidanceVelocity (time position : Real) : Real :=
  (deriv (wave time) position / wave time position).im

theorem the_actual_guidance_velocity_vanishes (time position : Real) :
    guidanceVelocity time position = 0 := by
  rw [guidanceVelocity, (the_wave_has_its_actual_spatial_derivative time position).deriv,
    mul_div_cancel_right₀ _ (the_actual_wave_has_no_nodes time position)]
  simp

def quantumPotential (position : Real) : Real :=
  -(1 / 2) * deriv (deriv amplitude) position / amplitude position

theorem the_quantum_potential_uses_the_same_actual_wave_amplitude (position : Real) :
    quantumPotential position = (1 - position ^ 2) / 2 := by
  rw [quantumPotential, (the_amplitude_has_its_actual_second_derivative position).deriv]
  field_simp [ne_of_gt (the_actual_amplitude_is_positive position)]
  ring

theorem the_actual_classical_and_quantum_forces_balance (position : Real) :
    -deriv (fun point : Real => point ^ 2 / 2) position - deriv quantumPotential position = 0 := by
  have potential : HasDerivAt (fun point : Real => point ^ 2 / 2) position position := by
    convert ((hasDerivAt_id position).pow 2).div_const 2 using 1
    simp only [id_eq]
    ring
  have quantum : quantumPotential = fun point => (1 - point ^ 2) / 2 :=
    funext the_quantum_potential_uses_the_same_actual_wave_amplitude
  have quantumDerivative : HasDerivAt (fun point : Real => (1 - point ^ 2) / 2)
      (-position) position := by
    convert (((hasDerivAt_id position).pow 2).const_sub 1).div_const 2 using 1
    simp only [id_eq]
    ring
  rw [potential.deriv, quantum, quantumDerivative.deriv]
  ring

def model (offset : Real) : GuidedDensityTransport.Model Real Real where
  coordinateMeasure := volume
  wave := wave
  ensemble := fun _ => gaussianReal offset (1 / 2)
  evolve := fun _ _ position => position

theorem the_model_born_law_is_the_actual_stationary_wave_law (offset time : Real) :
    (model offset).bornLaw time = gaussianReal 0 (1 / 2) :=
  the_actual_born_measure_is_the_stationary_gaussian time

theorem the_actual_wave_is_normalized (offset time : Real) :
    (model offset).NormalizedBornStateAt time := by
  refine ⟨the_actual_wave_is_square_integrable time, ?_⟩
  rw [the_model_born_law_is_the_actual_stationary_wave_law]
  infer_instance

theorem the_stationary_trajectories_obey_the_actual_wave_guidance
    (offset initial later position : Real) :
    HasDerivAt (fun time => (model offset).evolve initial time position)
      (guidanceVelocity later ((model offset).evolve initial later position)) later := by
  rw [the_actual_guidance_velocity_vanishes]
  exact hasDerivAt_const later position

def StationaryDynamicsAt : Prop :=
  (∀ time position, Complex.I * deriv (fun later => wave later position) time =
    -(1 / 2 : Complex) * deriv (deriv (wave time)) position +
      ((position ^ 2 / 2 : Real) : Complex) * wave time position) ∧
  ∀ initial later position, HasDerivAt (fun time => (model 0).evolve initial time position)
    (guidanceVelocity later ((model 0).evolve initial later position)) later

theorem the_same_stationary_wave_and_flow_realize_the_dynamics : StationaryDynamicsAt :=
  ⟨the_actual_wave_satisfies_schrodinger_evolution,
    the_stationary_trajectories_obey_the_actual_wave_guidance 0⟩

theorem both_actual_probability_laws_follow_the_stationary_flow (offset initial later : Real) :
    (model offset).CommonTransportAt initial later := by
  refine ⟨measurable_id.aemeasurable, measurable_id.aemeasurable, ?_, ?_⟩
  · rw [the_model_born_law_is_the_actual_stationary_wave_law,
      the_model_born_law_is_the_actual_stationary_wave_law]
    exact (Measure.map_id).symm
  · exact (Measure.map_id).symm

theorem actual_equilibrium_requires_the_zero_density_offset (offset time : Real) :
    (model offset).QuantumEquilibriumAt time ↔ offset = 0 := by
  change gaussianReal offset (1 / 2) = (model offset).bornLaw time ↔ offset = 0
  rw [the_model_born_law_is_the_actual_stationary_wave_law]
  constructor
  · intro same
    have means := congrArg (fun law : Measure Real => ∫ position, position ∂law) same
    simpa only [integral_id_gaussianReal] using means
  · intro zero
    simp [zero]

theorem the_normalized_stationary_wave_has_a_nontrivial_event :
    (model 0).NontrivialBornEventAt 0 := by
  have positive (lower : Real) :
      0 < gaussianReal 0 (1 / 2) (Set.Icc lower (lower + 1)) := by
    apply bot_lt_iff_ne_bot.mpr
    intro zero
    have volumeZero := gaussianReal_absolutelyContinuous' 0 (v := 1 / 2) (by norm_num) zero
    norm_num [Real.volume_Icc] at volumeZero
  refine ⟨Set.Icc 0 1, measurableSet_Icc, ?_, ?_⟩ <;>
    rw [the_model_born_law_is_the_actual_stationary_wave_law]
  · simpa using positive 0
  · by_contra notSmall
    have full : gaussianReal 0 (1 / 2) (Set.Icc (0 : Real) 1) = 1 :=
      le_antisymm prob_le_one (le_of_not_gt notSmall)
    have complementZero : gaussianReal 0 (1 / 2) (Set.Icc (0 : Real) 1)ᶜ = 0 := by
      rw [measure_compl measurableSet_Icc (measure_ne_top _ _), measure_univ, full, tsub_self]
    have outside : Set.Icc (2 : Real) 3 ⊆ (Set.Icc (0 : Real) 1)ᶜ := by
      intro position interval inside
      linarith [interval.1, inside.2]
    have nonzero := positive 2
    norm_num at nonzero
    exact (ne_of_gt nonzero) (measure_mono_null outside complementZero)

theorem the_actual_stationary_ensemble_has_nonvacuous_born_equivariance :
    (model 0).NonvacuousBornEquivarianceAt 0 1 :=
  (model 0).an_initially_normalized_nontrivial_born_law_has_nonvacuous_equivariance
    0 1 (by norm_num) (the_actual_wave_is_normalized 0 0)
    the_normalized_stationary_wave_has_a_nontrivial_event
    (the_actual_wave_is_square_integrable 1).aestronglyMeasurable
    (both_actual_probability_laws_follow_the_stationary_flow 0 0 1)
    ((actual_equilibrium_requires_the_zero_density_offset 0 0).mpr rfl)

theorem the_actual_displaced_ensemble_never_reaches_exact_born_equilibrium :
    (∀ time, (model 1).CommonTransportAt 0 time) ∧
      ¬∃ time, (model 1).QuantumEquilibriumAt time := by
  refine ⟨fun time => both_actual_probability_laws_follow_the_stationary_flow 1 0 time, ?_⟩
  rintro ⟨time, equilibrium⟩
  have zero := (actual_equilibrium_requires_the_zero_density_offset 1 time).mp equilibrium
  norm_num at zero

theorem actual_positive_energy_does_not_require_particle_motion :
    (model 0).NormalizedBornStateAt 0 ∧ 0 < energy 0 ∧ ¬(guidanceVelocity 0 0 ≠ 0) := by
  refine ⟨the_actual_wave_is_normalized 0 0, ?_, ?_⟩ <;>
    norm_num [the_actual_phase_has_positive_stationary_energy, the_actual_guidance_velocity_vanishes]

theorem actual_stationary_rest_does_not_remove_the_quantum_potential :
    (model 0).NormalizedBornStateAt 0 ∧ guidanceVelocity 0 0 = 0 ∧ ¬quantumPotential 0 = 0 := by
  refine ⟨the_actual_wave_is_normalized 0 0, the_actual_guidance_velocity_vanishes 0 0, ?_⟩
  norm_num [the_quantum_potential_uses_the_same_actual_wave_amplitude]

def energyShiftFactor (offset time : Real) : Complex :=
  Complex.exp (-Complex.I * ((offset * time : Real) : Complex))

def shiftedWave (offset time position : Real) : Complex :=
  energyShiftFactor offset time * wave time position

def shiftedPhase (offset time : Real) : Real := phase time - offset * time

def shiftedEnergy (offset time : Real) : Real := -deriv (shiftedPhase offset) time

theorem shifting_the_energy_origin_changes_the_actual_phase_frequency (offset time : Real) :
    shiftedEnergy offset time = energy time + offset := by
  have phaseDerivative : HasDerivAt (shiftedPhase offset) (-1 / 2 - offset) time := by
    simpa only [mul_one] using
      (the_phase_has_its_actual_derivative time).sub ((hasDerivAt_id time).const_mul offset)
  rw [shiftedEnergy, phaseDerivative.deriv, the_actual_phase_has_positive_stationary_energy]
  ring

theorem the_energy_shift_factor_has_unit_modulus (offset time : Real) :
    Complex.normSq (energyShiftFactor offset time) = 1 := by
  simp [energyShiftFactor, Complex.normSq_eq_norm_sq, Complex.norm_exp]

theorem changing_energy_origin_preserves_the_actual_born_measure (offset time : Real) :
    GuidedDensityTransport.bornMeasure volume (shiftedWave offset time) =
      GuidedDensityTransport.bornMeasure volume (wave time) :=
  GuidedDensityTransport.unit_modulus_phase_changes_preserve_the_actual_born_measure
    volume (wave time) (fun _ => energyShiftFactor offset time)
    (fun _ => the_energy_shift_factor_has_unit_modulus offset time)

theorem the_energy_shifted_wave_is_normalized (offset time : Real) :
    MemLp (shiftedWave offset time) 2 volume ∧
      IsProbabilityMeasure (GuidedDensityTransport.bornMeasure volume (shiftedWave offset time)) := by
  have probability : IsProbabilityMeasure
      (GuidedDensityTransport.bornMeasure volume (shiftedWave offset time)) := by
    rw [changing_energy_origin_preserves_the_actual_born_measure,
      the_actual_born_measure_is_the_stationary_gaussian]
    infer_instance
  refine ⟨GuidedDensityTransport.measurable_wave_with_normalized_born_measure_is_square_integrable
    volume (shiftedWave offset time) ?_ probability, probability⟩
  unfold shiftedWave energyShiftFactor wave phaseFactor phase amplitude
  fun_prop

theorem the_energy_shifted_wave_has_its_spatial_derivative (offset time position : Real) :
    HasDerivAt (shiftedWave offset time)
      (-(position : Complex) * shiftedWave offset time position) position := by
  convert (the_wave_has_its_actual_spatial_derivative time position).const_mul
    (energyShiftFactor offset time) using 1
  simp only [shiftedWave]
  ring

theorem the_energy_shifted_wave_has_its_second_spatial_derivative (offset time position : Real) :
    HasDerivAt (deriv (shiftedWave offset time))
      (((position ^ 2 - 1 : Real) : Complex) * shiftedWave offset time position) position := by
  have actual : deriv (shiftedWave offset time) = fun point : Real =>
      -(point : Complex) * shiftedWave offset time point :=
    funext (fun point => (the_energy_shifted_wave_has_its_spatial_derivative offset time point).deriv)
  rw [actual]
  convert ((hasDerivAt_id position).ofReal_comp.neg).mul
    (the_energy_shifted_wave_has_its_spatial_derivative offset time position) using 1
  simp only [id_eq, Pi.neg_apply]
  push_cast
  ring

theorem the_energy_shifted_wave_has_its_time_derivative (offset time position : Real) :
    HasDerivAt (fun later => shiftedWave offset later position)
      (-Complex.I * (shiftedEnergy offset time : Complex) * shiftedWave offset time position) time := by
  have factorDerivative := (((hasDerivAt_id time).const_mul offset).ofReal_comp.const_mul (-Complex.I)).cexp
  convert factorDerivative.mul (the_wave_has_its_actual_time_derivative time position) using 1
  rw [shifting_the_energy_origin_changes_the_actual_phase_frequency,
    the_actual_phase_has_positive_stationary_energy]
  simp only [shiftedWave, energyShiftFactor, id_eq, mul_one, Complex.ofReal_add,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

theorem the_energy_shifted_wave_solves_the_shifted_schrodinger_equation (offset time position : Real) :
    Complex.I * deriv (fun later => shiftedWave offset later position) time =
      -(1 / 2 : Complex) * deriv (deriv (shiftedWave offset time)) position +
        ((position ^ 2 / 2 + offset : Real) : Complex) * shiftedWave offset time position := by
  rw [(the_energy_shifted_wave_has_its_time_derivative offset time position).deriv,
    (the_energy_shifted_wave_has_its_second_spatial_derivative offset time position).deriv,
    shifting_the_energy_origin_changes_the_actual_phase_frequency,
    the_actual_phase_has_positive_stationary_energy]
  push_cast
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

theorem the_energy_shifted_wave_has_no_nodes (offset time position : Real) :
    shiftedWave offset time position ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (the_actual_wave_has_no_nodes time position)

theorem changing_energy_origin_preserves_actual_rest (offset time position : Real) :
    (deriv (shiftedWave offset time) position / shiftedWave offset time position).im = 0 := by
  rw [(the_energy_shifted_wave_has_its_spatial_derivative offset time position).deriv,
    mul_div_cancel_right₀ _ (the_energy_shifted_wave_has_no_nodes offset time position)]
  simp

def EnergyShiftedStationaryDynamicsAt (offset : Real) : Prop :=
  (∀ time, MemLp (shiftedWave offset time) 2 volume ∧
    IsProbabilityMeasure (GuidedDensityTransport.bornMeasure volume (shiftedWave offset time))) ∧
  (∀ time position, Complex.I * deriv (fun later => shiftedWave offset later position) time =
    -(1 / 2 : Complex) * deriv (deriv (shiftedWave offset time)) position +
      ((position ^ 2 / 2 + offset : Real) : Complex) * shiftedWave offset time position) ∧
  ∀ time position, (deriv (shiftedWave offset time) position / shiftedWave offset time position).im = 0

theorem an_energy_origin_shift_preserves_the_normalized_stationary_dynamics (offset : Real) :
    EnergyShiftedStationaryDynamicsAt offset :=
  ⟨the_energy_shifted_wave_is_normalized offset,
    the_energy_shifted_wave_solves_the_shifted_schrodinger_equation offset,
    changing_energy_origin_preserves_actual_rest offset⟩

theorem normalized_stationary_rest_does_not_require_positive_total_energy :
    EnergyShiftedStationaryDynamicsAt (-1) ∧
      GuidedDensityTransport.bornMeasure volume (shiftedWave (-1) 0) =
        GuidedDensityTransport.bornMeasure volume (wave 0) ∧
          ¬0 < shiftedEnergy (-1) 0 := by
  refine ⟨an_energy_origin_shift_preserves_the_normalized_stationary_dynamics (-1),
    changing_energy_origin_preserves_the_actual_born_measure (-1) 0, ?_⟩
  norm_num [shifting_the_energy_origin_changes_the_actual_phase_frequency,
    the_actual_phase_has_positive_stationary_energy]

end
end StationaryGaussianOscillator

/--
Paper-local semantic vocabulary. The structure contains physical data and
relations, never proofs of the paper's unresolved calculations.
-/
structure HiddenVariableFramework (T : BohmTypes) where
  waveOnlyDescription : T.Description
  completedDescription : T.Description
  configurationSupplement : T.Supplement
  configurationElement : T.PhysicalElement

  selectedWave : T.Wave
  selectedAmplitude : T.Amplitude
  selectedPhase : T.Phase
  selectedWaveDensity : T.Density
  selectedEnsemble : T.Ensemble
  initialTime : T.Time
  selectedTime : T.Time
  selectedConfiguration : T.Configuration
  selectedMomentum : T.Momentum
  zeroMomentum : T.Momentum
  selectedQuantumPotential : T.Potential
  selectedState : T.State
  postMeasurementState : T.State

  electronSystem : T.System
  selectedApparatus : T.Apparatus
  selectedIntervention : T.Intervention
  standardProcedure : T.Procedure
  actualMomentumQuantity : T.Quantity
  standardMomentumObservable : T.Observable
  measuredValue : T.Value
  actualMomentumValue : T.Value
  selectedRecord : T.Record

  leftOutcome : T.Outcome
  rightOutcome : T.Outcome
  selectedOutcome : T.Outcome
  selectedBranch : T.Branch
  selectedRadiationMode : T.RadiationMode

  atomicRegime : T.Regime
  measurementRegime : T.Regime
  quantumEquilibriumRegime : T.Regime
  relativisticRegime : T.Regime
  shortDistanceRegime : T.Regime

  polarWave : T.Amplitude → T.Phase → T.Wave
  densityOfWave : T.Wave → T.Density
  ensembleDensityAt : T.Ensemble → T.Time → T.Density
  configurationMeasure : MeasureTheory.Measure T.Configuration
  waveComplexValueAt : T.Wave → T.Configuration → T.Time → Complex
  guidedConfigurationMap : T.Wave → T.Time → T.Time → T.Configuration → T.Configuration
  momentumFromPhaseAt : T.Phase → T.Configuration → T.Momentum
  quantumPotentialOf : T.Amplitude → T.Potential
  stateOf : T.Wave → T.Configuration → T.State
  configurationOfState : T.State → T.Configuration
  outcomeWeight : T.Wave → T.Outcome → Real
  outcomeProbability : T.Ensemble → T.Outcome → Real

  reducedPlanckConstantValue : Real
  particleMassValue : Real
  guidanceKinematicsReadout : BohmGuidanceKinematicsReadout
  stationaryStateReadout : BohmStationaryStateReadout
  apparatusPacketReadout : BohmApparatusPacketReadout
  contextualMeasurementReadout : BohmContextualMeasurementReadout
  eprCorrelationReadout : BohmEPRCorrelationReadout
  momentumRealValueAt : T.Momentum → Real
  configurationRealValueAt : T.Configuration → Real
  apparatusHiddenConfigurationRealValueAt : T.Apparatus → Real
  measurementValueRealAt : T.Value → Real
  regularPolarPointAt : T.Configuration → T.Time → Prop
  amplitudeRealValueAt :
    T.Amplitude → T.Configuration → T.Time → Real
  densityRealValueAt :
    T.Density → T.Configuration → T.Time → Real
  phaseRealValueAt :
    T.Phase → T.Configuration → T.Time → Real
  configurationCoordinates : T.Configuration → PolarCurrent.Space
  configurationAtCoordinates : PolarCurrent.Space → T.Configuration
  timeCoordinate : T.Time → Real
  timeAtCoordinate : Real → T.Time
  classicalPotentialRealValueAt :
    T.Configuration → T.Time → Real
  quantumPotentialRealValueAt :
    T.Potential → T.Configuration → T.Time → Real

  waveObeysSchrodinger : T.Wave → T.Regime → Prop
  polarDecomposition : T.Wave → T.Amplitude → T.Phase → Prop
  waveDensityIdentity : T.Wave → T.Density → Prop
  quantumHamiltonJacobiEquation :
    T.Amplitude → T.Phase → T.Potential → T.Regime → Prop
  waveDensityContinuityEquation :
    T.Density → T.Phase → T.Regime → Prop
  quantumPotentialIdentity : T.Amplitude → T.Potential → Prop

  actualConfigurationAt :
    T.System → T.Configuration → T.Time → T.Regime → Prop
  guidanceRelation :
    T.Phase → T.Configuration → T.Momentum → T.Regime → Prop
  quantumPotentialActsOn :
    T.Potential → T.System → T.Configuration → T.Regime → Prop
  completeStateIdentity :
    T.State → T.Wave → T.Configuration → T.Regime → Prop
  evolves : T.Time → T.State → T.State → Prop

  stationaryWave : T.Wave → Prop
  realSpatialWave : T.Wave → Prop
  nonzeroEnergyState : T.State → Prop
  particleAtRest : T.State → Prop
  energyCarriedByQuantumPotential : T.State → Prop
  twoSlitWave : T.Wave → Prop
  definiteSlitPassage : T.Configuration → Prop
  slitPassagePredictable : T.Configuration → Prop
  interferencePatternProduced : T.Wave → Prop
  waveMediatesSlitDependence : T.Wave → Prop

  manyBodyConfigurationSpaceWave : T.Wave → Prop
  manyBodyGuidanceRelation : T.Wave → Prop
  localMotionDependsOnRemoteConfiguration : T.Wave → Prop
  effectiveManyBodyInteraction : T.Wave → Prop
  interactingWave : T.Wave → Prop
  asymptoticPacketsSeparated : T.Wave → Prop
  actualConfigurationOccupiesBranch :
    T.Configuration → T.Branch → T.Wave → Prop
  branchCorrelatesOutcome : T.Branch → T.Outcome → Prop
  quantizedTransferInSelectedBranch : T.Branch → Prop
  unoccupiedBranchesDynamicallyIrrelevant :
    T.Configuration → T.Branch → T.Wave → Prop

  bothDensitiesFollowSameFlow :
    T.Density → T.Density → T.Phase → T.Regime → Prop
  ensembleDensityContinuityEquation :
    T.Density → T.Phase → T.Regime → Prop
  relaxationTowardWaveDensityExpected :
    T.Ensemble → T.Regime → Prop
  detailedRelaxationProofSupplied :
    T.Ensemble → T.Regime → Prop

  performs :
    T.Procedure → T.Apparatus → T.Intervention → T.System →
      T.State → T.State → T.Record → T.Regime → Prop
  quantityHasValue :
    T.Quantity → T.System → T.State → T.Value → Prop
  recordIndicates :
    T.Record → T.Quantity → T.Value → T.Regime → Prop

  measurementInteractionCorrelatesBranches :
    T.Intervention → T.Wave → Prop
  apparatusPacketsNonoverlapping : T.Wave → Prop
  recordDefiniteInOccupiedBranch :
    T.Record → T.Branch → T.Regime → Prop
  effectiveWaveIsOccupiedBranch :
    T.Wave → T.Branch → T.Regime → Prop
  fundamentalWaveCollapseOccurs : T.Wave → T.Regime → Prop
  standardOutcomeStatisticsRecovered :
    T.Wave → T.Ensemble → T.Regime → Prop
  measurementOutcomeDeterminedByCompleteState :
    T.State → T.Outcome → T.Regime → Prop
  measurementOutcomePracticallyPredictable :
    T.State → T.Outcome → T.Regime → Prop
  standardMeasurementTransformsWave : T.Procedure → T.Wave → Prop
  apparatusContextAffectsOutcome :
    T.Apparatus → T.Observable → T.Value → Prop

  eprCorrelatedState : T.Wave → Prop
  distantChoiceChangesConditionalMotion : T.Wave → Prop
  instantaneousConfigurationSpaceInfluence : T.Wave → Prop
  controllableSignalTransmitted : T.Wave → T.Regime → Prop
  standardPredictionsRelativisticallyConsistent :
    T.Wave → T.Regime → Prop

  radiationModeHasActualConfiguration : T.RadiationMode → Prop
  radiationSuperWaveFunctional : T.Wave → Prop
  radiationQuantumPotentialModifiesFieldEquation : T.Wave → Prop
  photoelectricPacketsSeparate : T.Wave → Prop
  comptonPacketsSeparate : T.Wave → Prop
  radiationEnergyTransferQuantized : T.Wave → Prop
  radiationProbabilitiesStandard : T.Wave → Prop

  physicallyAdmissible :
    T.PhysicalElement → T.Regime → Prop
  representedBy :
    T.Description → T.PhysicalElement → T.Regime → Prop
  extendsWith :
    T.Description → T.Supplement → T.Description → Prop
  observableIn : T.Observable → T.Regime → Prop
  predicts : T.Description → T.Observable → T.Value → Prop
  physicalSystem : T.System → Prop
  governs :
    Dynamics T.State T.Time → T.System → T.Regime → Prop

  physicallyPossibleOutcome : T.State → T.Outcome → Prop
  descriptionAssignsPositiveWeight :
    T.Description → T.State → T.Outcome → Prop

  standardTheoryApplicableIn : T.Regime → Prop
  interpretationsExperimentallyDistinguishableIn : T.Regime → Prop
  shortDistanceModificationProposedIn : T.Regime → Prop
  shortDistanceModificationEstablishedIn : T.Regime → Prop
  relativisticCompletionSuppliedIn : T.Regime → Prop

namespace HiddenVariableFramework

variable {T : BohmTypes}

def coordinatePoint (framework : HiddenVariableFramework T)
    (configuration : T.Configuration) (time : T.Time) : PolarCurrent.Point :=
  PolarCurrent.atTime (framework.timeCoordinate time) (framework.configurationCoordinates configuration)

def liftRealField (framework : HiddenVariableFramework T)
    (field : T.Configuration → T.Time → Real) : PolarCurrent.Point → Real :=
  fun point => field (framework.configurationAtCoordinates (PolarCurrent.space point))
    (framework.timeAtCoordinate (point 3))

noncomputable def phaseGradientComponentRealValueAt (framework : HiddenVariableFramework T)
    (phase : T.Phase) (configuration : T.Configuration) (time : T.Time) (axis : Fin 3) : Real :=
  PolarCurrent.phaseGradient (framework.liftRealField (framework.phaseRealValueAt phase))
    (framework.coordinatePoint configuration time) axis

noncomputable def phaseGradientNormSquaredRealValueAt (framework : HiddenVariableFramework T)
    (phase : T.Phase) (configuration : T.Configuration) (time : T.Time) : Real :=
  ∑ axis : Fin 3, framework.phaseGradientComponentRealValueAt phase configuration time axis ^ 2

noncomputable def phaseTimeDerivativeRealValueAt (framework : HiddenVariableFramework T)
    (phase : T.Phase) (configuration : T.Configuration) (time : T.Time) : Real :=
  CoordinateCurrent.coordinateDerivative (framework.liftRealField (framework.phaseRealValueAt phase))
    (framework.coordinatePoint configuration time) 3

noncomputable def densityTimeDerivativeRealValueAt (framework : HiddenVariableFramework T)
    (density : T.Density) (configuration : T.Configuration) (time : T.Time) : Real :=
  CoordinateCurrent.coordinateDerivative (framework.liftRealField (framework.densityRealValueAt density))
    (framework.coordinatePoint configuration time) 3

noncomputable def coordinateProbabilityCurrent (framework : HiddenVariableFramework T)
    (density : T.Density) (phase : T.Phase) : CoordinateCurrent.Current 4 :=
  PolarCurrent.current framework.particleMassValue
    (framework.liftRealField (framework.densityRealValueAt density))
    (framework.liftRealField (framework.phaseRealValueAt phase))

noncomputable def densityPhaseCurrentComponentRealValueAt (framework : HiddenVariableFramework T)
    (density : T.Density) (phase : T.Phase) (configuration : T.Configuration) (time : T.Time)
    (axis : Fin 3) : Real :=
  framework.coordinateProbabilityCurrent density phase (framework.coordinatePoint configuration time) axis.castSucc

noncomputable def densityPhaseCurrentDivergenceRealValueAt (framework : HiddenVariableFramework T)
    (density : T.Density) (phase : T.Phase) (configuration : T.Configuration) (time : T.Time) : Real :=
  PolarCurrent.spatialDivergence framework.particleMassValue
    (framework.liftRealField (framework.densityRealValueAt density))
    (framework.liftRealField (framework.phaseRealValueAt phase)) (framework.coordinatePoint configuration time)

noncomputable def amplitudeLaplacianRealValueAt (framework : HiddenVariableFramework T)
    (amplitude : T.Amplitude) (configuration : T.Configuration) (time : T.Time) : Real :=
  PolarCurrent.spatialLaplacian (framework.liftRealField (framework.amplitudeRealValueAt amplitude))
    (framework.coordinatePoint configuration time)

def coordinatePolarModel (framework : HiddenVariableFramework T) : PolarCurrent.Model where
  mass := framework.particleMassValue
  hbar := framework.reducedPlanckConstantValue
  density := framework.liftRealField (framework.densityRealValueAt framework.selectedWaveDensity)
  amplitude := framework.liftRealField (framework.amplitudeRealValueAt framework.selectedAmplitude)
  phase := framework.liftRealField (framework.phaseRealValueAt framework.selectedPhase)
  wave := fun point => framework.waveComplexValueAt framework.selectedWave
    (framework.configurationAtCoordinates (PolarCurrent.space point)) (framework.timeAtCoordinate (point 3))
  domain := {point | ∃ configuration time, framework.regularPolarPointAt configuration time ∧
    framework.coordinatePoint configuration time = point}

/-- Regular coordinate realization of the same selected wave, amplitude and
phase. No continuity equation or Born-current conclusion is assumed here. -/
def CoordinatePolarRealization (framework : HiddenVariableFramework T) : Prop :=
  framework.coordinatePolarModel.RegularDomain ∧ framework.coordinatePolarModel.PolarRepresentation ∧
    ∀ configuration time, framework.regularPolarPointAt configuration time →
      framework.configurationAtCoordinates (framework.configurationCoordinates configuration) = configuration ∧
      framework.timeAtCoordinate (framework.timeCoordinate time) = time

theorem coordinate_fields_retain_the_selected_physical_values (framework : HiddenVariableFramework T)
    (field : T.Configuration → T.Time → Real) (configuration : T.Configuration) (time : T.Time)
    (coordinates : framework.configurationAtCoordinates (framework.configurationCoordinates configuration) = configuration)
    (clock : framework.timeAtCoordinate (framework.timeCoordinate time) = time) :
    framework.liftRealField field (framework.coordinatePoint configuration time) = field configuration time := by
  unfold liftRealField coordinatePoint
  rw [PolarCurrent.space_at_time, coordinates]
  change field configuration (framework.timeAtCoordinate (framework.timeCoordinate time)) = _
  rw [clock]

/-- The selected actual momentum and configuration obey the printed guidance law. -/
def SelectedGuidanceKinematicsAt
    (framework : HiddenVariableFramework T) : Prop :=
  framework.guidanceKinematicsReadout.HasSourceGuidanceKinematics ∧
    framework.guidanceKinematicsReadout.particleMass =
        framework.particleMassValue ∧
      framework.guidanceKinematicsReadout.phaseGradient =
          framework.phaseGradientComponentRealValueAt
            framework.selectedPhase framework.selectedConfiguration
              framework.initialTime (0 : Fin 3) ∧
        framework.guidanceKinematicsReadout.actualParticleMomentum =
            framework.momentumRealValueAt framework.selectedMomentum ∧
          framework.guidanceKinematicsReadout.initialConfiguration =
            framework.configurationRealValueAt framework.selectedConfiguration

/-- The stationary example retains its selected momentum and force balance. -/
def SelectedStationaryEnergyBalanceAt
    (framework : HiddenVariableFramework T) : Prop :=
  framework.stationaryStateReadout.HasSourceStationaryEnergyBalance ∧
    framework.stationaryStateReadout.particleMass =
        framework.particleMassValue ∧
      framework.stationaryStateReadout.particleMomentum =
        framework.momentumRealValueAt framework.selectedMomentum

/-- Apparatus occupancy refers to the apparatus's own hidden configuration. -/
def SelectedApparatusPacketMeasurementAt
    (framework : HiddenVariableFramework T) : Prop :=
  framework.apparatusPacketReadout.HasSourcePacketMeasurement ∧
    framework.apparatusPacketReadout.actualApparatusConfiguration =
      framework.apparatusHiddenConfigurationRealValueAt
        framework.selectedApparatus

/-- Recorded momentum is contextual and need not equal actual initial momentum. -/
def SelectedContextualMomentumMeasurementAt
    (framework : HiddenVariableFramework T) : Prop :=
  framework.contextualMeasurementReadout.HasSourceContextualMomentumMeasurement ∧
    framework.contextualMeasurementReadout.initialElectronConfiguration =
        framework.configurationRealValueAt framework.selectedConfiguration ∧
      framework.contextualMeasurementReadout.premeasurementParticleMomentum =
          framework.measurementValueRealAt framework.actualMomentumValue ∧
        framework.contextualMeasurementReadout.recordedMomentumOutcome =
            framework.measurementValueRealAt framework.measuredValue ∧
          framework.contextualMeasurementReadout.momentumApparatusConfiguration =
            framework.apparatusHiddenConfigurationRealValueAt
              framework.selectedApparatus

/-- The EPR argument combines its printed correlations with no-signalling. -/
def SelectedEPRSourceCorrelationsAt
    (framework : HiddenVariableFramework T) : Prop :=
  framework.eprCorrelationReadout.HasSourceNonlocalNonsignallingEPRAnalysis ∧
    framework.eprCorrelationReadout.firstParticlePosition =
      framework.configurationRealValueAt framework.selectedConfiguration

def selectedDynamics
    (framework : HiddenVariableFramework T) :
    Dynamics T.State T.Time where
  evolves := framework.evolves

def completenessContext
    (framework : HiddenVariableFramework T) :
    DescriptiveCompleteness.CompletenessContext
      T.Description T.PhysicalElement T.Regime where
  physicallyAdmissible := framework.physicallyAdmissible
  representedBy := framework.representedBy

def predictionContext
    (framework : HiddenVariableFramework T) :
    PredictionContext T.Description T.Regime T.Observable T.Value where
  observableIn := framework.observableIn
  predicts := framework.predicts

def valueIndicationContext
    (framework : HiddenVariableFramework T) :
    ValueIndicationContext
      T.System T.State T.Intervention T.Procedure T.Apparatus T.Quantity
        T.Value T.Record T.Regime where
  performs := framework.performs
  quantityHasValue := framework.quantityHasValue
  recordIndicates := framework.recordIndicates

def possibilityContext
    (framework : HiddenVariableFramework T) :
    PossibilityContext T.State T.Outcome where
  stateComplete := fun state =>
    ∃ wave configuration regime,
      framework.completeStateIdentity state wave configuration regime
  physicallyPossible := framework.physicallyPossibleOutcome

def probabilisticDescription
    (framework : HiddenVariableFramework T) :
    ProbabilisticDescription T.Description T.State T.Outcome where
  assignsPositiveWeight := framework.descriptionAssignsPositiveWeight

def toPredictiveProbabilityContext
    (framework : HiddenVariableFramework T) :
    PredictiveProbabilityContext T.Wave T.Outcome Real T.Regime where
  predictiveProbability := fun wave outcome number regime =>
    framework.standardOutcomeStatisticsRecovered
        wave framework.selectedEnsemble regime ∧
      framework.outcomeWeight wave outcome = number

def toEnsembleProbabilityContext
    (framework : HiddenVariableFramework T) :
    EnsembleProbabilityContext T.Ensemble T.Outcome Real T.Regime where
  ensembleProbability := fun ensemble outcome number regime =>
    framework.standardOutcomeStatisticsRecovered
        framework.selectedWave ensemble regime ∧
      framework.outcomeProbability ensemble outcome = number

def toSupplementedCompletionContext
    (framework : HiddenVariableFramework T) :
    SupplementedCompletionContext
      T.Description T.PhysicalElement T.Supplement
      (Dynamics T.State T.Time) T.System T.Observable T.Value T.Regime where
  completeness := framework.completenessContext
  predictions := framework.predictionContext
  extendsWith := framework.extendsWith
  physicalSystem := framework.physicalSystem
  governs := framework.governs
  deterministicEvolution := fun dynamics _ =>
    dynamics.ForwardDeterministic

def SchrodingerPolarSetup
    (framework : HiddenVariableFramework T) : Prop :=
  framework.waveObeysSchrodinger
      framework.selectedWave framework.atomicRegime ∧
    framework.polarDecomposition
      framework.selectedWave framework.selectedAmplitude
        framework.selectedPhase ∧
      framework.selectedWave =
        framework.polarWave framework.selectedAmplitude
          framework.selectedPhase ∧
        framework.waveDensityIdentity
          framework.selectedWave framework.selectedWaveDensity ∧
          framework.selectedWaveDensity =
            framework.densityOfWave framework.selectedWave

/--
Physical Review 85 (1952), p. 170, equations (5), (6), and the `R` form of
equation (8). Bohm first writes `P = R^2`, identifies the probability-current
components as `P grad S / m`, obtains the continuity equation, rewrites the
Hamilton-Jacobi equation with the quantum potential, and gives
`U = -(hbar^2 / 2m) (nabla^2 R / R)`.

Derivatives, currents and the amplitude Laplacian are computed from actual
coordinate fields. The open regular polar chart and its physical-coordinate
calibration are explicit, with no extension through wave-function nodes.
-/
def PrintedPolarReductionFormulaBundle
    (framework : HiddenVariableFramework T) : Prop :=
  framework.CoordinatePolarRealization ∧
  0 < framework.reducedPlanckConstantValue ∧
    0 < framework.particleMassValue ∧
      framework.regularPolarPointAt
        framework.selectedConfiguration framework.selectedTime ∧
        ∀ configuration time,
          framework.regularPolarPointAt configuration time →
            framework.amplitudeRealValueAt
                framework.selectedAmplitude configuration time ≠ 0 ∧
              framework.densityRealValueAt
                  framework.selectedWaveDensity configuration time =
                framework.amplitudeRealValueAt
                    framework.selectedAmplitude configuration time ^ 2 ∧
                framework.phaseGradientNormSquaredRealValueAt
                    framework.selectedPhase configuration time =
                  framework.phaseGradientComponentRealValueAt
                      framework.selectedPhase configuration time (0 : Fin 3) ^ 2 +
                    framework.phaseGradientComponentRealValueAt
                        framework.selectedPhase configuration time (1 : Fin 3) ^ 2 +
                      framework.phaseGradientComponentRealValueAt
                        framework.selectedPhase configuration time (2 : Fin 3) ^ 2 ∧
                  (∀ axis : Fin 3,
                    framework.densityPhaseCurrentComponentRealValueAt
                        framework.selectedWaveDensity framework.selectedPhase
                          configuration time axis =
                      framework.densityRealValueAt
                          framework.selectedWaveDensity configuration time *
                        framework.phaseGradientComponentRealValueAt
                            framework.selectedPhase configuration time axis /
                          framework.particleMassValue) ∧
                    framework.densityTimeDerivativeRealValueAt
                        framework.selectedWaveDensity configuration time +
                      framework.densityPhaseCurrentDivergenceRealValueAt
                          framework.selectedWaveDensity framework.selectedPhase
                            configuration time = 0 ∧
                      framework.phaseTimeDerivativeRealValueAt
                          framework.selectedPhase configuration time +
                        framework.phaseGradientNormSquaredRealValueAt
                            framework.selectedPhase configuration time /
                          (2 * framework.particleMassValue) +
                          framework.classicalPotentialRealValueAt
                              configuration time +
                            framework.quantumPotentialRealValueAt
                              framework.selectedQuantumPotential
                                configuration time = 0 ∧
                        framework.quantumPotentialRealValueAt
                            framework.selectedQuantumPotential
                              configuration time =
                          -(framework.reducedPlanckConstantValue ^ 2 /
                              (2 * framework.particleMassValue)) *
                            (framework.amplitudeLaplacianRealValueAt
                                framework.selectedAmplitude
                                  configuration time /
                              framework.amplitudeRealValueAt
                                framework.selectedAmplitude configuration time)

/--
Part I, equations (1)-(8): the polar decomposition of a Schrödinger solution
produces a continuity equation and a Hamilton-Jacobi-like equation containing
the quantum potential. This is a mathematical calculation, not yet the
postulate that a particle occupies an actual configuration.
-/
def PolarDecompositionCalculation
    (framework : HiddenVariableFramework T) : Prop :=
  framework.SchrodingerPolarSetup →
    framework.quantumPotentialIdentity
        framework.selectedAmplitude framework.selectedQuantumPotential ∧
      framework.selectedQuantumPotential =
        framework.quantumPotentialOf framework.selectedAmplitude ∧
        framework.quantumHamiltonJacobiEquation
          framework.selectedAmplitude framework.selectedPhase
            framework.selectedQuantumPotential framework.atomicRegime ∧
          framework.waveDensityContinuityEquation
            framework.selectedWaveDensity framework.selectedPhase
              framework.atomicRegime ∧
            framework.PrintedPolarReductionFormulaBundle

theorem polar_decomposition_calculation_retains_printed_equations_five_six_and_eight
    (framework : HiddenVariableFramework T)
    (setup : framework.SchrodingerPolarSetup)
    (calculation : framework.PolarDecompositionCalculation) :
    framework.PrintedPolarReductionFormulaBundle := by
  rcases calculation setup with
    ⟨_quantumPotential, _identity, _hamiltonJacobi, _continuity, formula⟩
  exact formula

theorem printed_polar_equations_give_actual_born_current
    (framework : HiddenVariableFramework T)
    (formula : framework.PrintedPolarReductionFormulaBundle) :
    framework.coordinatePolarModel.BornCurrentResult := by
  rcases formula with ⟨realization, hbar, mass, _selected, equations⟩
  apply framework.coordinatePolarModel.polar_equations_give_born_current mass hbar realization.1
  · intro point inside
    rcases inside with ⟨configuration, time, regular, rfl⟩
    have coordinates := realization.2.2 configuration time regular
    change framework.liftRealField (framework.amplitudeRealValueAt framework.selectedAmplitude)
      (framework.coordinatePoint configuration time) ≠ 0
    rw [framework.coordinate_fields_retain_the_selected_physical_values _ _ _ coordinates.1 coordinates.2]
    exact (equations configuration time regular).1
  · exact realization.2.1
  · intro point inside
    rcases inside with ⟨configuration, time, regular, rfl⟩
    have coordinates := realization.2.2 configuration time regular
    change framework.liftRealField (framework.densityRealValueAt framework.selectedWaveDensity)
      (framework.coordinatePoint configuration time) =
      framework.liftRealField (framework.amplitudeRealValueAt framework.selectedAmplitude)
        (framework.coordinatePoint configuration time) ^ 2
    rw [framework.coordinate_fields_retain_the_selected_physical_values _ _ _ coordinates.1 coordinates.2,
      framework.coordinate_fields_retain_the_selected_physical_values _ _ _ coordinates.1 coordinates.2]
    exact (equations configuration time regular).2.1
  · intro point inside
    rcases inside with ⟨configuration, time, regular, rfl⟩
    exact (equations configuration time regular).2.2.2.2.1

theorem schrodinger_polar_decomposition_yields_continuity_and_quantum_hamilton_jacobi
    (framework : HiddenVariableFramework T)
    (setup : framework.SchrodingerPolarSetup)
    (calculation : framework.PolarDecompositionCalculation)
    (printedFormula : framework.PrintedPolarReductionFormulaBundle) :
    framework.quantumPotentialIdentity
        framework.selectedAmplitude framework.selectedQuantumPotential ∧
      framework.selectedQuantumPotential =
        framework.quantumPotentialOf framework.selectedAmplitude ∧
        framework.quantumHamiltonJacobiEquation
          framework.selectedAmplitude framework.selectedPhase
            framework.selectedQuantumPotential framework.atomicRegime ∧
          framework.waveDensityContinuityEquation
            framework.selectedWaveDensity framework.selectedPhase
              framework.atomicRegime ∧
            framework.PrintedPolarReductionFormulaBundle :=
  by
    rcases calculation setup with
      ⟨quantumPotential, identity, hamiltonJacobi, continuity, _formula⟩
    exact
      ⟨quantumPotential, identity, hamiltonJacobi, continuity,
        printedFormula⟩

noncomputable def actualGuidanceHistory (framework : HiddenVariableFramework T)
    (initial : T.Configuration) : GuidanceFlow.History 3 T.Configuration where
  position := fun time => framework.guidedConfigurationMap framework.selectedWave
    framework.initialTime (framework.timeAtCoordinate time) initial
  coordinates := framework.configurationCoordinates
  fromCoordinates := framework.configurationAtCoordinates
  velocity := fun time configuration => framework.coordinatePolarModel.velocity
    (PolarCurrent.atTime time (framework.configurationCoordinates configuration))
  admissible := fun time configuration =>
    PolarCurrent.atTime time (framework.configurationCoordinates configuration) ∈
      framework.coordinatePolarModel.domain

/-- The real parameter is the same clock used by the polar fields and endpoint map. -/
def GuidanceClockCalibration (framework : HiddenVariableFramework T) : Prop :=
  framework.timeAtCoordinate (framework.timeCoordinate framework.initialTime) = framework.initialTime ∧
  framework.timeAtCoordinate (framework.timeCoordinate framework.selectedTime) = framework.selectedTime ∧
  ∀ time ∈ Set.uIcc (framework.timeCoordinate framework.initialTime)
      (framework.timeCoordinate framework.selectedTime),
    framework.timeCoordinate (framework.timeAtCoordinate time) = time

/-- Continuity of the selected physical coordinate history, not an assigned predicate. -/
def continuousTrajectory (framework : HiddenVariableFramework T) (state : T.State) (regime : T.Regime) : Prop :=
  state = framework.stateOf framework.selectedWave framework.selectedConfiguration ∧
    regime = framework.atomicRegime ∧
    ContinuousOn (fun time => framework.configurationCoordinates
      ((framework.actualGuidanceHistory framework.selectedConfiguration).position time))
      (Set.uIcc (framework.timeCoordinate framework.initialTime) (framework.timeCoordinate framework.selectedTime))

def GuidanceStateCalibration (framework : HiddenVariableFramework T) : Prop :=
  framework.selectedState = framework.stateOf framework.selectedWave framework.selectedConfiguration ∧
    Function.LeftInverse framework.configurationOfState (framework.stateOf framework.selectedWave)

/-- Every selected-state successor represents an admissible solution, and every such solution is represented. -/
def GuidanceStateEvolutionRealization (framework : HiddenVariableFramework T) : Prop :=
  ∀ time ∈ Set.uIcc (framework.timeCoordinate framework.initialTime) (framework.timeCoordinate framework.selectedTime),
    ∀ finalState,
      framework.selectedDynamics.evolves (framework.timeAtCoordinate time) framework.selectedState finalState ↔
        ∃ candidate : ℝ → T.Configuration,
          ((framework.actualGuidanceHistory framework.selectedConfiguration).withPosition candidate).SolvesOn
            framework.selectedConfiguration (framework.timeCoordinate framework.initialTime)
              (framework.timeCoordinate framework.selectedTime) ∧
          finalState = framework.stateOf framework.selectedWave (candidate time)

def ActualTrajectoryCalculationInputs (framework : HiddenVariableFramework T) : Prop :=
  framework.PrintedPolarReductionFormulaBundle ∧ framework.GuidanceClockCalibration ∧
    framework.GuidanceStateCalibration ∧
    (framework.actualGuidanceHistory framework.selectedConfiguration).SolvesOn framework.selectedConfiguration
      (framework.timeCoordinate framework.initialTime) (framework.timeCoordinate framework.selectedTime) ∧
    (framework.actualGuidanceHistory framework.selectedConfiguration).LipschitzVelocityOn
      (framework.timeCoordinate framework.initialTime) (framework.timeCoordinate framework.selectedTime) ∧
    framework.GuidanceStateEvolutionRealization

def ActualSelectedTrajectory (framework : HiddenVariableFramework T) : Prop :=
  framework.coordinatePolarModel.BornCurrentResult ∧
    (framework.actualGuidanceHistory framework.selectedConfiguration).SolvesOn framework.selectedConfiguration
      (framework.timeCoordinate framework.initialTime) (framework.timeCoordinate framework.selectedTime) ∧
    (∀ candidate, ((framework.actualGuidanceHistory framework.selectedConfiguration).withPosition candidate).SolvesOn
      framework.selectedConfiguration (framework.timeCoordinate framework.initialTime) (framework.timeCoordinate framework.selectedTime) →
      Set.EqOn candidate (framework.actualGuidanceHistory framework.selectedConfiguration).position
        (Set.uIcc (framework.timeCoordinate framework.initialTime) (framework.timeCoordinate framework.selectedTime))) ∧
    ContinuousOn (fun time => framework.configurationCoordinates
      ((framework.actualGuidanceHistory framework.selectedConfiguration).position time))
      (Set.uIcc (framework.timeCoordinate framework.initialTime) (framework.timeCoordinate framework.selectedTime)) ∧
    framework.configurationOfState framework.selectedState = framework.selectedConfiguration ∧
    ∃ finalState, framework.selectedDynamics.evolves framework.selectedTime framework.selectedState finalState ∧
      framework.configurationOfState finalState = framework.guidedConfigurationMap framework.selectedWave
        framework.initialTime framework.selectedTime framework.selectedConfiguration ∧
      (∀ candidateState, framework.selectedDynamics.evolves framework.selectedTime framework.selectedState candidateState →
        candidateState = finalState) ∧ framework.GuidanceClockCalibration

theorem trajectory_inputs_determine_the_actual_state (framework : HiddenVariableFramework T)
    (inputs : framework.ActualTrajectoryCalculationInputs) : framework.ActualSelectedTrajectory := by
  obtain ⟨polar, clock, encoding, solution, regularity, representation⟩ := inputs
  have unique := (framework.actualGuidanceHistory framework.selectedConfiguration).lipschitz_guidance_has_one_actual_history
    solution regularity
  refine ⟨framework.printed_polar_equations_give_actual_born_current polar, solution, unique,
    (framework.actualGuidanceHistory framework.selectedConfiguration).actual_coordinate_history_is_continuous solution, ?_, ?_⟩
  · rw [encoding.1, encoding.2 framework.selectedConfiguration]
  · have atEnd := representation (framework.timeCoordinate framework.selectedTime) Set.right_mem_uIcc
    rw [clock.2.1] at atEnd
    refine ⟨framework.stateOf framework.selectedWave
      ((framework.actualGuidanceHistory framework.selectedConfiguration).position (framework.timeCoordinate framework.selectedTime)),
      (atEnd _).mpr ⟨_, solution, rfl⟩, ?_, ?_⟩
    · rw [encoding.2]
      change framework.guidedConfigurationMap framework.selectedWave framework.initialTime
        (framework.timeAtCoordinate (framework.timeCoordinate framework.selectedTime)) framework.selectedConfiguration = _
      rw [clock.2.1]
    · refine ⟨?_, clock⟩
      intro candidateState evolution
      obtain ⟨candidate, candidateSolution, candidateStateIdentity⟩ := (atEnd candidateState).mp evolution
      rw [candidateStateIdentity, unique candidate candidateSolution Set.right_mem_uIcc]

def ConfigurationGuidancePostulates
    (framework : HiddenVariableFramework T) : Prop :=
  framework.actualConfigurationAt
      framework.electronSystem framework.selectedConfiguration
        framework.initialTime framework.atomicRegime ∧
    framework.guidanceRelation
      framework.selectedPhase framework.selectedConfiguration
        framework.selectedMomentum framework.atomicRegime ∧
      framework.selectedMomentum =
        framework.momentumFromPhaseAt
          framework.selectedPhase framework.selectedConfiguration ∧
        framework.quantumPotentialActsOn
          framework.selectedQuantumPotential framework.electronSystem
            framework.selectedConfiguration framework.atomicRegime ∧
          framework.completeStateIdentity
            framework.selectedState framework.selectedWave
              framework.selectedConfiguration framework.atomicRegime ∧
            framework.SelectedGuidanceKinematicsAt

def TrajectoryExistenceUniquenessCalculation
    (framework : HiddenVariableFramework T) : Prop :=
  framework.ConfigurationGuidancePostulates →
    framework.ActualTrajectoryCalculationInputs ∧
      framework.selectedDynamics.ForwardDeterministic

theorem added_configuration_guidance_and_uniqueness_yield_deterministic_continuous_motion
    (framework : HiddenVariableFramework T)
    (postulates : framework.ConfigurationGuidancePostulates)
    (calculation : framework.TrajectoryExistenceUniquenessCalculation) :
    framework.actualConfigurationAt
        framework.electronSystem framework.selectedConfiguration
          framework.initialTime framework.atomicRegime ∧
      framework.guidanceRelation
        framework.selectedPhase framework.selectedConfiguration
          framework.selectedMomentum framework.atomicRegime ∧
        framework.quantumPotentialActsOn
          framework.selectedQuantumPotential framework.electronSystem
            framework.selectedConfiguration framework.atomicRegime ∧
          framework.selectedDynamics.UniqueForwardEvolutionAt
              framework.selectedTime framework.selectedState ∧
            framework.selectedDynamics.ForwardDeterministic ∧
              framework.continuousTrajectory
                framework.selectedState framework.atomicRegime ∧
                framework.SelectedGuidanceKinematicsAt ∧
                  framework.ActualSelectedTrajectory := by
  have trajectory := calculation postulates
  have actual := framework.trajectory_inputs_determine_the_actual_state trajectory.1
  obtain ⟨finalState, evolution, _configuration, _unique⟩ := actual.2.2.2.2.2
  have unique :=
    forward_existence_and_determinism_establish_unique_evolution_at
      framework.selectedDynamics framework.selectedTime framework.selectedState
        ⟨finalState, evolution⟩ trajectory.2
  exact
    ⟨postulates.1, postulates.2.1, postulates.2.2.2.1,
      unique, trajectory.2, ⟨trajectory.1.2.2.1.1, rfl, actual.2.2.2.1⟩,
      postulates.2.2.2.2.2, actual⟩

theorem guidance_postulates_retain_printed_phase_gradient_and_mass
    (framework : HiddenVariableFramework T)
    (postulates : framework.ConfigurationGuidancePostulates) :
    framework.guidanceKinematicsReadout.HasSourceGuidanceKinematics :=
  postulates.2.2.2.2.2.1

theorem guidance_data_realize_nonvacuous_unique_forward_evolution
    (framework : HiddenVariableFramework T)
    (postulates : framework.ConfigurationGuidancePostulates)
    (calculation : framework.TrajectoryExistenceUniquenessCalculation) :
    framework.selectedDynamics.UniqueForwardEvolutionAt
      framework.selectedTime framework.selectedState := by
  have trajectory := calculation postulates
  have actual := framework.trajectory_inputs_determine_the_actual_state trajectory.1
  obtain ⟨finalState, evolution, _configuration, _unique⟩ := actual.2.2.2.2.2
  exact
    forward_existence_and_determinism_establish_unique_evolution_at
      framework.selectedDynamics framework.selectedTime framework.selectedState
        ⟨finalState, evolution⟩ trajectory.2

def StationaryStateSetup
    (framework : HiddenVariableFramework T) : Prop :=
  framework.stationaryWave framework.selectedWave ∧
    framework.realSpatialWave framework.selectedWave ∧
      framework.completeStateIdentity
        framework.selectedState framework.selectedWave
          framework.selectedConfiguration framework.atomicRegime

def StationaryStateCalculation
    (framework : HiddenVariableFramework T) : Prop :=
  framework.StationaryStateSetup →
    framework.selectedMomentum = framework.zeroMomentum ∧
      framework.particleAtRest framework.selectedState ∧
        framework.nonzeroEnergyState framework.selectedState ∧
          framework.energyCarriedByQuantumPotential framework.selectedState ∧
            framework.SelectedStationaryEnergyBalanceAt

def TwoSlitSetup
    (framework : HiddenVariableFramework T) : Prop :=
  framework.twoSlitWave framework.selectedWave ∧
    framework.actualConfigurationAt
      framework.electronSystem framework.selectedConfiguration
        framework.selectedTime framework.atomicRegime

def TwoSlitCalculation
    (framework : HiddenVariableFramework T) : Prop :=
  framework.TwoSlitSetup →
    framework.definiteSlitPassage framework.selectedConfiguration ∧
      ¬framework.slitPassagePredictable framework.selectedConfiguration ∧
        framework.interferencePatternProduced framework.selectedWave ∧
          framework.waveMediatesSlitDependence framework.selectedWave

theorem stationary_and_two_slit_examples_separate_actual_motion_from_wave_effects
    (framework : HiddenVariableFramework T)
    (stationarySetup : framework.StationaryStateSetup)
    (stationaryCalculation : framework.StationaryStateCalculation)
    (slitSetup : framework.TwoSlitSetup)
    (slitCalculation : framework.TwoSlitCalculation) :
    framework.particleAtRest framework.selectedState ∧
      framework.nonzeroEnergyState framework.selectedState ∧
        framework.energyCarriedByQuantumPotential framework.selectedState ∧
          framework.definiteSlitPassage framework.selectedConfiguration ∧
            ¬framework.slitPassagePredictable
                framework.selectedConfiguration ∧
              framework.interferencePatternProduced framework.selectedWave ∧
                framework.waveMediatesSlitDependence
                  framework.selectedWave ∧
                  framework.SelectedStationaryEnergyBalanceAt := by
  have stationary := stationaryCalculation stationarySetup
  have slit := slitCalculation slitSetup
  exact
    ⟨stationary.2.1, stationary.2.2.1, stationary.2.2.2.1,
      slit.1, slit.2.1, slit.2.2.1, slit.2.2.2,
      stationary.2.2.2.2⟩

theorem stationary_example_retains_zero_velocity_and_kinetic_energy
    (framework : HiddenVariableFramework T)
    (setup : framework.StationaryStateSetup)
    (calculation : framework.StationaryStateCalculation) :
    framework.stationaryStateReadout.particleVelocity = 0 ∧
      framework.stationaryStateReadout.particleKineticEnergy = 0 := by
  have sourceBalance := (calculation setup).2.2.2.2.1
  rcases sourceBalance with
    ⟨massPositive, zeroGradient, momentumGradient, velocity,
      kinetic, _totalEnergy, _forceBalance⟩
  have zeroMomentum : framework.stationaryStateReadout.particleMomentum = 0 := by
    rw [momentumGradient, zeroGradient]
  constructor
  · rw [velocity, zeroMomentum, zero_div]
  · rw [kinetic, zeroMomentum, zero_pow (by decide), zero_div]

theorem stationary_example_retains_zero_kinetic_positive_total_energy
    (framework : HiddenVariableFramework T)
    (setup : framework.StationaryStateSetup)
    (calculation : framework.StationaryStateCalculation)
    (positiveEnergy : 0 < framework.stationaryStateReadout.totalEnergy) :
    framework.stationaryStateReadout.particleVelocity = 0 ∧
      framework.stationaryStateReadout.particleKineticEnergy = 0 ∧
        0 < framework.stationaryStateReadout.totalEnergy := by
  have rest := framework.stationary_example_retains_zero_velocity_and_kinetic_energy setup calculation
  exact ⟨rest.1, rest.2, positiveEnergy⟩

def ManyBodySetup
    (framework : HiddenVariableFramework T) : Prop :=
  framework.manyBodyConfigurationSpaceWave framework.selectedWave ∧
    framework.manyBodyGuidanceRelation framework.selectedWave

def ManyBodyCalculation
    (framework : HiddenVariableFramework T) : Prop :=
  framework.ManyBodySetup →
    framework.localMotionDependsOnRemoteConfiguration
        framework.selectedWave ∧
      framework.effectiveManyBodyInteraction framework.selectedWave

def TransitionPacketSetup
    (framework : HiddenVariableFramework T) : Prop :=
  framework.interactingWave framework.selectedWave ∧
    framework.asymptoticPacketsSeparated framework.selectedWave ∧
      framework.actualConfigurationOccupiesBranch
        framework.selectedConfiguration framework.selectedBranch
          framework.selectedWave ∧
        framework.branchCorrelatesOutcome
          framework.selectedBranch framework.selectedOutcome

def TransitionPacketCalculation
    (framework : HiddenVariableFramework T) : Prop :=
  framework.TransitionPacketSetup →
    framework.quantizedTransferInSelectedBranch framework.selectedBranch ∧
      framework.unoccupiedBranchesDynamicallyIrrelevant
        framework.selectedConfiguration framework.selectedBranch
          framework.selectedWave ∧
        framework.outcomeProbability
            framework.selectedEnsemble framework.selectedOutcome =
          framework.outcomeWeight
            framework.selectedWave framework.selectedOutcome

theorem configuration_space_dynamics_and_packet_selection_explain_correlated_quantized_transitions
    (framework : HiddenVariableFramework T)
    (manyBodySetup : framework.ManyBodySetup)
    (manyBodyCalculation : framework.ManyBodyCalculation)
    (transitionSetup : framework.TransitionPacketSetup)
    (transitionCalculation : framework.TransitionPacketCalculation) :
    framework.localMotionDependsOnRemoteConfiguration
        framework.selectedWave ∧
      framework.effectiveManyBodyInteraction framework.selectedWave ∧
        framework.quantizedTransferInSelectedBranch
            framework.selectedBranch ∧
          framework.unoccupiedBranchesDynamicallyIrrelevant
            framework.selectedConfiguration framework.selectedBranch
              framework.selectedWave ∧
            framework.outcomeProbability
                framework.selectedEnsemble framework.selectedOutcome =
              framework.outcomeWeight
                framework.selectedWave framework.selectedOutcome := by
  have manyBody := manyBodyCalculation manyBodySetup
  have transition := transitionCalculation transitionSetup
  exact
    ⟨manyBody.1, manyBody.2, transition.1, transition.2.1,
      transition.2.2⟩

def MeasurementPacketSetup
    (framework : HiddenVariableFramework T) : Prop :=
  framework.measurementInteractionCorrelatesBranches
      framework.selectedIntervention framework.selectedWave ∧
    framework.apparatusPacketsNonoverlapping framework.selectedWave ∧
      framework.actualConfigurationOccupiesBranch
        framework.selectedConfiguration framework.selectedBranch
          framework.selectedWave ∧
        framework.branchCorrelatesOutcome
          framework.selectedBranch framework.selectedOutcome ∧
          framework.SelectedApparatusPacketMeasurementAt

def MeasurementPacketCalculation
    (framework : HiddenVariableFramework T) : Prop :=
  framework.MeasurementPacketSetup →
    framework.recordDefiniteInOccupiedBranch
        framework.selectedRecord framework.selectedBranch
          framework.measurementRegime ∧
      framework.effectiveWaveIsOccupiedBranch
        framework.selectedWave framework.selectedBranch
          framework.measurementRegime ∧
        framework.unoccupiedBranchesDynamicallyIrrelevant
          framework.selectedConfiguration framework.selectedBranch
            framework.selectedWave ∧
          ¬framework.fundamentalWaveCollapseOccurs
            framework.selectedWave framework.measurementRegime ∧
            framework.standardOutcomeStatisticsRecovered
              framework.selectedWave framework.selectedEnsemble
                framework.measurementRegime ∧
              framework.SelectedApparatusPacketMeasurementAt

theorem nonoverlapping_apparatus_packets_and_actual_configuration_yield_effective_collapse
    (framework : HiddenVariableFramework T)
    (setup : framework.MeasurementPacketSetup)
    (calculation : framework.MeasurementPacketCalculation) :
    framework.recordDefiniteInOccupiedBranch
        framework.selectedRecord framework.selectedBranch
          framework.measurementRegime ∧
      framework.effectiveWaveIsOccupiedBranch
        framework.selectedWave framework.selectedBranch
          framework.measurementRegime ∧
        framework.unoccupiedBranchesDynamicallyIrrelevant
          framework.selectedConfiguration framework.selectedBranch
            framework.selectedWave ∧
          ¬framework.fundamentalWaveCollapseOccurs
            framework.selectedWave framework.measurementRegime ∧
            framework.standardOutcomeStatisticsRecovered
              framework.selectedWave framework.selectedEnsemble
                framework.measurementRegime ∧
              framework.SelectedApparatusPacketMeasurementAt :=
  calculation setup

theorem apparatus_measurement_retains_one_actual_outcome_and_born_weights
    (framework : HiddenVariableFramework T)
    (setup : framework.MeasurementPacketSetup)
    (calculation : framework.MeasurementPacketCalculation) :
    framework.apparatusPacketReadout.actualOccupiedOutcomeCount = 1 ∧
      framework.apparatusPacketReadout.leftBornWeight =
          framework.apparatusPacketReadout.leftWaveCoefficientMagnitude ^ 2 ∧
        framework.apparatusPacketReadout.rightBornWeight =
          framework.apparatusPacketReadout.rightWaveCoefficientMagnitude ^ 2 := by
  have sourceMeasurement := (calculation setup).2.2.2.2.2.1
  exact
    ⟨sourceMeasurement.2.1.2.2,
      sourceMeasurement.2.2.2.2.1,
      sourceMeasurement.2.2.2.2.2.1⟩

noncomputable def actualDensityLawAt (framework : HiddenVariableFramework T)
    (density : T.Density) (time : T.Time) : MeasureTheory.Measure T.Configuration :=
  framework.configurationMeasure.withDensity (fun configuration =>
    ENNReal.ofReal (framework.densityRealValueAt density configuration time))

noncomputable def actualBornLawAt (framework : HiddenVariableFramework T)
    (wave : T.Wave) (time : T.Time) : MeasureTheory.Measure T.Configuration :=
  GuidedDensityTransport.bornMeasure framework.configurationMeasure
    (fun configuration => framework.waveComplexValueAt wave configuration time)

noncomputable def actualEnsembleLawAt (framework : HiddenVariableFramework T)
    (ensemble : T.Ensemble) (time : T.Time) : MeasureTheory.Measure T.Configuration :=
  framework.actualDensityLawAt (framework.ensembleDensityAt ensemble time) time

noncomputable def actualTransportModel (framework : HiddenVariableFramework T) :
    GuidedDensityTransport.Model T.Time T.Configuration where
  coordinateMeasure := framework.configurationMeasure
  wave := fun time configuration => framework.waveComplexValueAt framework.selectedWave configuration time
  ensemble := framework.actualEnsembleLawAt framework.selectedEnsemble
  evolve := framework.guidedConfigurationMap framework.selectedWave

/-- The analytic flow input is distinct from common pushforward transport. -/
def ActualGuidanceTransport (framework : HiddenVariableFramework T) : Prop :=
  framework.PrintedPolarReductionFormulaBundle ∧ framework.GuidanceClockCalibration ∧
  ∀ᵐ initial ∂framework.actualBornLawAt framework.selectedWave framework.initialTime,
    (framework.actualGuidanceHistory initial).SolvesOn initial
      (framework.timeCoordinate framework.initialTime) (framework.timeCoordinate framework.selectedTime)

/-- Actual initial configurations follow the very current used by the Born law. -/
def ActualGuidedEnsemble (framework : HiddenVariableFramework T) : Prop :=
  framework.timeCoordinate framework.initialTime ≠ framework.timeCoordinate framework.selectedTime ∧
  ∀ᵐ initial ∂framework.actualEnsembleLawAt framework.selectedEnsemble framework.initialTime,
    framework.guidedConfigurationMap framework.selectedWave framework.initialTime framework.initialTime initial = initial ∧
    (framework.actualGuidanceHistory initial).position (framework.timeCoordinate framework.selectedTime) =
      framework.actualTransportModel.evolve framework.initialTime framework.selectedTime initial ∧
    ∀ time ∈ Set.uIcc (framework.timeCoordinate framework.initialTime)
        (framework.timeCoordinate framework.selectedTime),
      let history := framework.actualGuidanceHistory initial
      let point := PolarCurrent.atTime time (framework.configurationCoordinates (history.position time))
      framework.timeCoordinate (framework.timeAtCoordinate time) = time ∧
      framework.configurationAtCoordinates (framework.configurationCoordinates (history.position time)) =
        history.position time ∧
      0 < framework.coordinatePolarModel.density point ∧
      ∀ axis : Fin 3,
        deriv (fun value => framework.configurationCoordinates (history.position value) axis) time =
          framework.coordinatePolarModel.probabilityCurrent point axis.castSucc /
            framework.coordinatePolarModel.density point

def ActualDensityRealizationAt (framework : HiddenVariableFramework T) (time : T.Time) : Prop :=
  (∀ configuration, 0 ≤ framework.densityRealValueAt
    (framework.ensembleDensityAt framework.selectedEnsemble time) configuration time) ∧
    AEMeasurable (fun configuration => framework.densityRealValueAt
      (framework.ensembleDensityAt framework.selectedEnsemble time) configuration time)
      framework.configurationMeasure ∧
    ∀ configuration, framework.densityRealValueAt
      (framework.densityOfWave framework.selectedWave) configuration time =
        Complex.normSq (framework.waveComplexValueAt framework.selectedWave configuration time)

def ActualEquivarianceInputs (framework : HiddenVariableFramework T) : Prop :=
  framework.initialTime ≠ framework.selectedTime ∧
    framework.actualTransportModel.NormalizedBornStateAt framework.initialTime ∧
    framework.actualTransportModel.NontrivialBornEventAt framework.initialTime ∧
    framework.actualTransportModel.CommonTransportAt framework.initialTime framework.selectedTime ∧
    MeasureTheory.AEStronglyMeasurable
      (framework.actualTransportModel.wave framework.selectedTime) framework.configurationMeasure ∧
    framework.ActualDensityRealizationAt framework.initialTime ∧
    framework.ActualDensityRealizationAt framework.selectedTime ∧
    framework.ActualGuidanceTransport

/-- Part I p. 171: the actual initial ensemble law equals the initial Born law. -/
def InitialQuantumEquilibriumDensitySetup
    (framework : HiddenVariableFramework T) : Prop :=
  framework.actualEnsembleLawAt
      framework.selectedEnsemble framework.initialTime =
    framework.actualBornLawAt framework.selectedWave framework.initialTime

/--
The guidance postulate transports an ensemble density by the particle-current
continuity equation. This is distinct from the wave-density equation obtained
from polar decomposition.
-/
def GuidedEnsembleContinuityCalculation
    (framework : HiddenVariableFramework T) : Prop :=
  framework.ConfigurationGuidancePostulates →
    framework.ensembleDensityContinuityEquation
      (framework.ensembleDensityAt
        framework.selectedEnsemble framework.selectedTime)
      framework.selectedPhase framework.quantumEquilibriumRegime

/-- Equations (5) and (7) identify the two continuity evolutions. -/
def CommonGuidedDensityFlowCalculation
    (framework : HiddenVariableFramework T) : Prop :=
  framework.SchrodingerPolarSetup →
    framework.waveDensityContinuityEquation
        framework.selectedWaveDensity framework.selectedPhase
          framework.atomicRegime →
      framework.ensembleDensityContinuityEquation
          (framework.ensembleDensityAt
            framework.selectedEnsemble framework.selectedTime)
          framework.selectedPhase framework.quantumEquilibriumRegime →
        framework.bothDensitiesFollowSameFlow
          (framework.densityOfWave framework.selectedWave)
            (framework.ensembleDensityAt
              framework.selectedEnsemble framework.selectedTime)
            framework.selectedPhase framework.quantumEquilibriumRegime

def EquivarianceSetup
    (framework : HiddenVariableFramework T) : Prop :=
  framework.actualEnsembleLawAt
      framework.selectedEnsemble framework.initialTime =
    framework.actualBornLawAt framework.selectedWave framework.initialTime ∧
  framework.bothDensitiesFollowSameFlow
    (framework.densityOfWave framework.selectedWave)
      (framework.ensembleDensityAt
        framework.selectedEnsemble framework.selectedTime)
      framework.selectedPhase framework.quantumEquilibriumRegime

def EquivarianceCalculation
    (framework : HiddenVariableFramework T) : Prop :=
  framework.EquivarianceSetup →
    framework.ActualEquivarianceInputs

theorem the_actual_guided_ensemble_realizes_nonvacuous_born_equivariance
    (framework : HiddenVariableFramework T) (setup : framework.EquivarianceSetup)
    (calculation : framework.EquivarianceCalculation) :
    framework.actualTransportModel.NonvacuousBornEquivarianceAt
      framework.initialTime framework.selectedTime := by
  obtain ⟨distinct, normalized, nontrivial, transport, laterMeasurable, _initialReadout, _laterReadout, _guidance⟩ :=
    calculation setup
  exact framework.actualTransportModel
    |>.an_initially_normalized_nontrivial_born_law_has_nonvacuous_equivariance
      framework.initialTime framework.selectedTime distinct normalized nontrivial laterMeasurable transport setup.1

theorem actual_equivariance_uses_the_phase_gradient_guidance_flow
    (framework : HiddenVariableFramework T) (setup : framework.EquivarianceSetup)
    (calculation : framework.EquivarianceCalculation) : framework.ActualGuidedEnsemble := by
  obtain ⟨_, normalized, _, _, _, _, _, polar, clock, histories⟩ := calculation setup
  have current := framework.printed_polar_equations_give_actual_born_current polar
  haveI : MeasureTheory.IsProbabilityMeasure
      (framework.actualBornLawAt framework.selectedWave framework.initialTime) := normalized.2
  obtain ⟨initial, solution⟩ := histories.exists
  refine ⟨solution.2.1, ?_⟩
  rw [setup.1]
  filter_upwards [histories] with initial solution
  refine ⟨?_, ?_, ?_⟩
  · simpa only [actualGuidanceHistory, clock.1] using solution.2.2.1
  · change framework.guidedConfigurationMap framework.selectedWave framework.initialTime
      (framework.timeAtCoordinate (framework.timeCoordinate framework.selectedTime)) initial = _
    rw [clock.2.1]
    rfl
  · intro time inside
    have regular := solution.2.2.2 time inside
    have positive := framework.coordinatePolarModel.born_current_has_positive_density current _ regular.1
    refine ⟨clock.2.2 time inside, regular.2.1, positive, ?_⟩
    intro axis
    calc
      _ = (framework.actualGuidanceHistory initial).velocity time
          ((framework.actualGuidanceHistory initial).position time) axis :=
        (framework.actualGuidanceHistory initial).guidance_is_the_actual_trajectory_derivative solution time inside axis
      _ = _ := ?_
    rw [framework.coordinatePolarModel.current_is_density_times_guidance_velocity]
    apply (eq_div_iff (ne_of_gt positive)).2
    exact mul_comm _ _

theorem the_actual_guided_ensemble_has_born_equivariance_and_current_velocity
    (framework : HiddenVariableFramework T) (setup : framework.EquivarianceSetup)
    (calculation : framework.EquivarianceCalculation) :
    framework.actualTransportModel.NonvacuousBornEquivarianceAt framework.initialTime framework.selectedTime ∧
      framework.ActualGuidedEnsemble :=
  ⟨framework.the_actual_guided_ensemble_realizes_nonvacuous_born_equivariance setup calculation,
    framework.actual_equivariance_uses_the_phase_gradient_guidance_flow setup calculation⟩

theorem actual_configuration_transport_derives_later_density_agreement
    (framework : HiddenVariableFramework T) (setup : framework.EquivarianceSetup)
    (calculation : framework.EquivarianceCalculation) :
    framework.actualEnsembleLawAt framework.selectedEnsemble framework.selectedTime =
      framework.actualBornLawAt framework.selectedWave framework.selectedTime :=
  (framework.the_actual_guided_ensemble_realizes_nonvacuous_born_equivariance
    setup calculation).2.2.2.2.2.1

theorem a_realized_source_density_defines_the_actual_born_measure
    (framework : HiddenVariableFramework T) (time : T.Time)
    (realization : framework.ActualDensityRealizationAt time) :
    framework.actualDensityLawAt (framework.densityOfWave framework.selectedWave) time =
      framework.actualBornLawAt framework.selectedWave time := by
  unfold actualDensityLawAt actualBornLawAt GuidedDensityTransport.bornMeasure
  congr 1
  funext configuration
  rw [realization.2.2 configuration]

theorem actual_equivariance_retains_the_source_density_calibration
    (framework : HiddenVariableFramework T) (setup : framework.EquivarianceSetup)
    (calculation : framework.EquivarianceCalculation) :
    framework.ActualDensityRealizationAt framework.initialTime ∧
      framework.ActualDensityRealizationAt framework.selectedTime ∧
        framework.actualEnsembleLawAt framework.selectedEnsemble framework.selectedTime =
          framework.actualDensityLawAt (framework.densityOfWave framework.selectedWave) framework.selectedTime := by
  obtain ⟨_, _, _, _, _, initial, later, _guidance⟩ := calculation setup
  refine ⟨initial, later, ?_⟩
  rw [framework.a_realized_source_density_defines_the_actual_born_measure framework.selectedTime later]
  exact framework.actual_configuration_transport_derives_later_density_agreement setup calculation

/--
Raw Part I source chain. It contains neither an assembled equivariance setup
nor any shared endpoint or explanation.
-/
def bohmGuidedDensityEquivarianceDerivationObtains
    (framework : HiddenVariableFramework T) :
    BohmGuidedDensityEquivarianceDerivation → Prop
  | .schrodingerContinuityGuidanceAndEnsembleConservation =>
      framework.InitialQuantumEquilibriumDensitySetup ∧
        framework.SchrodingerPolarSetup ∧
          framework.PolarDecompositionCalculation ∧
            framework.ConfigurationGuidancePostulates ∧
              framework.GuidedEnsembleContinuityCalculation ∧
                framework.CommonGuidedDensityFlowCalculation ∧
                  framework.EquivarianceCalculation

theorem bohm_source_inputs_establish_equivariance_setup_and_calculation
    (framework : HiddenVariableFramework T)
    (source : framework.bohmGuidedDensityEquivarianceDerivationObtains
      .schrodingerContinuityGuidanceAndEnsembleConservation) :
    framework.EquivarianceSetup ∧ framework.EquivarianceCalculation := by
  rcases source with
    ⟨initialAgreement, polarSetup, polarCalculation, guidancePostulates,
      ensembleCalculation, commonFlowCalculation,
      equivarianceCalculation⟩
  have polarResult := polarCalculation polarSetup
  have ensembleContinuity := ensembleCalculation guidancePostulates
  have commonFlow :=
    commonFlowCalculation polarSetup polarResult.2.2.2.1 ensembleContinuity
  exact ⟨⟨initialAgreement, commonFlow⟩, equivarianceCalculation⟩

noncomputable def toGuidedDensityEquivarianceContext
    (framework : HiddenVariableFramework T) :
    GuidedDensityEquivarianceContext
      T.Wave T.Ensemble (MeasureTheory.Measure T.Configuration) T.Time T.Regime where
  selectedWave := framework.selectedWave
  selectedEnsemble := framework.selectedEnsemble
  selectedInitialTime := framework.initialTime
  selectedLaterTime := framework.selectedTime
  selectedRegime := framework.quantumEquilibriumRegime
  waveDensityAt := framework.actualBornLawAt
  ensembleDensityAt := framework.actualEnsembleLawAt
  commonGuidedContinuityEvolutionAt :=
    fun wave ensemble initialTime laterTime regime =>
      wave = framework.selectedWave ∧
        ensemble = framework.selectedEnsemble ∧
          initialTime = framework.initialTime ∧
            laterTime = framework.selectedTime ∧
              regime = framework.quantumEquilibriumRegime ∧
                framework.bothDensitiesFollowSameFlow
                  (framework.densityOfWave wave)
                    (framework.ensembleDensityAt ensemble laterTime)
                      framework.selectedPhase regime

structure BohmEquivarianceWorld (T : BohmTypes) where
  wave : T.Wave
  ensemble : T.Ensemble
  initialTime : T.Time
  laterTime : T.Time
  regime : T.Regime

noncomputable def sharedGuidedDensityEquivarianceModel
    (framework : HiddenVariableFramework T) :
    GuidedDensityEquivarianceModel
      T.Wave T.Ensemble (MeasureTheory.Measure T.Configuration) T.Time T.Regime :=
  framework.toGuidedDensityEquivarianceContext.selectedModel

theorem guided_density_equivariance_model_retains_paper_semantics
    (framework : HiddenVariableFramework T) :
    framework.toGuidedDensityEquivarianceContext
      |>.SelectedGuidedDensityEquivarianceSemanticsAt
        framework.sharedGuidedDensityEquivarianceModel :=
  rfl

def toGuidedDensityEquivarianceInterpretation
    (framework : HiddenVariableFramework T) :
    GuidedDensityEquivarianceInterpretation
      (HiddenVariableFramework T)
      (BohmEquivarianceWorld T)
      T.Wave T.Ensemble (MeasureTheory.Measure T.Configuration) T.Time T.Regime where
  theoryUsesGuidedDensityModel := fun theory model =>
    theory = framework ∧
      model = framework.sharedGuidedDensityEquivarianceModel ∧
        (framework.toGuidedDensityEquivarianceContext
          |>.SelectedGuidedDensityEquivarianceSemanticsAt model)
  guidedDensityModelRepresentsWorld := fun model world =>
    model = framework.sharedGuidedDensityEquivarianceModel ∧
      world.wave = framework.selectedWave ∧
        world.ensemble = framework.selectedEnsemble ∧
          world.initialTime = framework.initialTime ∧
            world.laterTime = framework.selectedTime ∧
              world.regime = framework.quantumEquilibriumRegime ∧
                (framework.toGuidedDensityEquivarianceContext
                  |>.SelectedGuidedDensityEquivarianceSemanticsAt model)
  theoryClaim := fun _theory model claim =>
    framework.toGuidedDensityEquivarianceContext.ClaimHoldsAt model claim
  physicalClaim := fun _world model claim =>
    framework.toGuidedDensityEquivarianceContext.ClaimHoldsAt model claim

theorem bohm_equivariance_setup_realizes_shared_setup
    (framework : HiddenVariableFramework T)
    (setup : framework.EquivarianceSetup) :
    framework.toGuidedDensityEquivarianceContext
      |>.GuidedDensityEquivarianceSetupAt
        framework.sharedGuidedDensityEquivarianceModel :=
  ⟨framework.guided_density_equivariance_model_retains_paper_semantics,
    setup.1, rfl, rfl, rfl, rfl, rfl, setup.2⟩

theorem bohm_equivariance_calculation_realizes_shared_calculation
    (framework : HiddenVariableFramework T)
    (calculation : framework.EquivarianceCalculation) :
    framework.toGuidedDensityEquivarianceContext
      |>.EquivarianceCalculationAt
        framework.sharedGuidedDensityEquivarianceModel := by
  intro sharedSetup
  exact framework.actual_configuration_transport_derives_later_density_agreement
    ⟨sharedSetup.2.1, sharedSetup.2.2.2.2.2.2.2⟩ calculation

theorem bohm_inputs_make_shared_equivariance_route_applicable
    (framework : HiddenVariableFramework T)
    (setup : framework.EquivarianceSetup)
    (calculation : framework.EquivarianceCalculation) :
    framework.toGuidedDensityEquivarianceContext
      |>.GuidedDensityEquivarianceRouteApplicableAt
        framework.sharedGuidedDensityEquivarianceModel := by
  let shared := framework.toGuidedDensityEquivarianceContext
  exact
    shared.setup_and_calculation_make_route_applicable
      (framework.bohm_equivariance_setup_realizes_shared_setup setup)
      (framework
        |>.bohm_equivariance_calculation_realizes_shared_calculation
          calculation)

theorem bohm_source_inputs_make_shared_equivariance_route_applicable
    (framework : HiddenVariableFramework T)
    (source : framework.bohmGuidedDensityEquivarianceDerivationObtains
      .schrodingerContinuityGuidanceAndEnsembleConservation) :
    framework.toGuidedDensityEquivarianceContext
      |>.GuidedDensityEquivarianceRouteApplicableAt
        framework.sharedGuidedDensityEquivarianceModel := by
  have localRoute :=
    framework
      |>.bohm_source_inputs_establish_equivariance_setup_and_calculation
        source
  exact
    framework.bohm_inputs_make_shared_equivariance_route_applicable
      localRoute.1 localRoute.2

theorem bohm_source_inputs_realize_structural_guided_density_equivariance_explanation
    (framework : HiddenVariableFramework T)
    (source : framework.bohmGuidedDensityEquivarianceDerivationObtains
      .schrodingerContinuityGuidanceAndEnsembleConservation) :
    framework.toGuidedDensityEquivarianceContext
      |>.DirectStructuralGuidedDensityEquivarianceExplanationAt
        framework.sharedGuidedDensityEquivarianceModel :=
  framework.toGuidedDensityEquivarianceContext
    |>.applicable_route_realizes_structural_guided_density_equivariance_explanation
      (framework.bohm_source_inputs_make_shared_equivariance_route_applicable
        source)

theorem bohm_source_inputs_realize_source_structural_guided_density_equivariance_explanation
    (framework : HiddenVariableFramework T)
    (source : framework.bohmGuidedDensityEquivarianceDerivationObtains
      .schrodingerContinuityGuidanceAndEnsembleConservation) :
    framework.toGuidedDensityEquivarianceContext
      |>.DirectSourceStructuralGuidedDensityEquivarianceExplanationAt
        framework.sharedGuidedDensityEquivarianceModel
          .schrodingerContinuityGuidanceAndEnsembleConservation
            framework.bohmGuidedDensityEquivarianceDerivationObtains :=
  framework.toGuidedDensityEquivarianceContext
    |>.source_derivation_and_applicable_route_realize_source_structural_guided_density_equivariance_explanation
      .schrodingerContinuityGuidanceAndEnsembleConservation
      framework.bohmGuidedDensityEquivarianceDerivationObtains source
      (framework.bohm_source_inputs_make_shared_equivariance_route_applicable
        source)

theorem bohm_route_realizes_shared_guided_density_equivariance
    (framework : HiddenVariableFramework T)
    (setup : framework.EquivarianceSetup)
    (calculation : framework.EquivarianceCalculation) :
    framework.toGuidedDensityEquivarianceContext
      |>.EstablishedGuidedDensityEquivarianceAt
        framework.sharedGuidedDensityEquivarianceModel := by
  let shared := framework.toGuidedDensityEquivarianceContext
  exact
    shared.applicable_route_establishes_guided_density_equivariance
      (framework.bohm_inputs_make_shared_equivariance_route_applicable
        setup calculation)

/--
Part I p. 171 reaches the model-native stopping point: the selected ensemble
starts with the wave density, both densities follow the selected common flow,
and the later density agreement is retained. This does not add the separate
Part II relaxation expectation.
-/
theorem bohm_route_exhibits_nonvacuous_shared_guided_density_equivariance
    (framework : HiddenVariableFramework T)
    (setup : framework.EquivarianceSetup)
    (calculation : framework.EquivarianceCalculation) :
    framework.sharedGuidedDensityEquivarianceModel
      |>.NonvacuousGuidedDensityEquivarianceAt :=
  framework.toGuidedDensityEquivarianceContext
    |>.established_equivariance_exhibits_nonvacuous_guided_density_equivariance
      (framework
        |>.bohm_route_realizes_shared_guided_density_equivariance
          setup calculation)

theorem established_bohm_equivariance_realizes_every_shared_claim
    (framework : HiddenVariableFramework T)
    (established :
      framework.toGuidedDensityEquivarianceContext
        |>.EstablishedGuidedDensityEquivarianceAt
          framework.sharedGuidedDensityEquivarianceModel) :
    ∀ claim,
      framework.toGuidedDensityEquivarianceContext
        |>.ClaimHoldsAt
          framework.sharedGuidedDensityEquivarianceModel
          claim :=
  framework.toGuidedDensityEquivarianceContext
    |>.established_equivariance_realizes_every_shared_claim
      established

theorem bohm_guided_density_model_inputs_establish_theory_model_grounding
    (framework : HiddenVariableFramework T)
    (setup : framework.EquivarianceSetup) :
    framework.toGuidedDensityEquivarianceContext
      |>.TheoryModelGroundingAt
        framework.toGuidedDensityEquivarianceInterpretation
        framework
        ⟨framework.selectedWave, framework.selectedEnsemble,
          framework.initialTime, framework.selectedTime,
          framework.quantumEquilibriumRegime⟩
        framework.sharedGuidedDensityEquivarianceModel := by
  apply
    framework.toGuidedDensityEquivarianceContext
      |>.theory_model_inputs_establish_grounding
        framework.toGuidedDensityEquivarianceInterpretation
  · exact framework.bohm_equivariance_setup_realizes_shared_setup setup
  · exact
      ⟨rfl, rfl,
        framework.guided_density_equivariance_model_retains_paper_semantics⟩
  · exact
      ⟨rfl, rfl, rfl, rfl, rfl, rfl,
        framework.guided_density_equivariance_model_retains_paper_semantics⟩
  · intro _claim modelClaim
    exact modelClaim
  · intro _claim modelClaim
    exact modelClaim

theorem bohm_route_establishes_theory_model_grounded_equivariance
    (framework : HiddenVariableFramework T)
    (setup : framework.EquivarianceSetup)
    (calculation : framework.EquivarianceCalculation) :
    framework.toGuidedDensityEquivarianceContext
      |>.TheoryModelGroundedGuidedDensityEquivarianceAt
        framework.toGuidedDensityEquivarianceInterpretation
        framework
        ⟨framework.selectedWave, framework.selectedEnsemble,
          framework.initialTime, framework.selectedTime,
          framework.quantumEquilibriumRegime⟩
        framework.sharedGuidedDensityEquivarianceModel := by
  let shared := framework.toGuidedDensityEquivarianceContext
  have established :=
    framework.bohm_route_realizes_shared_guided_density_equivariance
      setup calculation
  exact
    shared
      |>.established_equivariance_and_grounding_establish_grounded_equivariance
        established
        (framework
          |>.bohm_guided_density_model_inputs_establish_theory_model_grounding
            setup)

theorem grounded_bohm_equivariance_transfers_every_shared_claim
    (framework : HiddenVariableFramework T)
    (setup : framework.EquivarianceSetup)
    (calculation : framework.EquivarianceCalculation) :
    ∀ claim,
      (framework.toGuidedDensityEquivarianceContext
        |>.toTheoryModelContext
          framework.toGuidedDensityEquivarianceInterpretation
        |>.theoryEntails
          (PhysicsLogic.Framework.GuidedDensityEquivarianceContext.guidedDensityEquivarianceTheoryAt
            framework
            framework.sharedGuidedDensityEquivarianceModel)
          claim ()) ∧
        (framework.toGuidedDensityEquivarianceContext
          |>.toTheoryModelContext
            framework.toGuidedDensityEquivarianceInterpretation
          |>.trueIn
            (PhysicsLogic.Framework.GuidedDensityEquivarianceContext.guidedDensityEquivarianceWorldAt
              (BohmEquivarianceWorld.mk
                framework.selectedWave framework.selectedEnsemble
                  framework.initialTime framework.selectedTime
                    framework.quantumEquilibriumRegime)
              framework.sharedGuidedDensityEquivarianceModel)
            claim ()) := by
  have grounded :=
    framework.bohm_route_establishes_theory_model_grounded_equivariance
      setup calculation
  exact
    framework.toGuidedDensityEquivarianceContext
      |>.grounded_equivariance_transfers_all_claims_to_theory_and_world
        grounded

def RelaxationAssessment
    (framework : HiddenVariableFramework T) : Prop :=
  framework.relaxationTowardWaveDensityExpected
      framework.selectedEnsemble framework.quantumEquilibriumRegime ∧
    ¬framework.detailedRelaxationProofSupplied
      framework.selectedEnsemble framework.quantumEquilibriumRegime

theorem equilibrium_is_preserved_while_general_relaxation_remains_an_expectation
    (framework : HiddenVariableFramework T)
    (setup : framework.EquivarianceSetup)
    (calculation : framework.EquivarianceCalculation)
    (assessment : framework.RelaxationAssessment) :
    framework.actualEnsembleLawAt
        framework.selectedEnsemble framework.selectedTime =
      framework.actualBornLawAt framework.selectedWave framework.selectedTime ∧
      framework.relaxationTowardWaveDensityExpected
          framework.selectedEnsemble framework.quantumEquilibriumRegime ∧
        ¬framework.detailedRelaxationProofSupplied
          framework.selectedEnsemble framework.quantumEquilibriumRegime :=
  by
    have established :=
      framework.bohm_route_realizes_shared_guided_density_equivariance
        setup calculation
    exact ⟨established.2.2.2, assessment.1, assessment.2⟩

def StandardMomentumMeasurementRun
    (framework : HiddenVariableFramework T) : Prop :=
  framework.performs
      framework.standardProcedure framework.selectedApparatus
        framework.selectedIntervention framework.electronSystem
          framework.selectedState framework.postMeasurementState
            framework.selectedRecord framework.measurementRegime ∧
    framework.recordIndicates
      framework.selectedRecord framework.actualMomentumQuantity
        framework.measuredValue framework.measurementRegime

/-!
## Mathematical momentum observable and premeasurement momentum

Source anchor: Bohm 1952 Part II, pp. 183-184. In the standard momentum
procedure, the apparatus records a momentum generated through the measurement
interaction; the paper explicitly warns that this value need not be the
particle's momentum before measurement. The adapter below therefore realizes
the standard formal observable-to-quantity association while refuting its
faithfulness for the selected contextual run.
-/

structure FormalMeasurementState (State : Type u) where
  state : State

def selectedFormalMeasurementState
    (framework : HiddenVariableFramework T) :
    FormalMeasurementState T.State where
  state := framework.selectedState

def toMomentumQuantityRepresentationContext
    (framework : HiddenVariableFramework T) :
    QuantityRepresentationContext
      T.System T.State (FormalMeasurementState T.State) T.Quantity
        T.Observable T.Value T.Value T.Regime where
  physicallyHasValueAt := fun quantity state system value _regime =>
    framework.quantityHasValue quantity system state value
  mathematicalStateAdmissibleAt := fun formalState regime =>
    formalState.state = framework.selectedState ∧
      regime = framework.measurementRegime
  mathematicalQuantityAdmissibleAt := fun observable regime =>
    observable = framework.standardMomentumObservable ∧
      regime = framework.measurementRegime
  representsStateAt := fun formalState state system regime =>
    formalState.state = state ∧
      state = framework.selectedState ∧
        system = framework.electronSystem ∧
          regime = framework.measurementRegime
  representsQuantityAt := fun observable quantity system regime =>
    observable = framework.standardMomentumObservable ∧
      quantity = framework.actualMomentumQuantity ∧
        system = framework.electronSystem ∧
          regime = framework.measurementRegime
  assignsValueAt := fun observable formalState value regime =>
    observable = framework.standardMomentumObservable ∧
      formalState.state = framework.selectedState ∧
        value = framework.measuredValue ∧
          regime = framework.measurementRegime ∧
            framework.apparatusContextAffectsOutcome
              framework.selectedApparatus observable value
  representsValueAt :=
    fun mathematicalValue physicalValue _observable _quantity _regime =>
      mathematicalValue = physicalValue

def ContextualObservableCalculation
    (framework : HiddenVariableFramework T) : Prop :=
  framework.StandardMomentumMeasurementRun →
    framework.quantityHasValue
        framework.actualMomentumQuantity framework.electronSystem
          framework.selectedState framework.actualMomentumValue ∧
      framework.measuredValue ≠ framework.actualMomentumValue ∧
        ¬framework.quantityHasValue
          framework.actualMomentumQuantity framework.electronSystem
            framework.selectedState framework.measuredValue ∧
          framework.standardMeasurementTransformsWave
            framework.standardProcedure framework.selectedWave ∧
            framework.apparatusContextAffectsOutcome
              framework.selectedApparatus
                framework.standardMomentumObservable framework.measuredValue ∧
              framework.SelectedContextualMomentumMeasurementAt

theorem standard_momentum_observable_need_not_reveal_premeasurement_particle_momentum
    (framework : HiddenVariableFramework T)
    (run : framework.StandardMomentumMeasurementRun)
    (calculation : framework.ContextualObservableCalculation) :
    framework.quantityHasValue
        framework.actualMomentumQuantity framework.electronSystem
          framework.selectedState framework.actualMomentumValue ∧
      framework.measuredValue ≠ framework.actualMomentumValue ∧
        framework.valueIndicationContext.UnfaithfullyMeasuresAt
          framework.standardProcedure framework.actualMomentumQuantity
            framework.electronSystem framework.measurementRegime ∧
          framework.standardMeasurementTransformsWave
            framework.standardProcedure framework.selectedWave ∧
            framework.apparatusContextAffectsOutcome
              framework.selectedApparatus
                framework.standardMomentumObservable framework.measuredValue ∧
              framework.SelectedContextualMomentumMeasurementAt := by
  have result := calculation run
  exact
    ⟨result.1, result.2.1,
      ⟨framework.selectedApparatus, framework.selectedIntervention,
        framework.selectedState, framework.postMeasurementState,
        framework.selectedRecord, framework.measuredValue,
        run.1, run.2, result.2.2.1⟩,
      result.2.2.2.1, result.2.2.2.2.1, result.2.2.2.2.2⟩

theorem contextual_measurement_retains_distinct_apparatus_distributions
    (framework : HiddenVariableFramework T)
    (run : framework.StandardMomentumMeasurementRun)
    (calculation : framework.ContextualObservableCalculation) :
    framework.contextualMeasurementReadout.positionApparatusConfiguration ≠
        framework.contextualMeasurementReadout.momentumApparatusConfiguration ∧
      framework.contextualMeasurementReadout.positionContextDistributionWeight ≠
        framework.contextualMeasurementReadout.momentumContextDistributionWeight := by
  have contexts := (calculation run).2.2.2.2.2.1.1
  exact ⟨contexts.1, contexts.2.2.2.2.2⟩

theorem standard_momentum_mathematical_observable_is_actively_unfaithful
    (framework : HiddenVariableFramework T)
    (run : framework.StandardMomentumMeasurementRun)
    (calculation : framework.ContextualObservableCalculation) :
    (framework.toMomentumQuantityRepresentationContext
      |>.RepresentationalSetupAt
          framework.selectedFormalMeasurementState framework.selectedState
            framework.standardMomentumObservable
              framework.actualMomentumQuantity framework.electronSystem
                framework.measurementRegime) ∧
      framework.toMomentumQuantityRepresentationContext.assignsValueAt
          framework.standardMomentumObservable
            framework.selectedFormalMeasurementState framework.measuredValue
              framework.measurementRegime ∧
        framework.toMomentumQuantityRepresentationContext.physicallyHasValueAt
            framework.actualMomentumQuantity framework.selectedState
              framework.electronSystem framework.actualMomentumValue
                framework.measurementRegime ∧
          framework.measuredValue ≠ framework.actualMomentumValue ∧
            (framework.toMomentumQuantityRepresentationContext
              |>.UnfaithfullyRepresentsAt
                framework.standardMomentumObservable
                  framework.actualMomentumQuantity framework.electronSystem
                    framework.measurementRegime) := by
  have result := calculation run
  have representationSetup :
      framework.toMomentumQuantityRepresentationContext
        |>.RepresentationalSetupAt
          framework.selectedFormalMeasurementState framework.selectedState
            framework.standardMomentumObservable
              framework.actualMomentumQuantity framework.electronSystem
                framework.measurementRegime :=
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
      ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩
  have assignment :
      framework.toMomentumQuantityRepresentationContext.assignsValueAt
        framework.standardMomentumObservable
          framework.selectedFormalMeasurementState framework.measuredValue
            framework.measurementRegime :=
    ⟨rfl, rfl, rfl, rfl, result.2.2.2.2.1⟩
  exact
    ⟨representationSetup, assignment, result.1, result.2.1,
      ⟨framework.selectedFormalMeasurementState, framework.selectedState,
        framework.measuredValue, framework.measuredValue,
        ⟨representationSetup, assignment, rfl⟩, result.2.2.1⟩⟩

def EPRSetup
    (framework : HiddenVariableFramework T) : Prop :=
  framework.eprCorrelatedState framework.selectedWave ∧
    framework.manyBodyConfigurationSpaceWave framework.selectedWave

def EPRCalculation
    (framework : HiddenVariableFramework T) : Prop :=
  framework.EPRSetup →
    framework.distantChoiceChangesConditionalMotion framework.selectedWave ∧
      framework.instantaneousConfigurationSpaceInfluence
        framework.selectedWave ∧
        ¬framework.controllableSignalTransmitted
          framework.selectedWave framework.quantumEquilibriumRegime ∧
          framework.standardPredictionsRelativisticallyConsistent
            framework.selectedWave framework.relativisticRegime ∧
            framework.SelectedEPRSourceCorrelationsAt

theorem epr_route_is_nonlocal_but_not_a_controllable_signal_in_quantum_equilibrium
    (framework : HiddenVariableFramework T)
    (setup : framework.EPRSetup)
    (calculation : framework.EPRCalculation) :
    framework.distantChoiceChangesConditionalMotion framework.selectedWave ∧
      framework.instantaneousConfigurationSpaceInfluence
        framework.selectedWave ∧
        ¬framework.controllableSignalTransmitted
          framework.selectedWave framework.quantumEquilibriumRegime ∧
          framework.standardPredictionsRelativisticallyConsistent
            framework.selectedWave framework.relativisticRegime ∧
            framework.SelectedEPRSourceCorrelationsAt :=
  calculation setup

theorem epr_analysis_retains_equal_marginal_and_remote_motion_change
    (framework : HiddenVariableFramework T)
    (setup : framework.EPRSetup)
    (calculation : framework.EPRCalculation) :
    framework.eprCorrelationReadout.remoteMomentumBeforeChoice ≠
        framework.eprCorrelationReadout.remoteMomentumAfterChoice ∧
      framework.eprCorrelationReadout.remoteOperationalMarginalAfter =
        framework.eprCorrelationReadout.remoteOperationalMarginalBefore := by
  have correlations := (calculation setup).2.2.2.2.1
  exact ⟨correlations.2.1, correlations.2.2.2.2⟩

def RadiationFieldSetup
    (framework : HiddenVariableFramework T) : Prop :=
  framework.radiationModeHasActualConfiguration
      framework.selectedRadiationMode ∧
    framework.radiationSuperWaveFunctional framework.selectedWave

def RadiationFieldCalculation
    (framework : HiddenVariableFramework T) : Prop :=
  framework.RadiationFieldSetup →
    framework.radiationQuantumPotentialModifiesFieldEquation
        framework.selectedWave ∧
      framework.photoelectricPacketsSeparate framework.selectedWave ∧
        framework.comptonPacketsSeparate framework.selectedWave ∧
          framework.radiationEnergyTransferQuantized
              framework.selectedWave ∧
            framework.radiationProbabilitiesStandard framework.selectedWave

theorem field_configuration_and_superwave_extend_packet_logic_to_radiation_quanta
    (framework : HiddenVariableFramework T)
    (setup : framework.RadiationFieldSetup)
    (calculation : framework.RadiationFieldCalculation) :
    framework.radiationQuantumPotentialModifiesFieldEquation
        framework.selectedWave ∧
      framework.photoelectricPacketsSeparate framework.selectedWave ∧
        framework.comptonPacketsSeparate framework.selectedWave ∧
          framework.radiationEnergyTransferQuantized
              framework.selectedWave ∧
            framework.radiationProbabilitiesStandard
              framework.selectedWave :=
  calculation setup

def CompletionSetup
    (framework : HiddenVariableFramework T)
    (sector : T.Observable → Prop) : Prop :=
  framework.physicallyAdmissible
      framework.configurationElement framework.atomicRegime ∧
    ¬framework.representedBy
      framework.waveOnlyDescription framework.configurationElement
        framework.atomicRegime ∧
      framework.extendsWith
        framework.waveOnlyDescription framework.configurationSupplement
          framework.completedDescription ∧
        framework.completenessContext.CompleteAt
          framework.completedDescription framework.atomicRegime ∧
          (∀ system,
            framework.physicalSystem system →
              framework.governs
                framework.selectedDynamics system framework.atomicRegime) ∧
            framework.predictionContext.EmpiricallyEquivalent
              framework.waveOnlyDescription framework.completedDescription
                framework.atomicRegime sector ∧
              framework.physicalSystem framework.electronSystem

/-!
Part I, pp. 166-169, contrasts the wave function as a purportedly complete
specification of an individual system with a description supplemented by
precisely defined particle variables. The neutral descriptive conclusion is
kept separate from the later deterministic and empirical-equivalence claims.
-/

def EstablishedDescriptiveCompletionTransition
    (framework : HiddenVariableFramework T) : Prop :=
  framework.completenessContext.IncompleteAt
      framework.waveOnlyDescription framework.atomicRegime ∧
    framework.completenessContext.CompleteAt
        framework.completedDescription framework.atomicRegime ∧
      ¬framework.completenessContext.CompleteAt
        framework.waveOnlyDescription framework.atomicRegime

theorem completion_setup_realizes_descriptive_completeness_transition
    (framework : HiddenVariableFramework T)
    (sector : T.Observable → Prop)
    (setup : framework.CompletionSetup sector) :
    framework.EstablishedDescriptiveCompletionTransition := by
  rcases setup with
    ⟨admissible, notRepresented, _extension, complete, _universal,
      _equivalent, _physicalElectron⟩
  have incomplete :
      framework.completenessContext.IncompleteAt
        framework.waveOnlyDescription framework.atomicRegime :=
    ⟨framework.configurationElement, admissible, notRepresented⟩
  exact
    ⟨incomplete, complete,
      incompleteness_excludes_completeness framework.completenessContext
        framework.waveOnlyDescription framework.atomicRegime incomplete⟩

theorem paper_realizes_supplemented_deterministic_completion
    (framework : HiddenVariableFramework T)
    (sector : T.Observable → Prop)
    (setup : framework.CompletionSetup sector)
    (deterministic : framework.selectedDynamics.ForwardDeterministic) :
    framework.toSupplementedCompletionContext.SupplementedDeterministicCompletionAt
      framework.waveOnlyDescription framework.completedDescription
        framework.configurationSupplement framework.selectedDynamics
          framework.atomicRegime sector := by
  rcases setup with
    ⟨admissible, notRepresented, extension, complete, universal, equivalent,
      physicalElectron⟩
  have law :
      framework.toSupplementedCompletionContext
        |>.SupplementedDeterministicCompletionLawAt
          framework.waveOnlyDescription framework.completedDescription
            framework.configurationSupplement framework.selectedDynamics
              framework.atomicRegime sector :=
    ⟨⟨framework.configurationElement, admissible, notRepresented⟩,
      extension, complete, deterministic, universal, equivalent⟩
  exact ⟨law, ⟨framework.electronSystem, physicalElectron⟩⟩

def PredictiveBranchingSetup
    (framework : HiddenVariableFramework T) : Prop :=
  framework.leftOutcome ≠ framework.rightOutcome ∧
    framework.descriptionAssignsPositiveWeight
      framework.waveOnlyDescription framework.selectedState
        framework.leftOutcome ∧
      framework.descriptionAssignsPositiveWeight
        framework.waveOnlyDescription framework.selectedState
          framework.rightOutcome

def IndividualOutcomeDetermination
    (framework : HiddenVariableFramework T) : Prop :=
  ∀ outcome,
    framework.physicallyPossibleOutcome framework.selectedState outcome →
      outcome = framework.selectedOutcome

theorem probabilistic_predictions_coexist_with_a_determinate_individual_outcome
    (framework : HiddenVariableFramework T)
    (branching : framework.PredictiveBranchingSetup)
    (determinate : framework.IndividualOutcomeDetermination) :
    framework.probabilisticDescription.PredictivelyBranchesAt
        framework.waveOnlyDescription framework.selectedState ∧
      ¬framework.possibilityContext.OnticallyBranchesAt
        framework.selectedState := by
  constructor
  · exact
      ⟨framework.leftOutcome, framework.rightOutcome,
        branching.2.1, branching.2.2, branching.1⟩
  · intro onticBranching
    obtain ⟨_complete, left, right, leftPossible, rightPossible, distinct⟩ :=
      onticBranching
    exact distinct
      ((determinate left leftPossible).trans
        (determinate right rightPossible).symm)

def DistinctProbabilityRoleResult
    (framework : HiddenVariableFramework T) : Prop :=
  framework.toPredictiveProbabilityContext.predictiveProbability
      framework.selectedWave framework.selectedOutcome
        (framework.outcomeWeight
          framework.selectedWave framework.selectedOutcome)
        framework.measurementRegime ∧
    framework.toEnsembleProbabilityContext.ensembleProbability
      framework.selectedEnsemble framework.selectedOutcome
        (framework.outcomeWeight
          framework.selectedWave framework.selectedOutcome)
        framework.measurementRegime ∧
    ¬framework.possibilityContext.OnticallyBranchesAt
      framework.selectedState

theorem standard_statistics_and_hidden_configuration_keep_probability_roles_distinct
    (framework : HiddenVariableFramework T)
    (standardStatistics :
      framework.standardOutcomeStatisticsRecovered
        framework.selectedWave framework.selectedEnsemble
          framework.measurementRegime)
    (outcomeAgreement :
      framework.outcomeProbability
          framework.selectedEnsemble framework.selectedOutcome =
        framework.outcomeWeight
          framework.selectedWave framework.selectedOutcome)
    (branching : framework.PredictiveBranchingSetup)
    (determinate : framework.IndividualOutcomeDetermination) :
    framework.DistinctProbabilityRoleResult := by
  have noOnticBranching :=
    (framework.probabilistic_predictions_coexist_with_a_determinate_individual_outcome
      branching determinate).2
  exact
    ⟨⟨standardStatistics, rfl⟩,
      ⟨standardStatistics, outcomeAgreement⟩,
      noOnticBranching⟩

def PaperScopeAssessment
    (framework : HiddenVariableFramework T) : Prop :=
  framework.standardTheoryApplicableIn framework.atomicRegime ∧
    ¬framework.interpretationsExperimentallyDistinguishableIn
      framework.atomicRegime ∧
      framework.shortDistanceModificationProposedIn
        framework.shortDistanceRegime ∧
        ¬framework.shortDistanceModificationEstablishedIn
          framework.shortDistanceRegime ∧
          ¬framework.relativisticCompletionSuppliedIn
            framework.shortDistanceRegime

theorem empirical_equivalence_is_atomic_regime_scoped_and_short_distance_extensions_remain_speculative
    (framework : HiddenVariableFramework T)
    (scope : framework.PaperScopeAssessment) :
    framework.standardTheoryApplicableIn framework.atomicRegime ∧
      ¬framework.interpretationsExperimentallyDistinguishableIn
        framework.atomicRegime ∧
        framework.shortDistanceModificationProposedIn
          framework.shortDistanceRegime ∧
          ¬framework.shortDistanceModificationEstablishedIn
            framework.shortDistanceRegime ∧
            ¬framework.relativisticCompletionSuppliedIn
              framework.shortDistanceRegime :=
  scope

namespace Countermodels

structure ReducedPolarReductionModel where
  hbar : Real
  mass : Real
  amplitude : Real
  densityTimeDerivative : Real
  currentDivergence : Real
  phaseTimeDerivative : Real
  phaseGradientNormSquared : Real
  classicalPotential : Real
  quantumPotential : Real
  amplitudeLaplacian : Real

def hasNamedPolarReductionCalculation
    (model : ReducedPolarReductionModel) : Prop :=
  0 < model.hbar ∧
    0 < model.mass ∧
      model.amplitude ≠ 0 ∧
        model.phaseTimeDerivative +
            model.phaseGradientNormSquared / (2 * model.mass) +
              model.classicalPotential + model.quantumPotential = 0 ∧
          model.quantumPotential =
            -(model.hbar ^ 2 / (2 * model.mass)) *
              (model.amplitudeLaplacian / model.amplitude)

def realizesPrintedPolarReductionEquations
    (model : ReducedPolarReductionModel) : Prop :=
  0 < model.hbar ∧
    0 < model.mass ∧
      model.amplitude ≠ 0 ∧
        model.densityTimeDerivative + model.currentDivergence = 0 ∧
          model.phaseTimeDerivative +
              model.phaseGradientNormSquared / (2 * model.mass) +
                model.classicalPotential + model.quantumPotential = 0 ∧
            model.quantumPotential =
              -(model.hbar ^ 2 / (2 * model.mass)) *
                (model.amplitudeLaplacian / model.amplitude)

def wrongPolarReductionFormulaModel : ReducedPolarReductionModel where
  hbar := 1
  mass := 1
  amplitude := 1
  densityTimeDerivative := 1
  currentDivergence := 0
  phaseTimeDerivative := 0
  phaseGradientNormSquared := 0
  classicalPotential := 0
  quantumPotential := 0
  amplitudeLaplacian := 0

theorem named_polar_reduction_does_not_supply_printed_equations :
    hasNamedPolarReductionCalculation wrongPolarReductionFormulaModel ∧
      ¬realizesPrintedPolarReductionEquations
        wrongPolarReductionFormulaModel := by
  norm_num [hasNamedPolarReductionCalculation,
    realizesPrintedPolarReductionEquations, wrongPolarReductionFormulaModel]

structure ReducedBohmContinuityReadout where
  densityTimeDerivative : Real
  currentDivergence : Real
  selectedConfiguration : Nat
  actualConfigurationAt : Nat → Prop

def continuityEquationDerived
    (readout : ReducedBohmContinuityReadout) : Prop :=
  readout.densityTimeDerivative + readout.currentDivergence = 0

def actualConfigurationPostulated
    (readout : ReducedBohmContinuityReadout) : Prop :=
  readout.actualConfigurationAt readout.selectedConfiguration

def conservedDensityWithoutActualConfiguration :
    ReducedBohmContinuityReadout where
  densityTimeDerivative := 1
  currentDivergence := -1
  selectedConfiguration := 0
  actualConfigurationAt := fun configuration => configuration = 1

theorem continuity_equation_does_not_supply_an_actual_configuration :
    continuityEquationDerived conservedDensityWithoutActualConfiguration ∧
      ¬actualConfigurationPostulated
        conservedDensityWithoutActualConfiguration := by
  norm_num [continuityEquationDerived, actualConfigurationPostulated,
    conservedDensityWithoutActualConfiguration]

structure ReducedBohmDensityHistory where
  initialWaveDensity : Real
  laterWaveDensity : Real
  initialEquilibriumDensity : Real
  laterEquilibriumDensity : Real
  initialNonequilibriumDensity : Real
  laterNonequilibriumDensity : Real

def equilibriumPreserved
    (history : ReducedBohmDensityHistory) : Prop :=
  history.initialEquilibriumDensity = history.initialWaveDensity ∧
    history.laterEquilibriumDensity = history.laterWaveDensity

def arbitraryRelaxationProved
    (history : ReducedBohmDensityHistory) : Prop :=
  history.initialNonequilibriumDensity ≠ history.initialWaveDensity ∧
    history.laterNonequilibriumDensity = history.laterWaveDensity

def preservedEquilibriumWithoutRelaxation : ReducedBohmDensityHistory where
  initialWaveDensity := 1
  laterWaveDensity := 1
  initialEquilibriumDensity := 1
  laterEquilibriumDensity := 1
  initialNonequilibriumDensity := 2
  laterNonequilibriumDensity := 2

theorem equivariance_does_not_prove_relaxation_from_arbitrary_nonequilibrium :
    equilibriumPreserved preservedEquilibriumWithoutRelaxation ∧
      ¬arbitraryRelaxationProved preservedEquilibriumWithoutRelaxation := by
  norm_num [equilibriumPreserved, arbitraryRelaxationProved,
    preservedEquilibriumWithoutRelaxation]

structure ReducedBohmBranchReadout where
  firstPacketUpperBoundary : Nat
  secondPacketLowerBoundary : Nat
  actualApparatusConfiguration : Nat
  fundamentalCollapseAt : Nat → Prop

def branchPacketsSeparated
    (readout : ReducedBohmBranchReadout) : Prop :=
  readout.firstPacketUpperBoundary < readout.secondPacketLowerBoundary ∧
    readout.actualApparatusConfiguration ≤ readout.firstPacketUpperBoundary

def fundamentalCollapse
    (readout : ReducedBohmBranchReadout) : Prop :=
  readout.fundamentalCollapseAt readout.actualApparatusConfiguration

def occupiedSeparatedBranchWithoutFundamentalCollapse :
    ReducedBohmBranchReadout where
  firstPacketUpperBoundary := 3
  secondPacketLowerBoundary := 7
  actualApparatusConfiguration := 2
  fundamentalCollapseAt := fun configuration => configuration = 7

theorem effective_branch_selection_does_not_require_fundamental_collapse :
    branchPacketsSeparated
        occupiedSeparatedBranchWithoutFundamentalCollapse ∧
      ¬fundamentalCollapse
        occupiedSeparatedBranchWithoutFundamentalCollapse := by
  norm_num [branchPacketsSeparated, fundamentalCollapse,
    occupiedSeparatedBranchWithoutFundamentalCollapse]

structure ReducedBohmEPRReadout where
  distantChoice : Nat
  remoteConfigurationWithoutChoice : Nat
  remoteConfigurationWithChoice : Nat
  controllableSignalAt : Nat → Nat → Prop

def instantaneousInfluence
    (readout : ReducedBohmEPRReadout) : Prop :=
  readout.remoteConfigurationWithChoice ≠
    readout.remoteConfigurationWithoutChoice

def controllableSignal
    (readout : ReducedBohmEPRReadout) : Prop :=
  readout.controllableSignalAt
    readout.distantChoice readout.remoteConfigurationWithChoice

def instantaneousInfluenceWithoutControllableSignal :
    ReducedBohmEPRReadout where
  distantChoice := 1
  remoteConfigurationWithoutChoice := 0
  remoteConfigurationWithChoice := 1
  controllableSignalAt := fun choice remote => remote = choice + 1

theorem instantaneous_configuration_influence_does_not_itself_supply_a_signal :
    instantaneousInfluence
        instantaneousInfluenceWithoutControllableSignal ∧
      ¬controllableSignal
        instantaneousInfluenceWithoutControllableSignal := by
  norm_num [instantaneousInfluence, controllableSignal,
    instantaneousInfluenceWithoutControllableSignal]

end Countermodels

end HiddenVariableFramework

namespace GuidanceTransportCountermodels

noncomputable def endpointModel : GuidedDensityTransport.Model ℝ ℝ :=
  { StationaryGaussianOscillator.model 0 with
    evolve := fun initial later position => position + (later - initial) * (1 - (later - initial)) }

theorem excursion_history_uses_the_same_transport_map (initial time : ℝ) :
    (GuidanceFlow.Countermodels.closedExcursion initial).position time =
      endpointModel.evolve 0 time initial := by
  simp [GuidanceFlow.Countermodels.closedExcursion, endpointModel]

theorem excursion_velocity_uses_the_same_phase_guidance (initial time : ℝ) :
    (GuidanceFlow.Countermodels.closedExcursion initial).velocity time
        ((GuidanceFlow.Countermodels.closedExcursion initial).position time) 0 =
      StationaryGaussianOscillator.guidanceVelocity time
        (endpointModel.evolve 0 time initial) := by
  rw [StationaryGaussianOscillator.the_actual_guidance_velocity_vanishes]
  rfl

theorem correct_born_pushforwards_do_not_establish_guidance :
    endpointModel.NonvacuousBornEquivarianceAt 0 1 ∧
      ∀ initial, ¬(GuidanceFlow.Countermodels.closedExcursion initial).SolvesOn initial 0 1 := by
  refine ⟨?_, fun initial => (GuidanceFlow.Countermodels.correct_endpoints_do_not_establish_guidance initial).2.2⟩
  have sameMap : endpointModel.evolve 0 1 = id := by
    funext position
    simp [endpointModel]
  have transport : endpointModel.CommonTransportAt 0 1 := by
    unfold GuidedDensityTransport.Model.CommonTransportAt
    rw [sameMap]
    exact StationaryGaussianOscillator.both_actual_probability_laws_follow_the_stationary_flow 0 0 1
  exact endpointModel.an_initially_normalized_nontrivial_born_law_has_nonvacuous_equivariance
    0 1 (by norm_num) (StationaryGaussianOscillator.the_actual_wave_is_normalized 0 0)
    StationaryGaussianOscillator.the_normalized_stationary_wave_has_a_nontrivial_event
    (StationaryGaussianOscillator.the_actual_wave_is_square_integrable 1).aestronglyMeasurable
    transport ((StationaryGaussianOscillator.actual_equilibrium_requires_the_zero_density_offset 0 0).mpr rfl)

end GuidanceTransportCountermodels

end PhysicsLogic.Papers.Bohm1952
