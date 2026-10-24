import PhysicsLogic.Framework.FinitePrecisionTrajectoryPredictability
import PhysicsLogic.Paradigm.Dynamics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Miller 1964

This module parses R. H. Miller's *Irreversibility in Small Stellar
Dynamical Systems*. It separates the reversible deterministic equations from
the finite numerical experiment, the parallel-trajectory separation
calculation, the close-encounter amplification argument, the collective
inverse-square-force conclusion, the qualified macroscopic-irreversibility
interpretation, and the limitation on individual `n`-body calculations.

Miller explicitly leaves open whether the resulting quasi-random numerical
sequence yields valid ensemble averages. That open question is represented as
an unresolved proposition, not silently converted into either success or
failure.

The source-sensitive shared adapter retains the controlled parallel protocol,
same time step, roundoff-dominating perturbation, numerical checks, and
measured phase-space separation as Miller's distinct derivation.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Miller1964

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.Dynamics

universe
  uSystem uState uTime uResolution uParticleCount uForceLaw uRate uRegime

structure MillerTypes where
  System : Type uSystem
  State : Type uState
  Time : Type uTime
  Resolution : Type uResolution
  ParticleCount : Type uParticleCount
  ForceLaw : Type uForceLaw
  Rate : Type uRate
  Regime : Type uRegime

/--
ApJ p. 253, equation (2), for the logged separation of two parallel
numerical phase points. The two squared sums are already the paper's sums
over corresponding particles; no hidden Euclidean-space theorem is claimed.
-/
structure ParallelSeparationFormulaReadout where
  positionDifferenceSquareSumValue : Real
  velocityDifferenceSquareSumValue : Real
  logarithmicPhaseSpaceSeparationValue : Real

namespace ParallelSeparationFormulaReadout

def FormulaDomainAt
    (readout : ParallelSeparationFormulaReadout) : Prop :=
  0 <
    readout.positionDifferenceSquareSumValue +
      readout.velocityDifferenceSquareSumValue

/--
ApJ p. 253, equation (2):
`ln Delta = (1/2) ln (sum_i [(x_2-x_1)^2 + (v_2-v_1)^2])`.
-/
def EquationTwoLogSeparationAt
    (readout : ParallelSeparationFormulaReadout) : Prop :=
  readout.logarithmicPhaseSpaceSeparationValue =
    (1 / 2 : Real) *
      Real.log
        (readout.positionDifferenceSquareSumValue +
          readout.velocityDifferenceSquareSumValue)

def SourceFormulaAt
    (readout : ParallelSeparationFormulaReadout) : Prop :=
  readout.FormulaDomainAt ∧
    readout.EquationTwoLogSeparationAt

theorem equation_two_with_unit_squared_distance_has_zero_log_separation
    (readout : ParallelSeparationFormulaReadout)
    (equationTwo : readout.EquationTwoLogSeparationAt)
    (unitSquaredDistance :
      readout.positionDifferenceSquareSumValue +
          readout.velocityDifferenceSquareSumValue = 1) :
    readout.logarithmicPhaseSpaceSeparationValue = 0 := by
  rw [equationTwo, unitSquaredDistance]
  norm_num

namespace Countermodels

def NamedParallelSeparationCalculationAt
    (readout : ParallelSeparationFormulaReadout) : Prop :=
  readout.FormulaDomainAt

def wrongNamedParallelSeparationCalculation :
    ParallelSeparationFormulaReadout where
  positionDifferenceSquareSumValue := 1
  velocityDifferenceSquareSumValue := 0
  logarithmicPhaseSpaceSeparationValue := 1

theorem named_parallel_separation_calculation_does_not_supply_equation_two :
    NamedParallelSeparationCalculationAt
        wrongNamedParallelSeparationCalculation ∧
      ¬wrongNamedParallelSeparationCalculation.SourceFormulaAt := by
  refine ⟨?_, ?_⟩
  · norm_num [NamedParallelSeparationCalculationAt, FormulaDomainAt,
      wrongNamedParallelSeparationCalculation]
  intro source
  have equationTwo := source.2
  norm_num [wrongNamedParallelSeparationCalculation,
    EquationTwoLogSeparationAt] at equationTwo

end Countermodels

end ParallelSeparationFormulaReadout

/--
ApJ p. 251, equation (1) and its immediate e-folding-time consequence for a
binary encounter. The paper later rejects this binary estimate as the full
inverse-square many-body scaling, so this readout remains paper-local.
-/
structure EncounterAmplificationFormulaReadout where
  firstAngularErrorMeanSquareValue : Real
  secondAngularErrorMeanSquareValue : Real
  amplificationFactorValue : Real
  meanEncounterIntervalValue : Real
  eFoldingTimeValue : Real

namespace EncounterAmplificationFormulaReadout

def FormulaDomainAt
    (readout : EncounterAmplificationFormulaReadout) : Prop :=
  0 < readout.firstAngularErrorMeanSquareValue ∧
    1 < readout.amplificationFactorValue ∧
      0 < readout.meanEncounterIntervalValue

/--
ApJ p. 251, equation (1):
`<delta theta_2^2> = f <delta theta_1^2>`.
-/
def EquationOneAngularErrorAmplificationAt
    (readout : EncounterAmplificationFormulaReadout) : Prop :=
  readout.secondAngularErrorMeanSquareValue =
    readout.amplificationFactorValue *
      readout.firstAngularErrorMeanSquareValue

/--
ApJ p. 251, text following equation (1): the e-folding time is
`tau / ln f`, where `tau` is the mean time between encounters.
-/
def EFoldingTimeRelationAt
    (readout : EncounterAmplificationFormulaReadout) : Prop :=
  readout.eFoldingTimeValue =
    readout.meanEncounterIntervalValue /
      Real.log readout.amplificationFactorValue

def SourceFormulaAt
    (readout : EncounterAmplificationFormulaReadout) : Prop :=
  readout.FormulaDomainAt ∧
    readout.EquationOneAngularErrorAmplificationAt ∧
      readout.EFoldingTimeRelationAt

theorem equation_one_makes_second_mean_square_error_larger
    (readout : EncounterAmplificationFormulaReadout)
    (domain : readout.FormulaDomainAt)
    (equationOne : readout.EquationOneAngularErrorAmplificationAt) :
    readout.firstAngularErrorMeanSquareValue <
      readout.secondAngularErrorMeanSquareValue := by
  rcases domain with ⟨firstPositive, factorGreaterThanOne, _intervalPositive⟩
  have increasedProduct :
      0 <
        (readout.amplificationFactorValue - 1) *
          readout.firstAngularErrorMeanSquareValue :=
    mul_pos (sub_pos.mpr factorGreaterThanOne) firstPositive
  calc
    readout.firstAngularErrorMeanSquareValue =
        1 * readout.firstAngularErrorMeanSquareValue := by ring
    _ < readout.amplificationFactorValue *
          readout.firstAngularErrorMeanSquareValue := by nlinarith
    _ = readout.secondAngularErrorMeanSquareValue := by
      rw [← equationOne]

theorem e_folding_time_is_positive
    (readout : EncounterAmplificationFormulaReadout)
    (domain : readout.FormulaDomainAt)
    (eFolding : readout.EFoldingTimeRelationAt) :
    0 < readout.eFoldingTimeValue := by
  rcases domain with ⟨_firstPositive, factorGreaterThanOne, intervalPositive⟩
  rw [eFolding]
  exact div_pos intervalPositive (Real.log_pos factorGreaterThanOne)

namespace Countermodels

def NamedEncounterAmplificationCalculationAt
    (readout : EncounterAmplificationFormulaReadout) : Prop :=
  readout.FormulaDomainAt

def wrongNamedEncounterAmplificationCalculation :
    EncounterAmplificationFormulaReadout where
  firstAngularErrorMeanSquareValue := 1
  secondAngularErrorMeanSquareValue := 1
  amplificationFactorValue := 2
  meanEncounterIntervalValue := 1
  eFoldingTimeValue := 0

theorem named_encounter_amplification_calculation_does_not_supply_equation_one :
    NamedEncounterAmplificationCalculationAt
        wrongNamedEncounterAmplificationCalculation ∧
      ¬wrongNamedEncounterAmplificationCalculation.SourceFormulaAt := by
  refine ⟨?_, ?_⟩
  · norm_num [NamedEncounterAmplificationCalculationAt, FormulaDomainAt,
      wrongNamedEncounterAmplificationCalculation]
  intro source
  have equationOne := source.2.1
  norm_num [wrongNamedEncounterAmplificationCalculation,
    EquationOneAngularErrorAmplificationAt] at equationOne

end Countermodels

end EncounterAmplificationFormulaReadout

/-- The paper-local route producing Miller's individual-prediction limit. -/
inductive MillerFinitePrecisionTrajectoryDerivation where
  | controlledParallelNBodyPerturbationAndPhaseSpaceSeparation
deriving DecidableEq, Repr

/--
Paper-local physical vocabulary. Fields are data or proposition-valued
relations and contain no proof of the desired divergence, irreversibility, or
calculation-limitation conclusions.
-/
structure MillerFramework (T : MillerTypes) where
  selectedSystem : T.System
  referenceInitialState : T.State
  comparisonInitialState : T.State
  referenceFinalState : T.State
  comparisonFinalState : T.State
  selectedTime : T.Time
  inputResolution : T.Resolution
  predictionResolution : T.Resolution
  selectedParticleCount : T.ParticleCount
  inverseSquareForce : T.ForceLaw
  shortRangeRepulsiveForce : T.ForceLaw
  measuredSeparationRate : T.Rate
  stellarRegime : T.Regime
  positionDifferenceSquareSumValueAt : T.State → T.State → Real
  velocityDifferenceSquareSumValueAt : T.State → T.State → Real
  logarithmicPhaseSpaceSeparationValueAt : T.State → T.State → Real
  firstAngularErrorMeanSquareValueAt : T.System → Real
  secondAngularErrorMeanSquareValueAt : T.System → Real
  encounterAmplificationFactorValueAt : T.System → Real
  meanEncounterIntervalValueAt : T.System → Real
  encounterEFoldingTimeValueAt : T.System → Real
  particleCountValueAt : T.ParticleCount → Nat
  separationRateValueAt : T.Rate → Real
  meanEncounterIntervalForParticleCountValueAt : T.ParticleCount → Real
  collectiveGrowthRateValueAt : T.ParticleCount → Real
  collectiveRelaxationTimeValueAt : T.ParticleCount → Real
  selectedParallelSeparationFormulaReadout :
    ParallelSeparationFormulaReadout
  selectedEncounterAmplificationFormulaReadout :
    EncounterAmplificationFormulaReadout

  validStellarModelAt : T.System → T.Regime → Prop
  deterministicNewtonianEvolutionAt : T.System → T.Regime → Prop
  microscopicallyTimeReversibleAt : T.System → T.Regime → Prop
  equalMassNBodySystemAt :
    T.System → T.ParticleCount → T.ForceLaw → T.Regime → Prop
  initialStateAdmissibleAt : T.System → T.State → T.Regime → Prop
  finiteResolutionSpecificationAt :
    T.System → T.Resolution → T.Regime → Prop
  initialStatesCompatibleAt :
    T.State → T.State → T.Resolution → T.Regime → Prop

  parallelNumericalProtocolAt :
    T.System → T.State → T.State → T.Regime → Prop
  sameTimeStepUsedAt : T.System → T.Regime → Prop
  perturbationDominatesRoundoffAt :
    T.State → T.State → T.Regime → Prop
  firstIntegralsControlledAt : T.System → T.Regime → Prop
  reducedTimeStepReproducesTrackAt : T.System → T.Regime → Prop

  trajectoryAt :
    T.System → T.State → T.Time → T.State → T.Regime → Prop
  statesSeparatedBeyondAt :
    T.State → T.State → T.Resolution → T.Regime → Prop
  exponentialSeparationAt :
    T.System → T.State → T.State → T.Time → T.Regime → Prop
  separationRateMeasuredAt :
    T.System → T.Rate → T.Regime → Prop

  closeEncounterAmplificationAt : T.System → T.Regime → Prop
  binaryEncounterEstimateAt : T.System → T.Rate → T.Regime → Prop
  reportedParticleCountSampleAt : T.ParticleCount → T.Regime → Prop
  binaryCollisionScalingAt :
    T.System → T.ParticleCount → T.Rate → T.Regime → Prop
  shortRangeCollectiveScalingAt :
    T.System → T.ForceLaw → T.Regime → Prop

  pointPredictionReliableAt :
    T.System → T.State → T.Time →
      T.Resolution → T.Resolution → T.Regime → Prop
  macroscopicIrreversibilityInterpretedAt :
    T.System → T.Regime → Prop
  ensembleAverageValidityEstablishedAt :
    T.System → T.Regime → Prop

namespace MillerFramework

variable {T : MillerTypes}

/-- The complete finite particle-count survey reported on ApJ p. 255. -/
def reportedCollectiveParticleCounts : List Nat :=
  [4, 8, 12, 16, 24, 32]

/--
One actual inverse-square sample has a positive encounter interval, measured
log-separation growth rate, reciprocal relaxation time, and the reported
dimensionless range `0.2 <= tau * growthRate / n <= 0.3`.
-/
def CollectiveRateSampleAt
    (framework : MillerFramework T)
    (particleCount : T.ParticleCount) (regime : T.Regime) : Prop :=
  framework.reportedParticleCountSampleAt particleCount regime ∧
    framework.particleCountValueAt particleCount ∈
        reportedCollectiveParticleCounts ∧
      0 < framework.particleCountValueAt particleCount ∧
        0 < framework.meanEncounterIntervalForParticleCountValueAt
            particleCount ∧
          0 < framework.collectiveGrowthRateValueAt particleCount ∧
            0 < framework.collectiveRelaxationTimeValueAt particleCount ∧
              framework.collectiveGrowthRateValueAt particleCount *
                  framework.collectiveRelaxationTimeValueAt particleCount =
                1 ∧
                (1 / 5 : Real) ≤
                    framework.meanEncounterIntervalForParticleCountValueAt
                        particleCount *
                      framework.collectiveGrowthRateValueAt particleCount /
                        (framework.particleCountValueAt particleCount : Real) ∧
                  framework.meanEncounterIntervalForParticleCountValueAt
                        particleCount *
                      framework.collectiveGrowthRateValueAt particleCount /
                        (framework.particleCountValueAt particleCount : Real) ≤
                    (3 / 10 : Real)

/--
Miller's collective result covers all six reported finite samples and links
the selected rate and encounter time to that same measured family. It does
not extrapolate the rate law to untested particle counts.
-/
def collectiveInverseSquareScalingAt
    (framework : MillerFramework T)
    (system : T.System) (particleCount : T.ParticleCount)
    (rate : T.Rate) (regime : T.Regime) : Prop :=
  system = framework.selectedSystem ∧
    regime = framework.stellarRegime ∧
      framework.CollectiveRateSampleAt particleCount regime ∧
        framework.separationRateValueAt rate =
            framework.collectiveGrowthRateValueAt particleCount ∧
          framework.meanEncounterIntervalValueAt system =
              framework.meanEncounterIntervalForParticleCountValueAt
                particleCount ∧
            (∀ countValue ∈ reportedCollectiveParticleCounts,
              ∃ sampledCount,
                framework.particleCountValueAt sampledCount = countValue ∧
                  framework.CollectiveRateSampleAt sampledCount regime) ∧
              ∀ sampledCount,
                framework.reportedParticleCountSampleAt sampledCount regime →
                  framework.CollectiveRateSampleAt sampledCount regime

/-- The measured 0.2-0.3 band gives bounds, not an exact `4 tau / n` law. -/
theorem collective_rate_sample_has_source_relaxation_bounds
    (framework : MillerFramework T)
    (particleCount : T.ParticleCount)
    (regime : T.Regime)
    (sample : framework.CollectiveRateSampleAt particleCount regime) :
    (10 / 3 : Real) *
          framework.meanEncounterIntervalForParticleCountValueAt
            particleCount /
            (framework.particleCountValueAt particleCount : Real) ≤
        framework.collectiveRelaxationTimeValueAt particleCount ∧
      framework.collectiveRelaxationTimeValueAt particleCount ≤
        5 * framework.meanEncounterIntervalForParticleCountValueAt
              particleCount /
            (framework.particleCountValueAt particleCount : Real) := by
  obtain ⟨_, _, positiveCount, _, _, positiveRelaxation,
    inverseRate, lowerRate, upperRate⟩ := sample
  have positiveRealCount :
      0 < (framework.particleCountValueAt particleCount : Real) := by
    exact_mod_cast positiveCount
  have lowerScaled := (le_div_iff₀ positiveRealCount).mp lowerRate
  have upperScaled := (div_le_iff₀ positiveRealCount).mp upperRate
  have lowerTimesRelaxation :=
    mul_le_mul_of_nonneg_right lowerScaled (le_of_lt positiveRelaxation)
  have upperTimesRelaxation :=
    mul_le_mul_of_nonneg_right upperScaled (le_of_lt positiveRelaxation)
  have inverseProduct :
      framework.meanEncounterIntervalForParticleCountValueAt particleCount *
            framework.collectiveGrowthRateValueAt particleCount *
          framework.collectiveRelaxationTimeValueAt particleCount =
        framework.meanEncounterIntervalForParticleCountValueAt
          particleCount := by
    calc
      _ = framework.meanEncounterIntervalForParticleCountValueAt
            particleCount *
          (framework.collectiveGrowthRateValueAt particleCount *
            framework.collectiveRelaxationTimeValueAt particleCount) := by
        ring
      _ = _ := by rw [inverseRate]; ring
  rw [inverseProduct] at lowerTimesRelaxation upperTimesRelaxation
  constructor
  · apply (div_le_iff₀ positiveRealCount).2
    nlinarith [upperTimesRelaxation]
  · apply (le_div_iff₀ positiveRealCount).2
    nlinarith [lowerTimesRelaxation]

/-- The selected physical stellar trajectory relation. -/
def stellarDynamics (framework : MillerFramework T) :
    Dynamics T.State T.Time where
  evolves := fun time initial final =>
    framework.trajectoryAt framework.selectedSystem initial time final
      framework.stellarRegime

/--
Miller's noncrossing physical trajectories are represented as forward
uniqueness at the selected reference state and time. This remains an explicit
physics/mathematics bridge from the paper-local deterministic classification,
not a global well-posedness claim over every state in the carrier type.

Primary-source anchor: pp. 250-251, where the physical phase-space
trajectories are said not to cross.
-/
def StellarDynamicsDeterminismRealization
    (framework : MillerFramework T) : Prop :=
  framework.deterministicNewtonianEvolutionAt
      framework.selectedSystem framework.stellarRegime ->
    framework.stellarDynamics.ForwardDeterministicAt
      framework.selectedTime framework.referenceInitialState

def ParallelExperimentSetup
    (framework : MillerFramework T) : Prop :=
  framework.validStellarModelAt
      framework.selectedSystem framework.stellarRegime ∧
    framework.deterministicNewtonianEvolutionAt
        framework.selectedSystem framework.stellarRegime ∧
      framework.microscopicallyTimeReversibleAt
          framework.selectedSystem framework.stellarRegime ∧
        framework.equalMassNBodySystemAt
            framework.selectedSystem framework.selectedParticleCount
              framework.inverseSquareForce framework.stellarRegime ∧
          framework.initialStateAdmissibleAt
              framework.selectedSystem framework.referenceInitialState
                framework.stellarRegime ∧
            framework.initialStateAdmissibleAt
                framework.selectedSystem framework.comparisonInitialState
                  framework.stellarRegime ∧
              framework.finiteResolutionSpecificationAt
                  framework.selectedSystem framework.inputResolution
                    framework.stellarRegime ∧
                framework.initialStatesCompatibleAt
                    framework.referenceInitialState
                      framework.comparisonInitialState
                        framework.inputResolution framework.stellarRegime ∧
                  framework.parallelNumericalProtocolAt
                      framework.selectedSystem
                        framework.referenceInitialState
                          framework.comparisonInitialState
                            framework.stellarRegime ∧
                    framework.sameTimeStepUsedAt
                        framework.selectedSystem framework.stellarRegime ∧
                      framework.perturbationDominatesRoundoffAt
                          framework.referenceInitialState
                            framework.comparisonInitialState
                              framework.stellarRegime

/--
ApJ p. 253, equation (2), tied to the same selected pair of final states
used by the parallel-separation route.
-/
def ParallelSeparationSourceFormulaAt
    (framework : MillerFramework T) : Prop :=
  framework.selectedParallelSeparationFormulaReadout.positionDifferenceSquareSumValue =
      framework.positionDifferenceSquareSumValueAt
        framework.referenceFinalState framework.comparisonFinalState ∧
    framework.selectedParallelSeparationFormulaReadout.velocityDifferenceSquareSumValue =
        framework.velocityDifferenceSquareSumValueAt
          framework.referenceFinalState framework.comparisonFinalState ∧
      framework.selectedParallelSeparationFormulaReadout.logarithmicPhaseSpaceSeparationValue =
          framework.logarithmicPhaseSpaceSeparationValueAt
            framework.referenceFinalState framework.comparisonFinalState ∧
        framework.selectedParallelSeparationFormulaReadout.SourceFormulaAt

/--
The paper's parallel calculation retains the first-integral and reduced-step
checks together with the selected-time trajectories, separation beyond the
requested resolution, exponential growth, and measured rate.
-/
def ParallelSeparationCalculation
    (framework : MillerFramework T) : Prop :=
  framework.ParallelExperimentSetup →
    framework.ParallelSeparationSourceFormulaAt ∧
      framework.firstIntegralsControlledAt
          framework.selectedSystem framework.stellarRegime ∧
        framework.reducedTimeStepReproducesTrackAt
            framework.selectedSystem framework.stellarRegime ∧
          framework.trajectoryAt
              framework.selectedSystem framework.referenceInitialState
                framework.selectedTime framework.referenceFinalState
                  framework.stellarRegime ∧
            framework.trajectoryAt
                framework.selectedSystem framework.comparisonInitialState
                  framework.selectedTime framework.comparisonFinalState
                    framework.stellarRegime ∧
              framework.statesSeparatedBeyondAt
                  framework.referenceFinalState framework.comparisonFinalState
                    framework.predictionResolution framework.stellarRegime ∧
                framework.exponentialSeparationAt
                    framework.selectedSystem framework.referenceInitialState
                      framework.comparisonInitialState framework.selectedTime
                        framework.stellarRegime ∧
                  framework.separationRateMeasuredAt
                      framework.selectedSystem framework.measuredSeparationRate
                        framework.stellarRegime

def EstablishedParallelTrajectoryDivergence
    (framework : MillerFramework T) : Prop :=
  framework.ParallelExperimentSetup ∧
    framework.firstIntegralsControlledAt
        framework.selectedSystem framework.stellarRegime ∧
      framework.reducedTimeStepReproducesTrackAt
          framework.selectedSystem framework.stellarRegime ∧
        framework.trajectoryAt
            framework.selectedSystem framework.referenceInitialState
              framework.selectedTime framework.referenceFinalState
                framework.stellarRegime ∧
          framework.trajectoryAt
              framework.selectedSystem framework.comparisonInitialState
                framework.selectedTime framework.comparisonFinalState
                  framework.stellarRegime ∧
            framework.statesSeparatedBeyondAt
                framework.referenceFinalState framework.comparisonFinalState
                  framework.predictionResolution framework.stellarRegime ∧
              framework.exponentialSeparationAt
                  framework.selectedSystem framework.referenceInitialState
                    framework.comparisonInitialState framework.selectedTime
                      framework.stellarRegime ∧
                framework.separationRateMeasuredAt
                    framework.selectedSystem framework.measuredSeparationRate
                      framework.stellarRegime ∧
                  framework.ParallelSeparationSourceFormulaAt

theorem parallel_calculation_establishes_trajectory_divergence
    (framework : MillerFramework T)
    (setup : framework.ParallelExperimentSetup)
    (calculation : framework.ParallelSeparationCalculation) :
    framework.EstablishedParallelTrajectoryDivergence := by
  rcases calculation setup with
    ⟨formula, integrals, reducedStep, referenceTrajectory,
      comparisonTrajectory, separated, exponential, rate⟩
  exact
    ⟨setup, integrals, reducedStep, referenceTrajectory,
      comparisonTrajectory, separated, exponential, rate, formula⟩

theorem parallel_separation_calculation_retains_equation_two_source_formula
    (framework : MillerFramework T)
    (setup : framework.ParallelExperimentSetup)
    (calculation : framework.ParallelSeparationCalculation) :
    framework.ParallelSeparationSourceFormulaAt :=
  (calculation setup).1

theorem parallel_divergence_retains_equation_two_source_formula
    (framework : MillerFramework T)
    (divergence : framework.EstablishedParallelTrajectoryDivergence) :
    framework.ParallelSeparationSourceFormulaAt := by
  rcases divergence with
    ⟨_setup, _integrals, _reducedStep, _referenceTrajectory,
      _comparisonTrajectory, _separated, _exponential, _rate, formula⟩
  exact formula

/--
Miller's encounter analysis gives an amplification factor and a binary
estimate, but the measured particle-number dependence is stronger than the
binary-collision scaling.
-/
def EncounterAmplificationSourceFormulaAt
    (framework : MillerFramework T) : Prop :=
  framework.selectedEncounterAmplificationFormulaReadout.firstAngularErrorMeanSquareValue =
      framework.firstAngularErrorMeanSquareValueAt framework.selectedSystem ∧
    framework.selectedEncounterAmplificationFormulaReadout.secondAngularErrorMeanSquareValue =
        framework.secondAngularErrorMeanSquareValueAt framework.selectedSystem ∧
      framework.selectedEncounterAmplificationFormulaReadout.amplificationFactorValue =
          framework.encounterAmplificationFactorValueAt framework.selectedSystem ∧
        framework.selectedEncounterAmplificationFormulaReadout.meanEncounterIntervalValue =
            framework.meanEncounterIntervalValueAt framework.selectedSystem ∧
          framework.selectedEncounterAmplificationFormulaReadout.eFoldingTimeValue =
              framework.encounterEFoldingTimeValueAt framework.selectedSystem ∧
            framework.selectedEncounterAmplificationFormulaReadout.SourceFormulaAt

def EncounterAmplificationCalculation
    (framework : MillerFramework T) : Prop :=
  framework.EstablishedParallelTrajectoryDivergence →
    framework.EncounterAmplificationSourceFormulaAt ∧
      framework.closeEncounterAmplificationAt
          framework.selectedSystem framework.stellarRegime ∧
        framework.binaryEncounterEstimateAt
          framework.selectedSystem framework.measuredSeparationRate
            framework.stellarRegime

def CollectiveScalingCalculation
    (framework : MillerFramework T) : Prop :=
  framework.EstablishedParallelTrajectoryDivergence →
    framework.closeEncounterAmplificationAt
        framework.selectedSystem framework.stellarRegime →
      framework.collectiveInverseSquareScalingAt
          framework.selectedSystem framework.selectedParticleCount
            framework.measuredSeparationRate framework.stellarRegime ∧
        ¬framework.binaryCollisionScalingAt
          framework.selectedSystem framework.selectedParticleCount
            framework.measuredSeparationRate framework.stellarRegime

def ShortRangeForceComparisonCalculation
    (framework : MillerFramework T) : Prop :=
  framework.EstablishedParallelTrajectoryDivergence →
    ¬framework.shortRangeCollectiveScalingAt
      framework.selectedSystem framework.shortRangeRepulsiveForce
        framework.stellarRegime

def EstablishedCollectiveInverseSquareDivergence
    (framework : MillerFramework T) : Prop :=
  framework.EstablishedParallelTrajectoryDivergence ∧
    framework.closeEncounterAmplificationAt
        framework.selectedSystem framework.stellarRegime ∧
      framework.binaryEncounterEstimateAt
          framework.selectedSystem framework.measuredSeparationRate
            framework.stellarRegime ∧
        framework.collectiveInverseSquareScalingAt
            framework.selectedSystem framework.selectedParticleCount
              framework.measuredSeparationRate framework.stellarRegime ∧
          ¬framework.binaryCollisionScalingAt
            framework.selectedSystem framework.selectedParticleCount
              framework.measuredSeparationRate framework.stellarRegime ∧
            ¬framework.shortRangeCollectiveScalingAt
              framework.selectedSystem framework.shortRangeRepulsiveForce
                framework.stellarRegime ∧
              framework.EncounterAmplificationSourceFormulaAt

theorem encounter_and_force_law_calculations_establish_collective_effect
    (framework : MillerFramework T)
    (divergence : framework.EstablishedParallelTrajectoryDivergence)
    (encounters : framework.EncounterAmplificationCalculation)
    (collective : framework.CollectiveScalingCalculation)
    (comparison : framework.ShortRangeForceComparisonCalculation) :
    framework.EstablishedCollectiveInverseSquareDivergence := by
  have encounterResult := encounters divergence
  have collectiveResult := collective divergence encounterResult.2.1
  exact
    ⟨divergence, encounterResult.2.1, encounterResult.2.2,
      collectiveResult.1, collectiveResult.2, comparison divergence,
      encounterResult.1⟩

/-- The established physical conclusion contains all six original samples. -/
theorem collective_divergence_retains_all_reported_particle_counts
    (framework : MillerFramework T)
    (collective : framework.EstablishedCollectiveInverseSquareDivergence) :
    ∀ countValue ∈ reportedCollectiveParticleCounts,
      ∃ sampledCount,
        framework.particleCountValueAt sampledCount = countValue ∧
          framework.CollectiveRateSampleAt sampledCount
            framework.stellarRegime :=
  collective.2.2.2.1.2.2.2.2.2.1

/-- The selected p. 255 result is an actual 0.2-0.3 measured rate band. -/
theorem collective_divergence_retains_reported_dimensionless_rate_band
    (framework : MillerFramework T)
    (collective : framework.EstablishedCollectiveInverseSquareDivergence) :
    (1 / 5 : Real) ≤
        framework.meanEncounterIntervalValueAt framework.selectedSystem *
          framework.separationRateValueAt framework.measuredSeparationRate /
            (framework.particleCountValueAt
              framework.selectedParticleCount : Real) ∧
      framework.meanEncounterIntervalValueAt framework.selectedSystem *
          framework.separationRateValueAt framework.measuredSeparationRate /
            (framework.particleCountValueAt
              framework.selectedParticleCount : Real) ≤
        (3 / 10 : Real) := by
  obtain ⟨_, _, sample, rateValue, intervalValue, _, _⟩ :=
    collective.2.2.2.1
  obtain ⟨_, _, _, _, _, _, _, lowerRate, upperRate⟩ := sample
  rw [intervalValue, rateValue]
  exact ⟨lowerRate, upperRate⟩

/-- The selected relaxation time is short, positive, and only approximately
four encounter intervals divided by the particle count. -/
theorem collective_divergence_retains_bounded_relaxation_time
    (framework : MillerFramework T)
    (collective : framework.EstablishedCollectiveInverseSquareDivergence) :
    0 < framework.collectiveRelaxationTimeValueAt
          framework.selectedParticleCount ∧
      (10 / 3 : Real) *
            framework.meanEncounterIntervalForParticleCountValueAt
              framework.selectedParticleCount /
              (framework.particleCountValueAt
                framework.selectedParticleCount : Real) ≤
          framework.collectiveRelaxationTimeValueAt
            framework.selectedParticleCount ∧
        framework.collectiveRelaxationTimeValueAt
            framework.selectedParticleCount ≤
          5 * framework.meanEncounterIntervalForParticleCountValueAt
                framework.selectedParticleCount /
              (framework.particleCountValueAt
                framework.selectedParticleCount : Real) := by
  have sample := collective.2.2.2.1.2.2.1
  exact ⟨sample.2.2.2.2.2.1,
    framework.collective_rate_sample_has_source_relaxation_bounds
      framework.selectedParticleCount framework.stellarRegime sample⟩

theorem encounter_calculation_retains_equation_one_source_formula
    (framework : MillerFramework T)
    (divergence : framework.EstablishedParallelTrajectoryDivergence)
    (calculation : framework.EncounterAmplificationCalculation) :
    framework.EncounterAmplificationSourceFormulaAt :=
  (calculation divergence).1

theorem collective_divergence_retains_equation_one_source_formula
    (framework : MillerFramework T)
    (collective : framework.EstablishedCollectiveInverseSquareDivergence) :
    framework.EncounterAmplificationSourceFormulaAt := by
  rcases collective with
    ⟨_divergence, _encounter, _binary, _collective, _notBinary,
      _notShortRange, formula⟩
  exact formula

/--
The irreversibility statement is an interpretation of the calculated
trajectory divergence, not a denial of microscopic time reversibility.
-/
def IrreversibilityInterpretationBridge
    (framework : MillerFramework T) : Prop :=
  framework.EstablishedCollectiveInverseSquareDivergence →
    framework.macroscopicIrreversibilityInterpretedAt
      framework.selectedSystem framework.stellarRegime

def EstablishedQualifiedIrreversibility
    (framework : MillerFramework T) : Prop :=
  framework.EstablishedCollectiveInverseSquareDivergence ∧
    framework.microscopicallyTimeReversibleAt
        framework.selectedSystem framework.stellarRegime ∧
      framework.macroscopicIrreversibilityInterpretedAt
        framework.selectedSystem framework.stellarRegime

theorem collective_divergence_supports_qualified_irreversibility
    (framework : MillerFramework T)
    (collective :
      framework.EstablishedCollectiveInverseSquareDivergence)
    (bridge : framework.IrreversibilityInterpretationBridge) :
    framework.EstablishedQualifiedIrreversibility :=
  ⟨collective, collective.1.1.2.2.1, bridge collective⟩

/--
This is the paper-local interpretation bridge from the selected divergence
to failure of the corresponding individual point prediction.
-/
def PointPredictionReliabilityBridge
    (framework : MillerFramework T) : Prop :=
  framework.ParallelExperimentSetup →
    framework.pointPredictionReliableAt
        framework.selectedSystem framework.referenceInitialState
          framework.selectedTime framework.inputResolution
            framework.predictionResolution framework.stellarRegime →
      ¬(∃ referenceFinal comparisonFinal,
        framework.trajectoryAt
            framework.selectedSystem framework.referenceInitialState
              framework.selectedTime referenceFinal
                framework.stellarRegime ∧
          framework.trajectoryAt
              framework.selectedSystem framework.comparisonInitialState
                framework.selectedTime comparisonFinal
                  framework.stellarRegime ∧
            framework.statesSeparatedBeyondAt
              referenceFinal comparisonFinal
                framework.predictionResolution framework.stellarRegime)

def IndividualPredictionLimitation
    (framework : MillerFramework T) : Prop :=
  ¬framework.pointPredictionReliableAt
    framework.selectedSystem framework.referenceInitialState
      framework.selectedTime framework.inputResolution
        framework.predictionResolution framework.stellarRegime

theorem divergence_and_reliability_bridge_limit_individual_prediction
    (framework : MillerFramework T)
    (divergence : framework.EstablishedParallelTrajectoryDivergence)
    (bridge : framework.PointPredictionReliabilityBridge) :
    framework.IndividualPredictionLimitation := by
  intro reliable
  apply bridge divergence.1 reliable
  exact
    ⟨framework.referenceFinalState, framework.comparisonFinalState,
      divergence.2.2.2.1, divergence.2.2.2.2.1,
      divergence.2.2.2.2.2.1⟩

/--
Miller says it is not clear whether the numerical sequence samples the
physically relevant constrained phase space in the right way.
-/
def EnsembleAverageValidityUnresolved
    (framework : MillerFramework T) : Prop :=
  ¬framework.ensembleAverageValidityEstablishedAt
    framework.selectedSystem framework.stellarRegime

def EstablishedCalculationScope
    (framework : MillerFramework T) : Prop :=
  framework.IndividualPredictionLimitation ∧
    framework.EnsembleAverageValidityUnresolved

theorem pointwise_limitation_leaves_ensemble_validity_open
    (framework : MillerFramework T)
    (limitation : framework.IndividualPredictionLimitation)
    (unresolved : framework.EnsembleAverageValidityUnresolved) :
    framework.EstablishedCalculationScope :=
  ⟨limitation, unresolved⟩

def toSharedTrajectoryContext
    (framework : MillerFramework T) :
    FinitePrecisionTrajectoryContext
      T.System T.State T.Time T.Resolution T.Regime where
  selectedSystem := framework.selectedSystem
  selectedReferenceInitialState := framework.referenceInitialState
  selectedComparisonInitialState := framework.comparisonInitialState
  selectedTime := framework.selectedTime
  selectedInputResolution := framework.inputResolution
  selectedPredictionResolution := framework.predictionResolution
  selectedRegime := framework.stellarRegime
  validity :=
    { validAt := framework.validStellarModelAt }
  deterministicEvolutionAt :=
    framework.deterministicNewtonianEvolutionAt
  admissibleInitialStateAt :=
    framework.initialStateAdmissibleAt
  finiteResolutionSpecificationAt :=
    framework.finiteResolutionSpecificationAt
  initialStatesCompatibleAt :=
    framework.initialStatesCompatibleAt
  trajectoryAt := framework.trajectoryAt
  statesSeparatedBeyondAt := framework.statesSeparatedBeyondAt
  pointPredictionReliableAt := framework.pointPredictionReliableAt

def selectedFinitePrecisionTrajectoryModel
    (framework : MillerFramework T) :
    FinitePrecisionTrajectoryModel
      T.System T.State T.Time T.Resolution T.Regime :=
  framework.toSharedTrajectoryContext.selectedModel

theorem selected_finite_precision_trajectory_model_retains_paper_semantics
    (framework : MillerFramework T) :
    framework.toSharedTrajectoryContext
      |>.SelectedFinitePrecisionTrajectorySemanticsAt
        framework.selectedFinitePrecisionTrajectoryModel :=
  rfl

theorem stellar_determinism_realizes_shared_trajectory_determinism
    (framework : MillerFramework T)
    (determinism : framework.StellarDynamicsDeterminismRealization) :
    framework.toSharedTrajectoryContext
      |>.TrajectoryDeterminismRealizationAt
        framework.selectedFinitePrecisionTrajectoryModel :=
  determinism

theorem parallel_setup_realizes_shared_nearby_initial_setup
    (framework : MillerFramework T)
    (setup : framework.ParallelExperimentSetup) :
    framework.toSharedTrajectoryContext
      |>.NearbyInitialTrajectorySetupAt
        framework.selectedFinitePrecisionTrajectoryModel :=
  ⟨setup.1, setup.2.1, setup.2.2.2.2.1,
    setup.2.2.2.2.2.1, setup.2.2.2.2.2.2.1,
    setup.2.2.2.2.2.2.2.1⟩

theorem parallel_setup_and_determinism_realize_shared_selected_setup
    (framework : MillerFramework T)
    (setup : framework.ParallelExperimentSetup)
    (determinism : framework.StellarDynamicsDeterminismRealization) :
    framework.toSharedTrajectoryContext
      |>.SelectedFinitePrecisionTrajectorySetupAt
        framework.selectedFinitePrecisionTrajectoryModel :=
  ⟨framework.selected_finite_precision_trajectory_model_retains_paper_semantics,
    framework.parallel_setup_realizes_shared_nearby_initial_setup setup,
    framework.stellar_determinism_realizes_shared_trajectory_determinism
      determinism⟩

/--
The shared setup retains the validity, deterministic classification,
admissible initial states, finite input resolution, and nearby-state fact.
Replaying those facts into Miller's stronger parallel-experiment setup keeps
the numerical protocol, time-step, roundoff, reversibility, and force-law
premises paper-local while preventing a cached setup from discharging the
shared calculation and reliability stages.
-/
theorem shared_nearby_setup_replays_parallel_experiment_setup
    (framework : MillerFramework T)
    (paperSetup : framework.ParallelExperimentSetup)
    (sharedSetup :
      framework.toSharedTrajectoryContext
        |>.NearbyInitialTrajectorySetupAt
          framework.selectedFinitePrecisionTrajectoryModel) :
    framework.ParallelExperimentSetup := by
  rcases sharedSetup with
    ⟨valid, deterministic, referenceAdmissible, comparisonAdmissible,
      finiteResolution, compatible⟩
  rcases paperSetup with
    ⟨_cachedValid, _cachedDeterministic, reversible, equalMass,
      _cachedReferenceAdmissible, _cachedComparisonAdmissible,
      _cachedFiniteResolution, _cachedCompatible, protocol, sameTimeStep,
      perturbationDominatesRoundoff⟩
  exact
    ⟨valid, deterministic, reversible, equalMass, referenceAdmissible,
      comparisonAdmissible, finiteResolution, compatible, protocol,
      sameTimeStep, perturbationDominatesRoundoff⟩

theorem parallel_calculation_realizes_shared_divergence_calculation
    (framework : MillerFramework T)
    (setup : framework.ParallelExperimentSetup)
    (calculation : framework.ParallelSeparationCalculation) :
    framework.toSharedTrajectoryContext
      |>.TrajectoryDivergenceCalculationAt
        framework.selectedFinitePrecisionTrajectoryModel := by
  intro sharedSetup
  have localSetup :=
    framework.shared_nearby_setup_replays_parallel_experiment_setup
      setup sharedSetup
  have result := calculation localSetup
  exact
    ⟨framework.referenceFinalState, framework.comparisonFinalState,
      result.2.2.2.1, result.2.2.2.2.1,
      result.2.2.2.2.2.1⟩

/--
The shared reliability bridge rebuilds the full Miller setup from the
supplied shared trajectory facts plus the paper-local numerical controls.
-/
theorem point_prediction_bridge_realizes_shared_reliability_exclusion
    (framework : MillerFramework T)
    (setup : framework.ParallelExperimentSetup)
    (bridge : framework.PointPredictionReliabilityBridge) :
    framework.toSharedTrajectoryContext
      |>.ReliablePointPredictionExcludesDivergenceAt
        framework.selectedFinitePrecisionTrajectoryModel := by
  intro sharedSetup reliable divergence
  have localSetup :=
    framework.shared_nearby_setup_replays_parallel_experiment_setup
      setup sharedSetup
  exact bridge localSetup reliable divergence

theorem paper_inputs_make_shared_predictability_route_applicable
    (framework : MillerFramework T)
    (setup : framework.ParallelExperimentSetup)
    (determinism : framework.StellarDynamicsDeterminismRealization)
    (calculation : framework.ParallelSeparationCalculation)
    (bridge : framework.PointPredictionReliabilityBridge) :
    framework.toSharedTrajectoryContext
      |>.FinitePrecisionPredictabilityRouteApplicableAt
        framework.selectedFinitePrecisionTrajectoryModel :=
  framework.toSharedTrajectoryContext
    |>.setup_calculation_and_bridge_make_route_applicable
      framework.selected_finite_precision_trajectory_model_retains_paper_semantics
      (framework.parallel_setup_realizes_shared_nearby_initial_setup setup)
      (framework
        |>.stellar_determinism_realizes_shared_trajectory_determinism
          determinism)
      (framework
        |>.parallel_calculation_realizes_shared_divergence_calculation
          setup calculation)
      (framework
        |>.point_prediction_bridge_realizes_shared_reliability_exclusion
          setup bridge)

/-- The raw Miller route retained by the source-sensitive explanation. -/
def millerFinitePrecisionTrajectoryDerivationObtains
    (framework : MillerFramework T) :
    MillerFinitePrecisionTrajectoryDerivation -> Prop
  | .controlledParallelNBodyPerturbationAndPhaseSpaceSeparation =>
      framework.ParallelExperimentSetup ∧
        framework.StellarDynamicsDeterminismRealization ∧
          framework.ParallelSeparationCalculation ∧
            framework.PointPredictionReliabilityBridge

/--
Miller's controlled paired-run argument on pp. 253-256 directly realizes the
structural explanation of deterministic individual-prediction failure.
-/
theorem miller_parallel_experiment_realizes_structural_prediction_failure_explanation
    (framework : MillerFramework T)
    (setup : framework.ParallelExperimentSetup)
    (determinism : framework.StellarDynamicsDeterminismRealization)
    (calculation : framework.ParallelSeparationCalculation)
    (bridge : framework.PointPredictionReliabilityBridge) :
    framework.selectedFinitePrecisionTrajectoryModel
      |>.DirectStructuralFinitePrecisionPredictionFailureExplanationAt :=
  framework.toSharedTrajectoryContext
    |>.applicable_route_realizes_structural_finite_precision_prediction_failure
      (framework.paper_inputs_make_shared_predictability_route_applicable
        setup determinism calculation bridge)

/-!
Miller's same-step parallel-run experiment retains its physical setup,
roundoff-dominating perturbation, controlled calculations, and measured
phase-space separation in the source-sensitive explanation.
-/
theorem miller_parallel_experiment_realizes_source_structural_prediction_failure
    (framework : MillerFramework T)
    (setup : framework.ParallelExperimentSetup)
    (determinism : framework.StellarDynamicsDeterminismRealization)
    (calculation : framework.ParallelSeparationCalculation)
    (bridge : framework.PointPredictionReliabilityBridge) :
    framework.selectedFinitePrecisionTrajectoryModel
      |>.DirectSourceStructuralFinitePrecisionPredictionFailureExplanationAt
        .controlledParallelNBodyPerturbationAndPhaseSpaceSeparation
          framework.millerFinitePrecisionTrajectoryDerivationObtains := by
  have sourceRealized :
      framework.millerFinitePrecisionTrajectoryDerivationObtains
        .controlledParallelNBodyPerturbationAndPhaseSpaceSeparation :=
    ⟨setup, determinism, calculation, bridge⟩
  have applicable :=
    framework.paper_inputs_make_shared_predictability_route_applicable
      setup determinism calculation bridge
  exact
    framework.selectedFinitePrecisionTrajectoryModel
      |>.source_derivation_and_technical_route_realize_source_structural_prediction_failure
        .controlledParallelNBodyPerturbationAndPhaseSpaceSeparation
          framework.millerFinitePrecisionTrajectoryDerivationObtains
            sourceRealized applicable.2

theorem miller_parallel_experiment_realizes_shared_predictability_limit
    (framework : MillerFramework T)
    (setup : framework.ParallelExperimentSetup)
    (determinism : framework.StellarDynamicsDeterminismRealization)
    (calculation : framework.ParallelSeparationCalculation)
    (bridge : framework.PointPredictionReliabilityBridge) :
    framework.toSharedTrajectoryContext
      |>.EstablishedFinitePrecisionPredictabilityLimitAt
        framework.selectedFinitePrecisionTrajectoryModel := by
  have sharedSetup :=
    framework.parallel_setup_realizes_shared_nearby_initial_setup setup
  have divergence :=
    framework.parallel_calculation_realizes_shared_divergence_calculation
      setup calculation sharedSetup
  have forwardDeterministic :=
    framework.stellar_determinism_realizes_shared_trajectory_determinism
      determinism sharedSetup.2.1
  have referenceExistence :
      framework.selectedFinitePrecisionTrajectoryModel
        |>.SelectedTrajectoryDynamics
        |>.HasForwardEvolutionAt
          framework.selectedFinitePrecisionTrajectoryModel.selectedTime
            framework.selectedFinitePrecisionTrajectoryModel.referenceInitialState := by
    rcases divergence with
      ⟨referenceFinal, comparisonFinal, referenceTrajectory,
        comparisonTrajectory, separated⟩
    exact ⟨referenceFinal, referenceTrajectory⟩
  have uniqueReference :
      framework.selectedFinitePrecisionTrajectoryModel
        |>.UniqueReferenceEvolution :=
    forward_existence_and_determinism_at_establish_unique_evolution_at
      framework.selectedFinitePrecisionTrajectoryModel.SelectedTrajectoryDynamics
      framework.selectedFinitePrecisionTrajectoryModel.selectedTime
      framework.selectedFinitePrecisionTrajectoryModel.referenceInitialState
      referenceExistence forwardDeterministic
  have unreliable :
      ¬framework.selectedFinitePrecisionTrajectoryModel.pointPredictionReliableAt
        framework.selectedFinitePrecisionTrajectoryModel.system
        framework.selectedFinitePrecisionTrajectoryModel.referenceInitialState
        framework.selectedFinitePrecisionTrajectoryModel.selectedTime
        framework.selectedFinitePrecisionTrajectoryModel.inputResolution
        framework.selectedFinitePrecisionTrajectoryModel.predictionResolution
        framework.selectedFinitePrecisionTrajectoryModel.regime := by
    intro reliable
    exact
      framework.point_prediction_bridge_realizes_shared_reliability_exclusion
        setup bridge sharedSetup reliable divergence
  exact
    ⟨framework.selected_finite_precision_trajectory_model_retains_paper_semantics,
      sharedSetup, divergence, uniqueReference, unreliable⟩

/--
Miller's controlled parallel trajectories on pp. 253-256 realize the direct
shared proposition: deterministic reference evolution remains unique while
the selected finite perturbation produces pointwise trajectory divergence
and defeats the selected individual prediction.
-/
theorem miller_parallel_experiment_exhibits_nonvacuous_shared_predictability_limit
    (framework : MillerFramework T)
    (setup : framework.ParallelExperimentSetup)
    (determinism : framework.StellarDynamicsDeterminismRealization)
    (calculation : framework.ParallelSeparationCalculation)
    (bridge : framework.PointPredictionReliabilityBridge) :
    framework.selectedFinitePrecisionTrajectoryModel
      |>.NonvacuousFinitePrecisionPredictabilityAt :=
  framework.toSharedTrajectoryContext
    |>.established_limit_exhibits_nonvacuous_finite_precision_predictability
      (framework.miller_parallel_experiment_realizes_shared_predictability_limit
        setup determinism calculation bridge)

inductive TrajectoryTheory where
  | newtonianStellarDynamics

inductive TrajectoryWorld where
  | selectedFiniteStellarSystem

def toSharedTrajectoryInterpretation
    (framework : MillerFramework T) :
    FinitePrecisionTrajectoryInterpretation
      TrajectoryTheory TrajectoryWorld
        T.System T.State T.Time T.Resolution T.Regime where
  theoryUsesTrajectoryModel := fun theory model =>
    theory = .newtonianStellarDynamics ∧
      model = framework.selectedFinitePrecisionTrajectoryModel ∧
        framework.deterministicNewtonianEvolutionAt
          framework.selectedSystem framework.stellarRegime
  trajectoryModelRepresentsWorld := fun model world =>
    model = framework.selectedFinitePrecisionTrajectoryModel ∧
      world = .selectedFiniteStellarSystem ∧
        framework.validStellarModelAt
          framework.selectedSystem framework.stellarRegime
  theoryClaim := fun _ model claim =>
    framework.toSharedTrajectoryContext
      |>.TrajectoryClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toSharedTrajectoryContext
      |>.TrajectoryClaimHoldsAt model claim

theorem trajectory_model_inputs_establish_theory_model_grounding
    (framework : MillerFramework T)
    (setup : framework.ParallelExperimentSetup)
    (determinism : framework.StellarDynamicsDeterminismRealization) :
    framework.toSharedTrajectoryContext
      |>.TheoryModelGroundingAt
        framework.toSharedTrajectoryInterpretation
          .newtonianStellarDynamics .selectedFiniteStellarSystem
            framework.selectedFinitePrecisionTrajectoryModel := by
  have theoryUse :
    framework.toSharedTrajectoryInterpretation
      |>.theoryUsesTrajectoryModel
          .newtonianStellarDynamics
            framework.selectedFinitePrecisionTrajectoryModel :=
    ⟨rfl, rfl, setup.2.1⟩
  have worldRepresentation :
      framework.toSharedTrajectoryInterpretation
        |>.trajectoryModelRepresentsWorld
          framework.selectedFinitePrecisionTrajectoryModel
            .selectedFiniteStellarSystem :=
    ⟨rfl, rfl, setup.1⟩
  exact
    framework.toSharedTrajectoryContext
      |>.theory_model_inputs_establish_grounding
        framework.toSharedTrajectoryInterpretation
        .newtonianStellarDynamics .selectedFiniteStellarSystem
        framework.selectedFinitePrecisionTrajectoryModel
        (framework
          |>.parallel_setup_and_determinism_realize_shared_selected_setup
            setup determinism)
        theoryUse worldRepresentation
        (fun _claim conclusion => conclusion)
        (fun _claim conclusion => conclusion)

theorem miller_parallel_experiment_establishes_grounded_predictability_limit
    (framework : MillerFramework T)
    (setup : framework.ParallelExperimentSetup)
    (determinism : framework.StellarDynamicsDeterminismRealization)
    (calculation : framework.ParallelSeparationCalculation)
    (bridge : framework.PointPredictionReliabilityBridge) :
    framework.toSharedTrajectoryContext
      |>.TheoryModelGroundedFinitePrecisionPredictabilityLimitAt
        framework.toSharedTrajectoryInterpretation
          .newtonianStellarDynamics .selectedFiniteStellarSystem
            framework.selectedFinitePrecisionTrajectoryModel := by
  have established :=
    framework
      |>.miller_parallel_experiment_realizes_shared_predictability_limit
        setup determinism calculation bridge
  exact
    framework.toSharedTrajectoryContext
      |>.established_result_and_grounding_establish_grounded_result
        framework.toSharedTrajectoryInterpretation established
          (framework
            |>.trajectory_model_inputs_establish_theory_model_grounding
              setup determinism)

theorem grounded_miller_predictability_transfers_every_shared_claim
    (framework : MillerFramework T)
    (grounded :
      framework.toSharedTrajectoryContext
        |>.TheoryModelGroundedFinitePrecisionPredictabilityLimitAt
          framework.toSharedTrajectoryInterpretation
            .newtonianStellarDynamics .selectedFiniteStellarSystem
              framework.selectedFinitePrecisionTrajectoryModel) :
    ∀ claim : FinitePrecisionTrajectoryClaim,
      (framework.toSharedTrajectoryContext.toTheoryModelContext
        framework.toSharedTrajectoryInterpretation
        |>.theoryEntails
          (FinitePrecisionTrajectoryContext.trajectoryTheoryAt
            TrajectoryTheory.newtonianStellarDynamics
              framework.selectedFinitePrecisionTrajectoryModel)
          claim ()) ∧
        (framework.toSharedTrajectoryContext.toTheoryModelContext
          framework.toSharedTrajectoryInterpretation
          |>.trueIn
            (FinitePrecisionTrajectoryContext.trajectoryWorldAt
              TrajectoryWorld.selectedFiniteStellarSystem
                framework.selectedFinitePrecisionTrajectoryModel)
            claim ()) :=
  framework.toSharedTrajectoryContext
    |>.grounded_limit_transfers_all_claims_to_theory_and_world grounded

namespace Countermodels

/-- Value-level inverse-square experiment, independent of source-name labels. -/
structure ReducedCollectiveRateSample where
  particleCount : Nat
  meanEncounterInterval : Real
  logarithmicGrowthRate : Real
  relaxationTime : Real

def ReducedCollectiveRateSample.HasPositiveExponentialGrowth
    (sample : ReducedCollectiveRateSample) : Prop :=
  0 < sample.particleCount ∧
    0 < sample.meanEncounterInterval ∧
      0 < sample.logarithmicGrowthRate ∧
        0 < sample.relaxationTime ∧
          sample.logarithmicGrowthRate * sample.relaxationTime = 1

def ReducedCollectiveRateSample.HasReportedCollectiveRateBand
    (sample : ReducedCollectiveRateSample) : Prop :=
  sample.HasPositiveExponentialGrowth ∧
    (1 / 5 : Real) ≤
        sample.meanEncounterInterval * sample.logarithmicGrowthRate /
          (sample.particleCount : Real) ∧
      sample.meanEncounterInterval * sample.logarithmicGrowthRate /
          (sample.particleCount : Real) ≤
        (3 / 10 : Real)

def ReducedCollectiveRateSample.HasExactFourEncounterIntervalLaw
    (sample : ReducedCollectiveRateSample) : Prop :=
  sample.relaxationTime =
    4 * sample.meanEncounterInterval / (sample.particleCount : Real)

def positiveGrowthOutsideReportedBand : ReducedCollectiveRateSample where
  particleCount := 8
  meanEncounterInterval := 1
  logarithmicGrowthRate := 1
  relaxationTime := 1

theorem positive_exponential_growth_does_not_supply_collective_rate_band :
    positiveGrowthOutsideReportedBand.HasPositiveExponentialGrowth ∧
      ¬positiveGrowthOutsideReportedBand.HasReportedCollectiveRateBand := by
  norm_num [ReducedCollectiveRateSample.HasPositiveExponentialGrowth,
    ReducedCollectiveRateSample.HasReportedCollectiveRateBand,
    positiveGrowthOutsideReportedBand]

noncomputable def sourceBandWithoutExactCentralRate :
    ReducedCollectiveRateSample where
  particleCount := 4
  meanEncounterInterval := 1
  logarithmicGrowthRate := 6 / 5
  relaxationTime := 5 / 6

theorem reported_rate_band_does_not_imply_exact_four_tau_over_n :
    sourceBandWithoutExactCentralRate.HasReportedCollectiveRateBand ∧
      ¬sourceBandWithoutExactCentralRate.HasExactFourEncounterIntervalLaw := by
  norm_num [ReducedCollectiveRateSample.HasPositiveExponentialGrowth,
    ReducedCollectiveRateSample.HasReportedCollectiveRateBand,
    ReducedCollectiveRateSample.HasExactFourEncounterIntervalLaw,
    sourceBandWithoutExactCentralRate]
  rfl

/-- A real finite survey retains both count coverage and measured rates. -/
structure ReducedCollectiveRateSurvey where
  sampledParticleCounts : List Nat
  meanEncounterIntervalAt : Nat → Real
  logarithmicGrowthRateAt : Nat → Real
  relaxationTimeAt : Nat → Real

def ReducedCollectiveRateSurvey.HasReportedCountCoverage
    (survey : ReducedCollectiveRateSurvey) : Prop :=
  ∀ count ∈ reportedCollectiveParticleCounts,
    count ∈ survey.sampledParticleCounts

def ReducedCollectiveRateSurvey.ReportedRateSampleAt
    (survey : ReducedCollectiveRateSurvey) (count : Nat) : Prop :=
  count ∈ survey.sampledParticleCounts ∧
    0 < count ∧
      0 < survey.meanEncounterIntervalAt count ∧
        0 < survey.logarithmicGrowthRateAt count ∧
          0 < survey.relaxationTimeAt count ∧
            survey.logarithmicGrowthRateAt count *
                survey.relaxationTimeAt count = 1 ∧
              (1 / 5 : Real) ≤
                  survey.meanEncounterIntervalAt count *
                    survey.logarithmicGrowthRateAt count /
                      (count : Real) ∧
                survey.meanEncounterIntervalAt count *
                    survey.logarithmicGrowthRateAt count /
                      (count : Real) ≤
                  (3 / 10 : Real)

def ReducedCollectiveRateSurvey.HasOneReportedRateSample
    (survey : ReducedCollectiveRateSurvey) : Prop :=
  ∃ count ∈ reportedCollectiveParticleCounts,
    survey.ReportedRateSampleAt count

def ReducedCollectiveRateSurvey.HasCompleteReportedRateFamily
    (survey : ReducedCollectiveRateSurvey) : Prop :=
  ∀ count ∈ reportedCollectiveParticleCounts,
    survey.ReportedRateSampleAt count

def ReducedCollectiveRateSurvey.HasUniversalPositiveCountRateBand
    (survey : ReducedCollectiveRateSurvey) : Prop :=
  ∀ count : Nat,
    0 < count →
      (1 / 5 : Real) ≤
          survey.meanEncounterIntervalAt count *
            survey.logarithmicGrowthRateAt count /
              (count : Real) ∧
        survey.meanEncounterIntervalAt count *
            survey.logarithmicGrowthRateAt count /
              (count : Real) ≤
          (3 / 10 : Real)

noncomputable def singleEightParticleRateSurvey :
    ReducedCollectiveRateSurvey where
  sampledParticleCounts := [8]
  meanEncounterIntervalAt := fun _ => 1
  logarithmicGrowthRateAt := fun _ => 2
  relaxationTimeAt := fun _ => 1 / 2

theorem one_correct_particle_count_does_not_supply_the_six_count_survey :
    singleEightParticleRateSurvey.HasOneReportedRateSample ∧
      ¬singleEightParticleRateSurvey.HasCompleteReportedRateFamily := by
  constructor
  · refine ⟨8, ?_, ?_⟩
    · norm_num [reportedCollectiveParticleCounts]
    · norm_num [ReducedCollectiveRateSurvey.ReportedRateSampleAt,
        singleEightParticleRateSurvey]
      rfl
  · intro complete
    have fourParticleSample :=
      complete 4 (by norm_num [reportedCollectiveParticleCounts])
    norm_num [ReducedCollectiveRateSurvey.ReportedRateSampleAt,
      singleEightParticleRateSurvey] at fourParticleSample

def reportedCountsWithoutCollectiveRateBand : ReducedCollectiveRateSurvey where
  sampledParticleCounts := reportedCollectiveParticleCounts
  meanEncounterIntervalAt := fun _ => 1
  logarithmicGrowthRateAt := fun _ => 1
  relaxationTimeAt := fun _ => 1

theorem all_six_count_labels_do_not_supply_the_reported_rate_band :
    reportedCountsWithoutCollectiveRateBand.HasReportedCountCoverage ∧
      ¬reportedCountsWithoutCollectiveRateBand.HasCompleteReportedRateFamily := by
  constructor
  · intro count reported
    exact reported
  · intro complete
    have eightParticleSample :=
      complete 8 (by norm_num [reportedCollectiveParticleCounts])
    norm_num [ReducedCollectiveRateSurvey.ReportedRateSampleAt,
      reportedCountsWithoutCollectiveRateBand,
      reportedCollectiveParticleCounts] at eightParticleSample

noncomputable def finiteCollectiveSurveyWithLargeCountBreakdown :
    ReducedCollectiveRateSurvey where
  sampledParticleCounts := reportedCollectiveParticleCounts
  meanEncounterIntervalAt := fun _ => 1
  logarithmicGrowthRateAt := fun count =>
    if count ≤ 32 then (count : Real) / 4 else 1
  relaxationTimeAt := fun count =>
    if count ≤ 32 then 4 / (count : Real) else 1

theorem reported_six_count_band_does_not_extrapolate_to_arbitrary_counts :
    finiteCollectiveSurveyWithLargeCountBreakdown.HasCompleteReportedRateFamily ∧
      ¬finiteCollectiveSurveyWithLargeCountBreakdown.HasUniversalPositiveCountRateBand := by
  constructor
  · intro count reported
    have reportedChoices :
        count = 4 ∨ count = 8 ∨ count = 12 ∨ count = 16 ∨
          count = 24 ∨ count = 32 := by
      simpa [reportedCollectiveParticleCounts] using reported
    have positiveCount : 0 < count := by
      rcases reportedChoices with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals norm_num
    have boundedCount : count ≤ 32 := by
      rcases reportedChoices with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals norm_num
    have positiveRealCount : 0 < (count : Real) := by
      exact_mod_cast positiveCount
    have reciprocal :
        ((count : Real) / 4) * (4 / (count : Real)) = 1 := by
      field_simp [ne_of_gt positiveRealCount]
    have normalized :
        (1 : Real) * ((count : Real) / 4) / (count : Real) =
          (1 / 4 : Real) := by
      field_simp [ne_of_gt positiveRealCount]
    change
      count ∈ reportedCollectiveParticleCounts ∧
        0 < count ∧
          0 < (1 : Real) ∧
            0 < (if count ≤ 32 then (count : Real) / 4 else 1) ∧
              0 < (if count ≤ 32 then 4 / (count : Real) else 1) ∧
                (if count ≤ 32 then (count : Real) / 4 else 1) *
                    (if count ≤ 32 then 4 / (count : Real) else 1) =
                  1 ∧
                  (1 / 5 : Real) ≤
                      1 * (if count ≤ 32 then (count : Real) / 4 else 1) /
                        (count : Real) ∧
                    1 * (if count ≤ 32 then (count : Real) / 4 else 1) /
                        (count : Real) ≤
                      (3 / 10 : Real)
    simp only [if_pos boundedCount]
    refine ⟨reported, positiveCount, by norm_num,
      div_pos positiveRealCount (by norm_num),
      div_pos (by norm_num) positiveRealCount, reciprocal, ?_, ?_⟩
    · rw [normalized]
      norm_num
    · rw [normalized]
      norm_num
  · intro extrapolation
    have outsideSurvey := extrapolation 64 (by norm_num)
    norm_num [finiteCollectiveSurveyWithLargeCountBreakdown] at outsideSurvey

noncomputable def conservedIntegralsWithDivergence : MillerFramework
    { System := Unit, State := Bool, Time := Unit, Resolution := Unit,
      ParticleCount := Unit, ForceLaw := Bool, Rate := Unit, Regime := Unit } where
  selectedSystem := ()
  referenceInitialState := false
  comparisonInitialState := true
  referenceFinalState := false
  comparisonFinalState := true
  selectedTime := ()
  inputResolution := ()
  predictionResolution := ()
  selectedParticleCount := ()
  inverseSquareForce := true
  shortRangeRepulsiveForce := false
  measuredSeparationRate := ()
  stellarRegime := ()
  positionDifferenceSquareSumValueAt := fun _ _ => 1
  velocityDifferenceSquareSumValueAt := fun _ _ => 0
  logarithmicPhaseSpaceSeparationValueAt := fun _ _ => 0
  firstAngularErrorMeanSquareValueAt := fun _ => 1
  secondAngularErrorMeanSquareValueAt := fun _ => 2
  encounterAmplificationFactorValueAt := fun _ => 2
  meanEncounterIntervalValueAt := fun _ => 1
  encounterEFoldingTimeValueAt := fun _ => 1 / Real.log 2
  particleCountValueAt := fun _ => 8
  separationRateValueAt := fun _ => 2
  meanEncounterIntervalForParticleCountValueAt := fun _ => 1
  collectiveGrowthRateValueAt := fun _ => 2
  collectiveRelaxationTimeValueAt := fun _ => 1 / 2
  selectedParallelSeparationFormulaReadout :=
    { positionDifferenceSquareSumValue := 1
      velocityDifferenceSquareSumValue := 0
      logarithmicPhaseSpaceSeparationValue := 0 }
  selectedEncounterAmplificationFormulaReadout :=
    { firstAngularErrorMeanSquareValue := 1
      secondAngularErrorMeanSquareValue := 2
      amplificationFactorValue := 2
      meanEncounterIntervalValue := 1
      eFoldingTimeValue := 1 / Real.log 2 }
  validStellarModelAt := fun _ _ => True
  deterministicNewtonianEvolutionAt := fun _ _ => True
  microscopicallyTimeReversibleAt := fun _ _ => True
  equalMassNBodySystemAt := fun _ _ _ _ => True
  initialStateAdmissibleAt := fun _ _ _ => True
  finiteResolutionSpecificationAt := fun _ _ _ => True
  initialStatesCompatibleAt := fun _ _ _ _ => True
  parallelNumericalProtocolAt := fun _ _ _ _ => True
  sameTimeStepUsedAt := fun _ _ => True
  perturbationDominatesRoundoffAt := fun _ _ _ => True
  firstIntegralsControlledAt :=
    fun _ _ => (1 : Real) = 1 ∧ (2 : Real) = 2
  reducedTimeStepReproducesTrackAt := fun _ _ => True
  trajectoryAt := fun _ initial _ final _ => initial = final
  statesSeparatedBeyondAt := fun first second _ _ => first ≠ second
  exponentialSeparationAt := fun _ _ _ _ _ => True
  separationRateMeasuredAt := fun _ _ _ => True
  closeEncounterAmplificationAt := fun _ _ => True
  binaryEncounterEstimateAt := fun _ _ _ => True
  reportedParticleCountSampleAt := fun _ _ => True
  binaryCollisionScalingAt := fun _ _ _ _ => False
  shortRangeCollectiveScalingAt := fun _ _ _ => False
  pointPredictionReliableAt := fun _ _ _ _ _ _ => False
  macroscopicIrreversibilityInterpretedAt := fun _ _ => True
  ensembleAverageValidityEstablishedAt := fun _ _ => False

theorem conserved_first_integrals_do_not_prevent_trajectory_divergence :
    conservedIntegralsWithDivergence.firstIntegralsControlledAt () () ∧
      (conservedIntegralsWithDivergence
        |>.EstablishedParallelTrajectoryDivergence) := by
  have setup :
      conservedIntegralsWithDivergence.ParallelExperimentSetup :=
    ⟨trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, trivial⟩
  have calculation :
      conservedIntegralsWithDivergence.ParallelSeparationCalculation := by
    intro _
    refine ⟨?_, ⟨rfl, rfl⟩, trivial, rfl, rfl, ?_, trivial, trivial⟩
    · norm_num [ParallelSeparationSourceFormulaAt,
        ParallelSeparationFormulaReadout.SourceFormulaAt,
        ParallelSeparationFormulaReadout.FormulaDomainAt,
        ParallelSeparationFormulaReadout.EquationTwoLogSeparationAt,
        conservedIntegralsWithDivergence]
    · simp [conservedIntegralsWithDivergence]
  exact
    ⟨⟨rfl, rfl⟩,
      conservedIntegralsWithDivergence
        |>.parallel_calculation_establishes_trajectory_divergence
          setup calculation⟩

noncomputable def pointwiseFailureWithReliableEnsemble :=
  { conservedIntegralsWithDivergence with
      ensembleAverageValidityEstablishedAt := fun _ _ => True }

theorem individual_prediction_failure_does_not_entail_ensemble_failure :
    pointwiseFailureWithReliableEnsemble.IndividualPredictionLimitation ∧
      (pointwiseFailureWithReliableEnsemble
        |>.ensembleAverageValidityEstablishedAt () ()) := by
  simp [IndividualPredictionLimitation,
    pointwiseFailureWithReliableEnsemble,
    conservedIntegralsWithDivergence]

noncomputable def millerDeterministicPointFailureWithoutEnsembleEvidence :
    FinitePrecisionTrajectoryBoundaryReadout Bool where
  referenceInitialState := false
  comparisonInitialState := true
  referenceFinalState := false
  comparisonFinalState := true
  initialStateDistance := 1 / 1000000000
  inputResolution := 1 / 100000000
  finalStateDistance := 1
  predictionResolution := 1 / 10
  referenceSuccessorCount := 1
  firstReferenceSuccessorState := false
  secondReferenceSuccessorState := false
  ensembleRealizationCount := 0
  referenceEnsembleFraction := 4 / 5
  approximateEnsembleFraction := 4 / 5
  statisticalTolerance := 1 / 100

theorem miller_realizes_shared_deterministic_point_and_open_ensemble_boundary :
    millerDeterministicPointFailureWithoutEnsembleEvidence.HasFiniteResolutionDivergenceAt ∧
      millerDeterministicPointFailureWithoutEnsembleEvidence.HasUniqueReferenceEvolutionAt ∧
        ¬millerDeterministicPointFailureWithoutEnsembleEvidence.HasOnticIndeterminismAt ∧
          ¬millerDeterministicPointFailureWithoutEnsembleEvidence.HasTestedEnsembleAgreementAt := by
  norm_num [FinitePrecisionTrajectoryBoundaryReadout.HasFiniteResolutionDivergenceAt,
    FinitePrecisionTrajectoryBoundaryReadout.HasUniqueReferenceEvolutionAt,
    FinitePrecisionTrajectoryBoundaryReadout.HasOnticIndeterminismAt,
    FinitePrecisionTrajectoryBoundaryReadout.HasTestedEnsembleAgreementAt,
    millerDeterministicPointFailureWithoutEnsembleEvidence, abs_of_nonneg]

end Countermodels

end MillerFramework

end PhysicsLogic.Papers.Miller1964
