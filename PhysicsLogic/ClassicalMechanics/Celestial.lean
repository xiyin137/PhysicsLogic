import PhysicsLogic.ClassicalMechanics.Variational

namespace PhysicsLogic.ClassicalMechanics

open scoped BigOperators

universe u

/-- Coordinate vector for a body position or velocity in Euclidean space. -/
abbrev EuclideanVector (dim : ℕ) := Fin dim → ℝ

/-- Positive masses for a finite collection of bodies. -/
structure PositiveMassAssignment (bodies : ℕ) where
  /-- Mass of each body. -/
  mass : Fin bodies → MassScale
  /-- Each displayed mass is positive. -/
  mass_positive : ∀ i : Fin bodies, 0 < (mass i).value

/-- Pairwise Newtonian force/potential data for a finite-body model.  Force,
separation, potential, and conservation diagnostics are explicit so a later
paper client can distinguish a derived force law from a supplied boundary. -/
structure PairwiseNewtonianPotentialData (bodies dim : ℕ) where
  /-- Positive masses. -/
  masses : PositiveMassAssignment bodies
  /-- Newtonian coupling constant. -/
  gravitationalCoupling : GravitationalCouplingScale
  /-- Position of each body. -/
  position : ℝ → Fin bodies → EuclideanVector dim
  /-- Velocity of each body. -/
  velocity : ℝ → Fin bodies → EuclideanVector dim
  /-- Pairwise separation length. -/
  separationNorm : ℝ → Fin bodies → Fin bodies → LengthScale
  /-- Separation is positive away from the diagonal. -/
  separation_positive_offdiag :
    ∀ (t : ℝ) (i j : Fin bodies),
      i ≠ j → 0 < (separationNorm t i j).value
  /-- Pairwise force exerted by the second body on the first. -/
  pairForce : ℝ → Fin bodies → Fin bodies → EuclideanVector dim
  /-- Internal pair forces are antisymmetric. -/
  pair_force_antisymmetric :
    ∀ (t : ℝ) (i j : Fin bodies), pairForce t i j = -pairForce t j i
  /-- No body exerts a displayed pair force on itself. -/
  self_force_zero : ∀ (t : ℝ) (i : Fin bodies), pairForce t i i = 0
  /-- Total force on each body. -/
  totalForce : ℝ → Fin bodies → EuclideanVector dim
  /-- Total force is the sum of pair forces. -/
  total_force_eq_pair_sum :
    ∀ (t : ℝ) (i : Fin bodies),
      totalForce t i = ∑ j : Fin bodies, pairForce t i j
  /-- Potential energy of the configuration. -/
  potentialEnergy : ℝ → Energy

/-- Three-body hierarchy used by finite-time celestial-mechanics experiments.
It records conservation diagnostics separately from the force law. -/
structure ThreeBodyModelHierarchy (dim : ℕ) where
  /-- Underlying three-body Newtonian data. -/
  newtonian : PairwiseNewtonianPotentialData 3 dim
  /-- Center of mass path. -/
  centerOfMass : ℝ → EuclideanVector dim
  /-- Center of mass agrees with the displayed mass-weighted formula. -/
  center_of_mass_formula :
    ∀ (t : ℝ) (k : Fin dim),
      centerOfMass t k *
          (∑ i : Fin 3, (newtonian.masses.mass i).value) =
        ∑ i : Fin 3, (newtonian.masses.mass i).value *
          newtonian.position t i k
  /-- Total momentum diagnostic. -/
  totalMomentum : ℝ → EuclideanVector dim
  /-- Total momentum is conserved over the displayed interval/model. -/
  total_momentum_conserved :
    ∀ s t : ℝ, totalMomentum s = totalMomentum t
  /-- Total energy diagnostic. -/
  totalEnergy : ℝ → Energy
  /-- Total energy is conserved over the displayed interval/model. -/
  total_energy_conserved :
    ∀ s t : ℝ, totalEnergy s = totalEnergy t

/-- Numerical invariant-drift budget for finite-time experiments. -/
structure IntegratorInvariantDrift where
  /-- Energy drift bound. -/
  energyDriftBound : ℝ
  /-- Momentum drift bound. -/
  momentumDriftBound : ℝ
  /-- Energy drift bound is nonnegative. -/
  energyDrift_nonnegative : 0 ≤ energyDriftBound
  /-- Momentum drift bound is nonnegative. -/
  momentumDrift_nonnegative : 0 ≤ momentumDriftBound

/-- Finite-time ensemble experiment for the three-body problem.  This is the
source-facing object needed before probability-of-escape claims can be stated:
initial-data law, time horizon, integration scheme, invariant budget, and
diagnostic values are all displayed. -/
structure FiniteTimeThreeBodyExperiment
    (Sample : Type u) [Fintype Sample] (dim : ℕ) where
  /-- Three-body model being sampled. -/
  model : ThreeBodyModelHierarchy dim
  /-- Initial positions for each sample. -/
  initialPosition : Sample → Fin 3 → EuclideanVector dim
  /-- Initial velocities for each sample. -/
  initialVelocity : Sample → Fin 3 → EuclideanVector dim
  /-- Probability weight assigned to each sample. -/
  sampleWeight : Sample → ℝ
  /-- Sample weights are nonnegative. -/
  weights_nonnegative : ∀ sample : Sample, 0 ≤ sampleWeight sample
  /-- Sample weights are normalized. -/
  weights_normalized : (∑ sample : Sample, sampleWeight sample) = 1
  /-- Finite time horizon. -/
  timeHorizon : TimeScale
  /-- Time horizon is nonnegative. -/
  timeHorizon_nonnegative : 0 ≤ timeHorizon.value
  /-- Numerical state after a displayed number of steps. -/
  numericalState : ℕ → Sample → Fin 3 → EuclideanVector dim
  /-- Number of integration steps used in the experiment. -/
  stepCount : ℕ
  /-- Displayed invariant drift budget. -/
  driftBudget : IntegratorInvariantDrift
  /-- Energy drift observed for a sample. -/
  observedEnergyDrift : Sample → ℝ
  /-- Momentum drift observed for a sample. -/
  observedMomentumDrift : Sample → ℝ
  /-- Observed energy drift is within budget. -/
  energy_drift_within_budget :
    ∀ sample : Sample,
      |observedEnergyDrift sample| ≤ driftBudget.energyDriftBound
  /-- Observed momentum drift is within budget. -/
  momentum_drift_within_budget :
    ∀ sample : Sample,
      |observedMomentumDrift sample| ≤ driftBudget.momentumDriftBound

/-- Escape/capture classifier represented by witnesses rather than an
arbitrary predicate on samples. -/
structure EscapeOrCaptureCriterion
    {Sample : Type u} (dim : ℕ) where
  /-- Witnesses for escape or capture events. -/
  OutcomeWitness : Type u
  /-- Sample classified by a witness. -/
  sampleOf : OutcomeWitness → Sample
  /-- Time at which the witness is evaluated. -/
  outcomeTime : OutcomeWitness → TimeScale
  /-- Separation length read from the trajectory or numerical state. -/
  witnessSeparation : OutcomeWitness → LengthScale
  /-- Escape threshold. -/
  escapeThreshold : LengthScale
  /-- Capture threshold. -/
  captureThreshold : LengthScale
  /-- Escape threshold is nonnegative. -/
  escapeThreshold_nonnegative : 0 ≤ escapeThreshold.value
  /-- Capture threshold is nonnegative. -/
  captureThreshold_nonnegative : 0 ≤ captureThreshold.value
  /-- Every witness certifies one of the displayed alternatives. -/
  witness_classifies :
    ∀ witness : OutcomeWitness,
      escapeThreshold.value ≤ (witnessSeparation witness).value ∨
        (witnessSeparation witness).value ≤ captureThreshold.value

/-- Weighted finite-sample estimator for an escape/capture event. -/
structure OutcomeFrequencyEstimate
    {Sample : Type u} [Fintype Sample] {dim : ℕ}
    (experiment : FiniteTimeThreeBodyExperiment Sample dim)
    (criterion : EscapeOrCaptureCriterion (Sample := Sample) dim) where
  /-- Samples selected by the displayed event-classification witnesses. -/
  selectedSamples : Finset Sample
  /-- Estimated probability. -/
  estimate : ℝ
  /-- Estimate is the finite weighted count of selected samples. -/
  estimate_eq_weighted_count :
    estimate = ∑ sample ∈ selectedSamples, experiment.sampleWeight sample

end PhysicsLogic.ClassicalMechanics
