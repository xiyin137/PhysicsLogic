import Mathlib.Data.Real.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace PhysicsLogic.ClassicalMechanics

/-- Configuration space for n degrees of freedom.

At this layer we use finite-dimensional coordinate charts rather than an
abstract manifold. This is intentionally an abbreviation, so the vector-space,
topological, metric, and calculus instances on `Fin n → ℝ` remain available to
the mechanics interfaces. More general phase spaces should be introduced by a
separate charted/manifold interface instead of hiding coordinates behind an
opaque type synonym. -/
abbrev ConfigurationSpace (n : ℕ) := Fin n → ℝ

/-- Generalized coordinates q -/
abbrev GeneralizedCoordinates (n : ℕ) := ConfigurationSpace n

/-- Generalized velocities q̇ -/
abbrev GeneralizedVelocities (n : ℕ) := Fin n → ℝ

/-- Generalized momenta p -/
abbrev GeneralizedMomenta (n : ℕ) := Fin n → ℝ

/-- Phase space `(q, p)` in canonical finite-dimensional coordinates. -/
abbrev PhaseSpace (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)

/-- State space (q, q̇) - for Lagrangian formulation -/
abbrev StateSpace (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)

/-- Position component of phase space point -/
def position {n : ℕ} (x : PhaseSpace n) : GeneralizedCoordinates n := x.1

/-- Momentum component of phase space point -/
def momentum {n : ℕ} (x : PhaseSpace n) : GeneralizedMomenta n := x.2

/-- Trajectory in configuration space -/
def Trajectory (n : ℕ) := ℝ → GeneralizedCoordinates n

/-- Trajectory in phase space -/
def PhaseSpaceTrajectory (n : ℕ) := ℝ → PhaseSpace n

/-- Structure for a differentiable trajectory with its derivative -/
structure DifferentiableTrajectory (n : ℕ) where
  /-- The trajectory itself -/
  path : Trajectory n
  /-- Time derivative of the trajectory -/
  derivative : ℝ → Fin n → ℝ

/-- Time derivative of a trajectory (provided by structure) -/
noncomputable def trajectoryDerivative {n : ℕ}
  (q : Trajectory n) (t : ℝ) (i : Fin n) : ℝ :=
  deriv (fun s => q s i) t

end PhysicsLogic.ClassicalMechanics
