import PhysicsLogic.ClassicalMechanics.PhaseSpace
import PhysicsLogic.Units
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace PhysicsLogic.ClassicalMechanics

/-- Lagrangian function type: L(q, q̇, t) -/
abbrev Lagrangian (n : ℕ) := GeneralizedCoordinates n → GeneralizedVelocities n → ℝ → ℝ

/-- Structure bundling a Lagrangian with its required operations and properties -/
structure LagrangianSystem (n : ℕ) where
  /-- The Lagrangian function L(q, q̇, t) -/
  L : Lagrangian n
  /-- Kinetic energy T(q, q̇) -/
  kineticEnergy : GeneralizedCoordinates n → GeneralizedVelocities n → ℝ
  /-- Potential energy V(q, t) -/
  potentialEnergy : GeneralizedCoordinates n → ℝ → ℝ
  /-- The displayed kinetic and potential energies actually reconstruct the
      Lagrangian in this natural-coordinate presentation. If a paper needs
      velocity-dependent potentials or magnetic terms, it should expose those
      terms explicitly rather than leave `kineticEnergy`/`potentialEnergy`
      unrelated to `L`. -/
  lagrangian_decomposition :
    ∀ q v t, L q v t = kineticEnergy q v - potentialEnergy q t
  /-- Action functional S[q] = ∫_{t₁}^{t₂} L(q, q̇, t) dt -/
  action : Trajectory n → TimeScale → TimeScale → ActionScale
  /-- The action is the interval integral of the Lagrangian along the
      trajectory. -/
  action_eq_time_integral :
    ∀ (q : Trajectory n) (t₁ t₂ : TimeScale),
      (action q t₁ t₂).value =
        ∫ t in t₁.value..t₂.value,
          L (q t) (fun i => trajectoryDerivative q t i) t
  /-- Partial derivative ∂L/∂qᵢ -/
  partialL_q : GeneralizedCoordinates n → GeneralizedVelocities n → ℝ → Fin n → ℝ
  /-- Coordinate partial derivatives are Frechet derivatives in the coordinate
      basis direction, not arbitrary supplied functions. -/
  partialL_q_eq_fderiv :
    ∀ (q : GeneralizedCoordinates n) (v : GeneralizedVelocities n) (t : ℝ) (i : Fin n),
      partialL_q q v t i =
        fderiv ℝ (fun q' => L q' v t) q
          (fun j : Fin n => if j = i then (1 : ℝ) else 0)
  /-- Partial derivative ∂L/∂q̇ᵢ -/
  partialL_v : GeneralizedCoordinates n → GeneralizedVelocities n → ℝ → Fin n → ℝ
  /-- Velocity partial derivatives are Frechet derivatives in the velocity
      coordinate basis direction. -/
  partialL_v_eq_fderiv :
    ∀ (q : GeneralizedCoordinates n) (v : GeneralizedVelocities n) (t : ℝ) (i : Fin n),
      partialL_v q v t i =
        fderiv ℝ (fun v' => L q v' t) v
          (fun j : Fin n => if j = i then (1 : ℝ) else 0)
  /-- Displayed generalized force Qᵢ(q,t) for non-conservative forcing in the
      forced Euler-Lagrange residual equation. -/
  generalizedForce : GeneralizedCoordinates n → ℝ → Fin n → ℝ
  /-- Principle of stationary action (Hamilton's principle) -/
  principle_of_stationary_action :
    ∀ (q : Trajectory n) (t₁ t₂ : TimeScale),
    (∀ i, ∀ t, deriv (fun s => partialL_v (q s) (fun j => trajectoryDerivative q s j) s i) t =
               partialL_q (q t) (fun j => trajectoryDerivative q t j) t i) ↔
    (∀ (δq : Trajectory n),
      (δq t₁ = fun _ => 0) → (δq t₂ = fun _ => 0) →
      deriv (fun ε => (action (fun t i => q t i + ε * δq t i) t₁ t₂).value) 0 = 0)
  /-- Conserved momentum for cyclic coordinate -/
  cyclic_conserved_momentum :
    ∀ (q : Trajectory n) (i : Fin n),
    (∀ q' v t, partialL_q q' v t i = 0) →
    (∀ j, ∀ t, deriv (fun s => partialL_v (q s) (fun k => trajectoryDerivative q s k) s j) t =
               partialL_q (q t) (fun k => trajectoryDerivative q t k) t j) →
    ∀ (t₁ t₂ : TimeScale),
      partialL_v (q t₁) (fun j => trajectoryDerivative q t₁ j) t₁ i =
        partialL_v (q t₂) (fun j => trajectoryDerivative q t₂ j) t₂ i

/-- Standard Lagrangian: L = T - V -/
def standardLagrangian {n : ℕ}
  (T : GeneralizedCoordinates n → GeneralizedVelocities n → ℝ)
  (V : GeneralizedCoordinates n → ℝ → ℝ) : Lagrangian n :=
  fun q v t => T q v - V q t

variable {n : ℕ}

/-- Euler-Lagrange residual for coordinate `i`:
    d/dt(∂L/∂q̇ᵢ) - ∂L/∂qᵢ. -/
noncomputable def eulerLagrangeResidual
  (sys : LagrangianSystem n)
  (q : Trajectory n)
  (i : Fin n)
  (t : ℝ) : ℝ :=
  deriv (fun s => sys.partialL_v (q s) (fun j => trajectoryDerivative q s j) s i) t -
    sys.partialL_q (q t) (fun j => trajectoryDerivative q t j) t i

/-- Euler-Lagrange equation for coordinate `i`, expressed as vanishing of the
    displayed residual. -/
structure satisfiesEulerLagrange
  (sys : LagrangianSystem n)
  (q : Trajectory n)
  (i : Fin n) : Prop where
  residual_zero : ∀ t, eulerLagrangeResidual sys q i t = 0

/-- System satisfies all Euler-Lagrange equations -/
structure satisfiesAllEulerLagrange
  (sys : LagrangianSystem n)
  (q : Trajectory n) : Prop where
  coordinate_residual_zero : ∀ i, satisfiesEulerLagrange sys q i

/-- Forced Euler-Lagrange residual using the system's displayed generalized
    force. Its vanishing is the forced equation
    d/dt(∂L/∂q̇ᵢ) - ∂L/∂qᵢ = Qᵢ(q,t). -/
noncomputable def forcedEulerLagrangeResidual
  (sys : LagrangianSystem n)
  (q : Trajectory n)
  (i : Fin n)
  (t : ℝ) : ℝ :=
  eulerLagrangeResidual sys q i t - sys.generalizedForce (q t) t i

/-- Cyclic (ignorable) coordinate: ∂L/∂qᵢ = 0 -/
structure isCyclicCoordinate
  (sys : LagrangianSystem n)
  (i : Fin n) : Prop where
  partialL_q_zero : ∀ q v t, sys.partialL_q q v t i = 0

end PhysicsLogic.ClassicalMechanics
