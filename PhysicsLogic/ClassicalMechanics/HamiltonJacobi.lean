import PhysicsLogic.ClassicalMechanics.Hamiltonian
import PhysicsLogic.ClassicalMechanics.CanonicalTransforms
import PhysicsLogic.ClassicalMechanics.Integrable
import Mathlib.Analysis.Calculus.FDeriv.Basic

namespace PhysicsLogic.ClassicalMechanics

variable {n : ℕ}

/-- Hamilton's principal function S(q, t) -/
abbrev HamiltonPrincipalFunction (n : ℕ) :=
  GeneralizedCoordinates n → ℝ → ℝ

/-- Hamilton's characteristic function W(q, α) (time-independent) -/
abbrev HamiltonCharacteristicFunction (n : ℕ) :=
  GeneralizedCoordinates n → (Fin n → ℝ) → ℝ

/-- Structure for Hamilton-Jacobi theory -/
structure HamiltonJacobiTheory (n : ℕ) where
  /-- The underlying Lagrangian-Hamiltonian system -/
  lhSystem : LagrangianHamiltonianSystem n
  /-- The integrable system theory -/
  intTheory : IntegrableSystemTheory n
  /-- Partial derivative of S with respect to coordinate -/
  partialS_q : HamiltonPrincipalFunction n → GeneralizedCoordinates n → ℝ → Fin n → ℝ
  /-- Coordinate derivatives of Hamilton's principal function are Frechet
      derivatives in the coordinate basis direction. -/
  partialS_q_eq_fderiv :
    ∀ (S : HamiltonPrincipalFunction n) (q : GeneralizedCoordinates n) (t : ℝ)
      (i : Fin n),
      partialS_q S q t i =
        fderiv ℝ (fun q' => S q' t) q
          (fun j : Fin n => if j = i then (1 : ℝ) else 0)
  /-- The HJ construction's period/action integral associated to a separated
      characteristic function, energy shell, cycle label, and trajectory. -/
  actionIntegralFromCharacteristic :
    HamiltonCharacteristicFunction n → ℝ → Fin n → PhaseSpaceTrajectory n → ActionScale
  /-- Solution of HJ equation gives canonical transformation -/
  hj_generates_canonical_transform :
    ∀ (S : HamiltonPrincipalFunction n)
      (_h : ∀ q t, deriv (S q) t + lhSystem.H q (fun i => partialS_q S q t i) t = 0),
    ∃ (T : CanonicalTransformation n lhSystem.toHamiltonianSystem),
      ∀ x, lhSystem.toHamiltonianSystem.H (T.Q x) (T.P x) 0 =
        lhSystem.toHamiltonianSystem.H x.1 x.2 0
  /-- Hamilton-Jacobi method solves for trajectories -/
  hj_gives_trajectories :
    ∀ (S : HamiltonPrincipalFunction n)
      (_h : ∀ q t, deriv (S q) t + lhSystem.H q (fun i => partialS_q S q t i) t = 0)
      (q₀ : GeneralizedCoordinates n),
    ∃ (q : Trajectory n), q 0 = q₀ ∧ satisfiesAllEulerLagrange lhSystem.toLagrangianSystem q
  /-- Separation of variables in HJ equation -/
  hj_separation_of_variables :
    ∀ (W : HamiltonCharacteristicFunction n)
      (_h_separable : ∃ (Wᵢ : Fin n → ℝ → (Fin n → ℝ) → ℝ),
                       ∀ (q : GeneralizedCoordinates n) (alpha : Fin n → ℝ),
                         W q alpha = ∑ i, Wᵢ i (q i) alpha),
    ∃ E, ∀ (q : GeneralizedCoordinates n) (alpha : Fin n → ℝ),
      lhSystem.H q (fun i => partialS_q (fun q' _ => W q' alpha) q 0 i) 0 = E
  /-- Connection to action variables -/
  hj_gives_action_variables :
    ∀ (W : HamiltonCharacteristicFunction n) (E : ℝ)
      (_h : ∀ (q : GeneralizedCoordinates n) (alpha : Fin n → ℝ),
             lhSystem.H q (fun i => partialS_q (fun q' _ => W q' alpha) q 0 i) 0 = E)
      (i : Fin n) (γ : PhaseSpaceTrajectory n),
    intTheory.actionVariable i γ = actionIntegralFromCharacteristic W E i γ

/-- Hamilton-Jacobi equation: ∂S/∂t + H(q, ∂S/∂q, t) = 0 -/
structure satisfiesHamiltonJacobi
  (theory : HamiltonJacobiTheory n)
  (S : HamiltonPrincipalFunction n) : Prop where
  hamilton_jacobi_law :
    ∀ q t, deriv (S q) t + theory.lhSystem.H q (fun i => theory.partialS_q S q t i) t = 0

/-- Time-independent Hamilton-Jacobi: H(q, ∂W/∂q) = E -/
structure satisfiesTimeIndependentHJ
  (theory : HamiltonJacobiTheory n)
  (W : HamiltonCharacteristicFunction n)
  (E : ℝ) : Prop where
  time_independent_law :
    ∀ (q : GeneralizedCoordinates n) (alpha : Fin n → ℝ),
      theory.lhSystem.H q (fun i => theory.partialS_q (fun q' _ => W q' alpha) q 0 i) 0 = E

end PhysicsLogic.ClassicalMechanics
