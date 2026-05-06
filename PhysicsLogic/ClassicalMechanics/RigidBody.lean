import PhysicsLogic.ClassicalMechanics.Variational

namespace PhysicsLogic.ClassicalMechanics

open scoped BigOperators

/-- Finite-dimensional vector used for body-frame mechanics. -/
abbrev BodyVector (m : ℕ) := Fin m → ℝ

/-- Displayed Lie-algebra structure in finite coordinates.  The bracket laws
are carried with the bracket, so rigid-body reduction does not collapse into
untyped coordinate formulas. -/
structure FiniteLieAlgebraData (m : ℕ) where
  /-- Lie bracket in the chosen body-frame basis. -/
  bracket : BodyVector m → BodyVector m → BodyVector m
  /-- Antisymmetry of the displayed bracket. -/
  bracket_antisymmetric : ∀ X Y : BodyVector m, bracket X Y = -bracket Y X
  /-- Jacobi identity for the displayed bracket. -/
  bracket_jacobi :
    ∀ X Y Z : BodyVector m,
      bracket X (bracket Y Z) +
        bracket Y (bracket Z X) +
          bracket Z (bracket X Y) = 0

/-- A path in rotation matrices with the two source-facing laws that matter at
this layer: orthonormal columns and oriented volume one.  The determinant
itself can later be replaced by a matrix-library theorem boundary. -/
structure RotationMatrixPath where
  /-- Matrix entries of the attitude path. -/
  matrix : ℝ → Fin 3 → Fin 3 → ℝ
  /-- Column orthonormality, expressed in coordinates. -/
  column_orthonormal :
    ∀ (t : ℝ) (i j : Fin 3),
      (∑ k : Fin 3, matrix t k i * matrix t k j) =
        if i = j then 1 else 0
  /-- Displayed oriented volume of the frame. -/
  orientedVolume : ℝ → ℝ
  /-- The path is orientation preserving. -/
  orientation_one : ∀ t : ℝ, orientedVolume t = 1

/-- Source-aligned rigid-body record for the `SO(3)` Euler top.  It stores the
attitude path, body angular velocity, inertia operator, angular momentum,
kinetic energy, and Euler-equation residual as separate objects. -/
structure RigidBodySO3 where
  /-- Attitude path in `SO(3)` coordinates. -/
  attitude : RotationMatrixPath
  /-- Body angular velocity. -/
  bodyAngularVelocity : ℝ → BodyVector 3
  /-- Inertia operator in the body frame. -/
  inertiaOperator : BodyVector 3 → BodyVector 3
  /-- The inertia pairing is symmetric. -/
  inertia_symmetric :
    ∀ omega eta : BodyVector 3,
      (∑ i : Fin 3, omega i * inertiaOperator eta i) =
        ∑ i : Fin 3, eta i * inertiaOperator omega i
  /-- Positive definiteness of the inertia pairing. -/
  inertia_positive :
    ∀ omega : BodyVector 3,
      omega ≠ 0 →
        0 < ∑ i : Fin 3, omega i * inertiaOperator omega i
  /-- Body angular momentum. -/
  bodyAngularMomentum : ℝ → BodyVector 3
  /-- Momentum is inertia applied to body angular velocity. -/
  angularMomentum_eq_inertia :
    ∀ t : ℝ, bodyAngularMomentum t = inertiaOperator (bodyAngularVelocity t)
  /-- Kinetic energy of the rigid body. -/
  kineticEnergy : ℝ → Energy
  /-- Kinetic energy is the displayed inertia pairing. -/
  kineticEnergy_eq_inertia_pairing :
    ∀ t : ℝ,
      (kineticEnergy t).value =
        (1 / 2 : ℝ) *
          ∑ i : Fin 3, bodyAngularVelocity t i * bodyAngularMomentum t i
  /-- Residual of Euler's body-frame equation. -/
  eulerEquationResidual : ℝ → BodyVector 3
  /-- The displayed trajectory satisfies the Euler equation. -/
  euler_equation : ∀ t : ℝ, eulerEquationResidual t = 0

/-- Euler-Poincare reduction boundary for a finite-dimensional Lagrangian
system.  The unreduced variational problem, body velocity map, reduced
Lagrangian, and reduced residual are all explicit. -/
structure EulerPoincareReduction (m : ℕ) where
  /-- Number of unreduced generalized coordinates. -/
  unreducedDegrees : ℕ
  /-- Unreduced Lagrangian system. -/
  unreducedSystem : LagrangianSystem unreducedDegrees
  /-- Boundary data for the unreduced variational problem. -/
  boundary : EndpointBoundaryData unreducedDegrees
  /-- Candidate unreduced path. -/
  unreducedPath : MechanicalPath unreducedDegrees
  /-- Candidate path is stationary for the unreduced action. -/
  unreduced_stationary :
    StationaryActionAt unreducedSystem boundary unreducedPath
  /-- Map from unreduced paths to reduced body velocities. -/
  reductionMap : MechanicalPath unreducedDegrees → ℝ → BodyVector m
  /-- Reduced velocity displayed by the paper or model. -/
  reducedVelocity : ℝ → BodyVector m
  /-- Reduced velocity is the reduction of the unreduced path. -/
  reduction_law : ∀ t : ℝ, reducedVelocity t = reductionMap unreducedPath t
  /-- Reduced Lagrangian on the Lie algebra. -/
  reducedLagrangian : BodyVector m → ℝ → Energy
  /-- Residual of the reduced Euler-Poincare equation. -/
  reducedResidual : ℝ → BodyVector m
  /-- Stationarity has been transferred to the reduced equation boundary. -/
  reduced_equation : ∀ t : ℝ, reducedResidual t = 0

/-- Lie-Poisson Hamiltonian system on the dual algebra in finite coordinates.
This is the reduced Hamiltonian interface needed by rigid-body and ideal-fluid
examples, keeping bracket, coadjoint action, Hamiltonian, and trajectory
equation separate. -/
structure LiePoissonSystem (m : ℕ) where
  /-- Lie-algebra bracket data. -/
  algebra : FiniteLieAlgebraData m
  /-- Coadjoint action in the chosen coordinates. -/
  coadjointAction : BodyVector m → BodyVector m → BodyVector m
  /-- Hamiltonian on the dual algebra. -/
  hamiltonian : BodyVector m → Energy
  /-- Poisson bracket of observables. -/
  poissonBracket : (BodyVector m → ℝ) → (BodyVector m → ℝ) → BodyVector m → ℝ
  /-- The Lie-Poisson bracket is antisymmetric. -/
  poisson_antisymmetric :
    ∀ (f g : BodyVector m → ℝ) (mu : BodyVector m),
      poissonBracket f g mu = -poissonBracket g f mu
  /-- Displayed reduced phase trajectory. -/
  trajectory : ℝ → BodyVector m
  /-- Residual of the Lie-Poisson equation for the displayed trajectory. -/
  liePoissonResidual : ℝ → BodyVector m
  /-- The displayed trajectory solves the reduced Lie-Poisson equation. -/
  lie_poisson_equation : ∀ t : ℝ, liePoissonResidual t = 0

end PhysicsLogic.ClassicalMechanics
