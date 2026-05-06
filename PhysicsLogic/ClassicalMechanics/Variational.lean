import PhysicsLogic.ClassicalMechanics.Hamiltonian

namespace PhysicsLogic.ClassicalMechanics

variable {n : ℕ}

/-- A mechanics path is a time-parametrized curve in configuration space. -/
abbrev MechanicalPath (n : ℕ) := Trajectory n

/-- Fixed-endpoint boundary data for Hamilton's variational principle. -/
structure EndpointBoundaryData (n : ℕ) where
  /-- Initial time. -/
  tInitial : TimeScale
  /-- Final time. -/
  tFinal : TimeScale
  /-- Initial configuration. -/
  qInitial : GeneralizedCoordinates n
  /-- Final configuration. -/
  qFinal : GeneralizedCoordinates n
  /-- The variational interval is oriented forward. -/
  interval_oriented : tInitial.value ≤ tFinal.value

/-- A path satisfies the displayed fixed-endpoint boundary data. -/
structure PathSatisfiesEndpointBoundary
    (boundary : EndpointBoundaryData n) (q : MechanicalPath n) : Prop where
  /-- Initial endpoint law. -/
  initial_eq : q boundary.tInitial.value = boundary.qInitial
  /-- Final endpoint law. -/
  final_eq : q boundary.tFinal.value = boundary.qFinal

/-- An admissible variation for a fixed-endpoint variational problem. -/
structure AdmissibleVariation
    (boundary : EndpointBoundaryData n) (δq : MechanicalPath n) : Prop where
  /-- Variations vanish at the initial endpoint. -/
  initial_zero : δq boundary.tInitial.value = 0
  /-- Variations vanish at the final endpoint. -/
  final_zero : δq boundary.tFinal.value = 0

/-- The path `q + ε δq` used in first-variation statements. -/
noncomputable def variedPath
    (q δq : MechanicalPath n) (ε : ℝ) : MechanicalPath n :=
  fun t i => q t i + ε * δq t i

@[simp] theorem variedPath_zero
    (q δq : MechanicalPath n) : variedPath q δq 0 = q := by
  funext t i
  simp [variedPath]

theorem variedPath_satisfiesEndpointBoundary
    {boundary : EndpointBoundaryData n} {q δq : MechanicalPath n}
    (hq : PathSatisfiesEndpointBoundary boundary q)
    (hδ : AdmissibleVariation boundary δq) (ε : ℝ) :
    PathSatisfiesEndpointBoundary boundary (variedPath q δq ε) := by
  constructor
  · funext i
    simp [variedPath, hq.initial_eq, hδ.initial_zero]
  · funext i
    simp [variedPath, hq.final_eq, hδ.final_zero]

/-- A concrete variational problem: system, boundary data, and candidate path. -/
structure VariationalProblem (n : ℕ) where
  /-- Lagrangian system whose action is varied. -/
  system : LagrangianSystem n
  /-- Fixed endpoint data. -/
  boundary : EndpointBoundaryData n
  /-- Candidate extremal path. -/
  candidate : MechanicalPath n
  /-- Candidate path obeys the endpoint data. -/
  candidate_boundary : PathSatisfiesEndpointBoundary boundary candidate

/-- Stationary action at a path, quantified only over fixed-endpoint
admissible variations. -/
structure StationaryActionAt
    (sys : LagrangianSystem n) (boundary : EndpointBoundaryData n)
    (q : MechanicalPath n) : Prop where
  /-- The candidate path obeys the boundary data. -/
  boundary_law : PathSatisfiesEndpointBoundary boundary q
  /-- First variation of the action vanishes for every admissible variation. -/
  first_variation_zero :
    ∀ δq : MechanicalPath n,
      AdmissibleVariation boundary δq →
        deriv
          (fun ε =>
            (sys.action (variedPath q δq ε) boundary.tInitial boundary.tFinal).value)
          0 = 0

/-- The theorem boundary connecting stationary action to Euler-Lagrange
residuals for a displayed fixed-endpoint problem. -/
structure EulerLagrangeFromStationaryAction
    (sys : LagrangianSystem n) (boundary : EndpointBoundaryData n) : Prop where
  /-- Hamilton's principle is equivalent to vanishing Euler-Lagrange residuals
  for paths satisfying the displayed endpoints. -/
  stationary_iff_residual_zero :
    ∀ q : MechanicalPath n,
      PathSatisfiesEndpointBoundary boundary q →
        (StationaryActionAt sys boundary q ↔ satisfiesAllEulerLagrange sys q)

/-- Regular Legendre-transform data for a Lagrangian system.  This is the
source-aligned bridge boundary: ordinary Hamiltonian mechanics is available
only when the velocity-to-momentum map is explicitly invertible. -/
structure RegularLegendreTransformData (lagSys : LagrangianSystem n) where
  /-- Momentum map `(q,v,t) ↦ p`. -/
  momentumMap :
    GeneralizedCoordinates n → GeneralizedVelocities n → ℝ → GeneralizedMomenta n
  /-- The displayed momentum map agrees with `∂L/∂v`. -/
  momentumMap_eq_canonical :
    ∀ (q : GeneralizedCoordinates n) (v : GeneralizedVelocities n) (t : ℝ) (i : Fin n),
      momentumMap q v t i = canonicalMomentum lagSys q v t i
  /-- Inverse velocity map `(q,p,t) ↦ v`. -/
  velocityFromMomentum :
    GeneralizedCoordinates n → GeneralizedMomenta n → ℝ → GeneralizedVelocities n
  /-- Left inverse law: converting velocity to momentum and back recovers the
  displayed velocity. -/
  velocity_left_inverse :
    ∀ (q : GeneralizedCoordinates n) (v : GeneralizedVelocities n) (t : ℝ),
      velocityFromMomentum q (momentumMap q v t) t = v
  /-- Right inverse law: converting momentum to velocity and back recovers the
  displayed momentum. -/
  momentum_right_inverse :
    ∀ (q : GeneralizedCoordinates n) (p : GeneralizedMomenta n) (t : ℝ),
      momentumMap q (velocityFromMomentum q p t) t = p

/-- A phase-space trajectory is the Legendre lift of a configuration-space
trajectory. -/
structure LegendreLiftTrajectory
    {lagSys : LagrangianSystem n} (legendre : RegularLegendreTransformData lagSys)
    (q : MechanicalPath n) (γ : PhaseSpaceTrajectory n) : Prop where
  /-- The phase-space position agrees with the configuration path. -/
  position_eq : ∀ t, (γ t).1 = q t
  /-- The phase-space momentum is the Legendre momentum of the path velocity. -/
  momentum_eq :
    ∀ t,
      (γ t).2 =
        legendre.momentumMap (q t) (fun i => trajectoryDerivative q t i) t

/-- Source-aligned Lagrangian-Hamiltonian bridge: Hamiltonian mechanics is
obtained from a regular Legendre transform and carries the dynamics-equivalence
theorem as a named boundary. -/
structure LagrangianHamiltonianBridge (n : ℕ) where
  /-- Lagrangian side. -/
  lagSys : LagrangianSystem n
  /-- Hamiltonian side. -/
  hamSys : HamiltonianSystem n
  /-- Regular Legendre-transform data. -/
  legendre : RegularLegendreTransformData lagSys
  /-- Hamiltonian is the Legendre transform of the Lagrangian after solving for
  velocity from momentum. -/
  hamiltonian_eq_legendre :
    ∀ (q : GeneralizedCoordinates n) (p : GeneralizedMomenta n) (t : ℝ),
      hamSys.H q p t =
        (∑ i, p i * legendre.velocityFromMomentum q p t i) -
          lagSys.L q (legendre.velocityFromMomentum q p t) t
  /-- Dynamics equivalence for trajectories related by the displayed Legendre
  lift. -/
  dynamics_equivalence :
    ∀ (q : MechanicalPath n) (γ : PhaseSpaceTrajectory n),
      LegendreLiftTrajectory legendre q γ →
        (satisfiesAllEulerLagrange lagSys q ↔
          satisfiesHamiltonEquations hamSys γ)

theorem RegularLegendreTransformData.velocity_from_momentumMap
    {lagSys : LagrangianSystem n} (legendre : RegularLegendreTransformData lagSys)
    (q : GeneralizedCoordinates n) (v : GeneralizedVelocities n) (t : ℝ) :
    legendre.velocityFromMomentum q (legendre.momentumMap q v t) t = v :=
  legendre.velocity_left_inverse q v t

theorem RegularLegendreTransformData.momentumMap_from_velocity
    {lagSys : LagrangianSystem n} (legendre : RegularLegendreTransformData lagSys)
    (q : GeneralizedCoordinates n) (p : GeneralizedMomenta n) (t : ℝ) :
    legendre.momentumMap q (legendre.velocityFromMomentum q p t) t = p :=
  legendre.momentum_right_inverse q p t

end PhysicsLogic.ClassicalMechanics
