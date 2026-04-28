import PhysicsLogic.FluidMechanics.Basic
import PhysicsLogic.FluidMechanics.Conservation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

namespace PhysicsLogic.FluidMechanics

set_option autoImplicit false

/- ============= NAVIER-STOKES EQUATIONS ============= -/

variable (ops : DifferentialOperators)
variable (md : MaterialDerivative ops)

/-- Incompressible Navier-Stokes: ∇·v = 0, Dv/Dt = -(1/ρ)∇p + ν∇²v + f -/
structure NavierStokesIncompressible
  (ρ : ℝ)
  (ν : ℝ)
  (v : VelocityField)
  (p : PressureField)
  (f : VectorField3D) : Prop where
  incompressibility : isIncompressible ops v
  momentum : ∀ x t i,
    md.materialDerivativeVector v v x t i =
    -(1/ρ) * ops.gradient p x t i +
    ν * ops.vectorLaplacian v x t i +
    f x t i

/-- Compressible Navier-Stokes equations -/
structure NavierStokesCompressible
  (cr : ConstitutiveRelations ops)
  (ρ : DensityField)
  (v : VelocityField)
  (p : PressureField)
  (T : TemperatureField)
  (e : ScalarField)
  (μ : ℝ)
  (lam : ℝ)
  (k : ℝ)
  (f : VectorField3D)
  (Q : ScalarField) : Prop where
  continuity : satisfiesContinuity ops md ρ v
  momentum : satisfiesMomentumEquation ops md ρ v (newtonianStressTensor cr p v μ lam) f
  energy : satisfiesEnergyEquation ops md ρ e v (fourierHeatFlux ops k T)
           (newtonianStressTensor cr p v μ lam) Q
  eos : p = cr.equationOfState ρ T

/- ============= CYLINDRICAL PIPE REDUCTION ============= -/

/-- Radial part of the scalar cylindrical Laplacian for an axisymmetric axial
velocity profile `u(r)`: `(1 / r) d/dr (r du/dr)`.

This is the exact differential operator used by the steady pressure-driven
pipe-flow reduction of the incompressible Navier-Stokes equation away from the
axis `r = 0`. -/
noncomputable def cylindricalRadialLaplacian (u : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (fun s => s * deriv u s) r / r

/-- Axial residual of the steady pressure-driven pipe Navier-Stokes balance
`0 = -dp/dz + μ (1/r)d/dr(r du/dr) + f_z`. -/
noncomputable def steadyPipeAxialResidual
    (pressureGradient μ axialForce : ℝ) (u : ℝ → ℝ) (r : ℝ) : ℝ :=
  -pressureGradient + μ * cylindricalRadialLaplacian u r + axialForce

/-- The one-dimensional cylindrical axial balance obtained from steady,
axisymmetric, fully developed, incompressible pipe flow.  The domain is an
annulus `innerRadius < r < outerRadius`; the ordinary pipe case uses
`innerRadius = 0`, with the theorem applied only away from the axis. -/
def SatisfiesSteadyPipeAxialNavierStokes
    (pressureGradient μ axialForce : ℝ) (u : ℝ → ℝ)
    (innerRadius outerRadius : ℝ) : Prop :=
  ∀ r, innerRadius < r -> r < outerRadius ->
    steadyPipeAxialResidual pressureGradient μ axialForce u r = 0

/-- If the cylindrical radial Laplacian has the value forced by pressure
gradient and axial body force, the reduced steady axial Navier-Stokes residual
vanishes. -/
theorem steadyPipeAxialResidual_zero_of_laplacian_eq
    {pressureGradient μ axialForce : ℝ} {u : ℝ → ℝ} {r : ℝ}
    (h_lap :
      cylindricalRadialLaplacian u r = (pressureGradient - axialForce) / μ)
    (hμ : μ ≠ 0) :
    steadyPipeAxialResidual pressureGradient μ axialForce u r = 0 := by
  unfold steadyPipeAxialResidual
  rw [h_lap]
  field_simp [hμ]
  ring

/- ============= PLANAR SHEAR REDUCTION ============= -/

/-- One-dimensional planar Laplacian for a streamwise velocity profile `u(y)`:
`d²u/dy²`.  This is the reduced viscous term for steady parallel shear flows. -/
noncomputable def planarShearLaplacian (u : ℝ → ℝ) (y : ℝ) : ℝ :=
  deriv (deriv u) y

/-- Streamwise residual of the steady planar shear Navier-Stokes balance
`0 = -dp/dx + μ d²u/dy² + f_x`. -/
noncomputable def steadyPlanarShearResidual
    (pressureGradient μ streamwiseForce : ℝ) (u : ℝ → ℝ) (y : ℝ) : ℝ :=
  -pressureGradient + μ * planarShearLaplacian u y + streamwiseForce

/-- The one-dimensional planar shear balance obtained from steady, fully
developed, incompressible flow between parallel plates. -/
def SatisfiesSteadyPlanarShearNavierStokes
    (pressureGradient μ streamwiseForce : ℝ) (u : ℝ → ℝ)
    (lowerWall upperWall : ℝ) : Prop :=
  ∀ y, lowerWall < y -> y < upperWall ->
    steadyPlanarShearResidual pressureGradient μ streamwiseForce u y = 0

/-- If the viscous term balances pressure gradient and body force, the reduced
steady planar shear residual vanishes. -/
theorem steadyPlanarShearResidual_zero_of_viscous_balance
    {pressureGradient μ streamwiseForce : ℝ} {u : ℝ → ℝ} {y : ℝ}
    (h_balance :
      μ * planarShearLaplacian u y = pressureGradient - streamwiseForce) :
    steadyPlanarShearResidual pressureGradient μ streamwiseForce u y = 0 := by
  unfold steadyPlanarShearResidual
  rw [h_balance]
  ring

/- ============= EXACT SOLUTIONS ============= -/

/-- Taylor-Green vortex: prototype for studying transition to turbulence -/
noncomputable def taylorGreenVortex (A ν : ℝ) : VelocityField :=
  fun x t i =>
    match i with
    | 0 => A * Real.sin (x 0) * Real.cos (x 1) * Real.cos (x 2) * Real.exp (-3 * ν * t)
    | 1 => -A * Real.cos (x 0) * Real.sin (x 1) * Real.cos (x 2) * Real.exp (-3 * ν * t)
    | 2 => 0

/-- Structure for exact Navier-Stokes solutions -/
structure ExactNSSolutions (ops : DifferentialOperators) (md : MaterialDerivative ops) where
  /-- Taylor-Green vortex is incompressible -/
  taylor_green_incompressible : ∀ (A ν : ℝ),
    isIncompressible ops (taylorGreenVortex A ν)
  /-- Taylor-Green vortex satisfies Navier-Stokes (with zero forcing) -/
  taylor_green_navier_stokes : ∀ (A ν ρ : ℝ),
    ν > 0 → ρ > 0 →
    ∃ (p : PressureField),
      NavierStokesIncompressible ops md ρ ν (taylorGreenVortex A ν) p (fun _ _ _ => 0)

end PhysicsLogic.FluidMechanics
