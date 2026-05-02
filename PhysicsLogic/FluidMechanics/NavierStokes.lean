import PhysicsLogic.FluidMechanics.Basic
import PhysicsLogic.FluidMechanics.Conservation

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
structure SatisfiesSteadyPipeAxialNavierStokes
    (pressureGradient μ axialForce : ℝ) (u : ℝ → ℝ)
    (innerRadius outerRadius : ℝ) : Prop where
  axial_residual_zero :
    ∀ r, innerRadius < r -> r < outerRadius ->
      steadyPipeAxialResidual pressureGradient μ axialForce u r = 0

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
structure SatisfiesSteadyPlanarShearNavierStokes
    (pressureGradient μ streamwiseForce : ℝ) (u : ℝ → ℝ)
    (lowerWall upperWall : ℝ) : Prop where
  shear_residual_zero :
    ∀ y, lowerWall < y -> y < upperWall ->
      steadyPlanarShearResidual pressureGradient μ streamwiseForce u y = 0

/- ============= PLANAR INCOMPRESSIBLE RESIDUALS ============= -/

/-- Divergence of a two-dimensional planar velocity field `(u(x,y), v(x,y))`. -/
noncomputable def planarDivergence
    (u v : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun s => u s y) x + deriv (fun s => v x s) y

/-- The x-component `(u∂ₓ + v∂ᵧ)u` of steady planar convective acceleration. -/
noncomputable def steadyPlanarConvectiveX
    (u v : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  u x y * deriv (fun s => u s y) x +
    v x y * deriv (fun s => u x s) y

/-- The y-component `(u∂ₓ + v∂ᵧ)v` of steady planar convective acceleration. -/
noncomputable def steadyPlanarConvectiveY
    (u v : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  u x y * deriv (fun s => v s y) x +
    v x y * deriv (fun s => v x s) y

/-- Two-dimensional scalar Laplacian `∂ₓₓ w + ∂ᵧᵧ w`. -/
noncomputable def planarScalarLaplacian
    (w : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun s => deriv (fun r => w r y) s) x +
    deriv (fun s => deriv (fun r => w x r) s) y

/-- Residual of the x-momentum equation
`(u∂ₓ+v∂ᵧ)u = -(1/ρ)∂ₓp + νΔu + fₓ`. -/
noncomputable def steadyPlanarNSXResidual
    (ρ ν : ℝ) (fx : ℝ → ℝ → ℝ)
    (u v : ℝ → ℝ → ℝ) (p : ℝ → ℝ → ℝ)
    (x y : ℝ) : ℝ :=
  steadyPlanarConvectiveX u v x y +
    (1 / ρ) * deriv (fun s => p s y) x -
    ν * planarScalarLaplacian u x y -
    fx x y

/-- Residual of the y-momentum equation
`(u∂ₓ+v∂ᵧ)v = -(1/ρ)∂ᵧp + νΔv + fᵧ`. -/
noncomputable def steadyPlanarNSYResidual
    (ρ ν : ℝ) (fy : ℝ → ℝ → ℝ)
    (u v : ℝ → ℝ → ℝ) (p : ℝ → ℝ → ℝ)
    (x y : ℝ) : ℝ :=
  steadyPlanarConvectiveY u v x y +
    (1 / ρ) * deriv (fun s => p x s) y -
    ν * planarScalarLaplacian v x y -
    fy x y

/-- Steady two-dimensional incompressible Navier-Stokes equations in residual
form for a planar velocity `(u,v)`, pressure `p`, viscosity `ν`, density `ρ`,
and body force `(fx,fy)`. -/
structure SatisfiesSteadyPlanarIncompressibleNavierStokes
    (ρ ν : ℝ) (fx fy : ℝ → ℝ → ℝ)
    (u v : ℝ → ℝ → ℝ) (p : ℝ → ℝ → ℝ) : Prop where
  divergence_zero : ∀ x y, planarDivergence u v x y = 0
  x_momentum_residual_zero :
    ∀ x y, steadyPlanarNSXResidual ρ ν fx u v p x y = 0
  y_momentum_residual_zero :
    ∀ x y, steadyPlanarNSYResidual ρ ν fy u v p x y = 0

end PhysicsLogic.FluidMechanics
