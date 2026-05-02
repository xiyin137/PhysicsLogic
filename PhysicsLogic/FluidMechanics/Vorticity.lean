import PhysicsLogic.FluidMechanics.Basic
import PhysicsLogic.FluidMechanics.Conservation

namespace PhysicsLogic.FluidMechanics

set_option autoImplicit false

/- ============= VORTICITY DYNAMICS ============= -/

variable (ops : DifferentialOperators)
variable (md : MaterialDerivative ops)

/-- Vorticity transport for incompressible flow: Dω/Dt = ω·∇v + ν∇²ω. -/
structure VorticityTransportEquation
  (v : VelocityField)
  (ν : ℝ) : Prop where
  incompressible : isIncompressible ops v
  transport_law :
    let ω := vorticity ops v
    ∀ x t i, md.materialDerivativeVector v ω x t i =
             (∑ j : Fin 3, ω x t j * ops.gradient (fun y s => v y s i) x t j) +
             ν * ops.vectorLaplacian ω x t i

/-- Scalar vorticity of a two-dimensional planar velocity field:
`ω = ∂ₓv - ∂ᵧu`. -/
noncomputable def planarScalarVorticity
    (u v : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun s => v s y) x - deriv (fun s => u x s) y

/-- Inviscid planar vorticity-advection residual `(u∂ₓ+v∂ᵧ)ω`.  A concrete
steady Euler example with zero scalar vorticity should prove this residual
vanishes by differentiating the displayed velocity field. -/
noncomputable def planarVorticityAdvectionResidual
    (u v ω : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  u x y * deriv (fun s => ω s y) x +
    v x y * deriv (fun s => ω x s) y

end PhysicsLogic.FluidMechanics
