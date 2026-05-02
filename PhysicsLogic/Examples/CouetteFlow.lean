import PhysicsLogic.FluidMechanics.NavierStokes
import Mathlib.Tactic

/-!
# Couette Flow

This module adds a second theorem-bearing exact-solution load test for the
FluidMechanics lane: steady planar Couette flow between plates.
-/

set_option autoImplicit false

namespace PhysicsLogic.Examples.CouetteFlow

open PhysicsLogic.FluidMechanics

/-- Steady planar Couette velocity profile `u(y) = (U / h) y`. -/
noncomputable def couetteVelocity (U h : ℝ) (y : ℝ) : ℝ :=
  (U / h) * y

/-- The Couette profile matches the stationary lower plate and the moving upper
plate.  This boundary-value calculation is a local smoke check; the public
physics result below is the Navier-Stokes balance. -/
example (U h : ℝ) (hh : h ≠ 0) :
    couetteVelocity U h 0 = 0 ∧ couetteVelocity U h h = U := by
  constructor
  · simp [couetteVelocity]
  · unfold couetteVelocity
    field_simp [hh]

/-- The linear Couette profile satisfies the steady planar shear Navier-Stokes
balance with no pressure gradient and no body force. -/
theorem couette_satisfies_steady_planar_shear_navier_stokes
    (U h μ : ℝ) (_hh : 0 < h) :
    SatisfiesSteadyPlanarShearNavierStokes
      0 μ 0 (couetteVelocity U h) 0 h := by
  constructor
  intro y _h_lower _h_upper
  unfold steadyPlanarShearResidual
  have h_deriv (z : ℝ) :
      deriv (couetteVelocity U h) z = U / h := by
    simpa [couetteVelocity] using
      (deriv_const_mul (𝕜 := ℝ) (x := z) (c := U / h)
        (d := fun z : ℝ => z) differentiableAt_id)
  have h_laplacian :
      planarShearLaplacian (couetteVelocity U h) y = 0 := by
    unfold planarShearLaplacian
    rw [funext h_deriv]
    simp
  rw [h_laplacian]
  ring

end PhysicsLogic.Examples.CouetteFlow
