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

/-- The first derivative of the Couette profile is the constant shear rate. -/
theorem couetteVelocity_deriv (U h y : ℝ) :
    deriv (couetteVelocity U h) y = U / h := by
  simpa [couetteVelocity] using
    (deriv_const_mul (𝕜 := ℝ) (x := y) (c := U / h)
      (d := fun z : ℝ => z) differentiableAt_id)

/-- The planar shear Laplacian of the linear Couette profile vanishes. -/
theorem couetteVelocity_planarShearLaplacian_zero (U h y : ℝ) :
    planarShearLaplacian (couetteVelocity U h) y = 0 := by
  unfold planarShearLaplacian
  rw [funext (couetteVelocity_deriv U h)]
  simp

/-- The Couette profile matches the stationary lower plate and the moving upper
plate. -/
theorem couetteVelocity_plate_values (U h : ℝ) (hh : h ≠ 0) :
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
  intro y _h_lower _h_upper
  exact steadyPlanarShearResidual_zero_of_viscous_balance
    (by
      rw [couetteVelocity_planarShearLaplacian_zero]
      ring)

end PhysicsLogic.Examples.CouetteFlow
