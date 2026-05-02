import PhysicsLogic.FluidMechanics.NavierStokes
import Mathlib.Tactic

/-!
# Planar Stagnation Flow

This module proves a less-reduced exact incompressible Navier-Stokes solution:
the steady planar stagnation field `u = ax`, `v = -ay`, with pressure
`p = -(ρ a^2 / 2)(x^2 + y^2)`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Examples.PlanarStagnationFlow

open PhysicsLogic.FluidMechanics

/-- x-velocity of steady planar stagnation flow. -/
noncomputable def stagnationU (a : ℝ) (x _y : ℝ) : ℝ :=
  a * x

/-- y-velocity of steady planar stagnation flow. -/
noncomputable def stagnationV (a : ℝ) (_x y : ℝ) : ℝ :=
  -a * y

/-- Pressure whose gradient balances the stagnation-flow convective
acceleration. -/
noncomputable def stagnationPressure (ρ a : ℝ) (x y : ℝ) : ℝ :=
  -(ρ * a ^ 2 / 2) * (x ^ 2 + y ^ 2)

/-- The streamwise derivative of `u = ax`. -/
theorem stagnationU_dx (a x y : ℝ) :
    deriv (fun s => stagnationU a s y) x = a := by
  simpa [stagnationU] using
    (deriv_const_mul (𝕜 := ℝ) (x := x) (c := a)
      (d := fun s : ℝ => s) differentiableAt_id)

/-- The transverse derivative of `u = ax` vanishes. -/
theorem stagnationU_dy (a x y : ℝ) :
    deriv (fun s => stagnationU a x s) y = 0 := by
  have hconst : (fun s => stagnationU a x s) = fun _ : ℝ => a * x := by
    funext s
    rfl
  rw [hconst]
  exact deriv_const (x := y) (c := a * x)

/-- The streamwise derivative of `v = -ay` vanishes. -/
theorem stagnationV_dx (a x y : ℝ) :
    deriv (fun s => stagnationV a s y) x = 0 := by
  have hconst : (fun s => stagnationV a s y) = fun _ : ℝ => -a * y := by
    funext s
    rfl
  rw [hconst]
  exact deriv_const (x := x) (c := -a * y)

/-- The transverse derivative of `v = -ay`. -/
theorem stagnationV_dy (a x y : ℝ) :
    deriv (fun s => stagnationV a x s) y = -a := by
  simpa [stagnationV] using
    (deriv_const_mul (𝕜 := ℝ) (x := y) (c := -a)
      (d := fun s : ℝ => s) differentiableAt_id)

/-- x-pressure derivative for the stagnation-flow pressure. -/
example (ρ a x y : ℝ) :
    deriv (fun s => stagnationPressure ρ a s y) x =
      -ρ * a ^ 2 * x := by
  unfold stagnationPressure
  ring_nf
  simp
  ring

/-- y-pressure derivative for the stagnation-flow pressure. -/
example (ρ a x y : ℝ) :
    deriv (fun s => stagnationPressure ρ a x s) y =
      -ρ * a ^ 2 * y := by
  unfold stagnationPressure
  ring_nf
  simp
  ring

/-- The planar stagnation field is incompressible: `∂ₓu + ∂ᵧv = a - a`. -/
example (a x y : ℝ) :
    planarDivergence (stagnationU a) (stagnationV a) x y = 0 := by
  unfold planarDivergence
  rw [stagnationU_dx, stagnationV_dy]
  ring

/-- The x-convective acceleration is `a²x`. -/
example (a x y : ℝ) :
    steadyPlanarConvectiveX (stagnationU a) (stagnationV a) x y =
      a ^ 2 * x := by
  unfold steadyPlanarConvectiveX
  rw [stagnationU_dx, stagnationU_dy]
  unfold stagnationU stagnationV
  ring

/-- The y-convective acceleration is `a²y`. -/
example (a x y : ℝ) :
    steadyPlanarConvectiveY (stagnationU a) (stagnationV a) x y =
      a ^ 2 * y := by
  unfold steadyPlanarConvectiveY
  rw [stagnationV_dx, stagnationV_dy]
  unfold stagnationU stagnationV
  ring

/-- The x-velocity is affine, so its planar Laplacian vanishes. -/
example (a x y : ℝ) :
    planarScalarLaplacian (stagnationU a) x y = 0 := by
  unfold planarScalarLaplacian
  have hx : (fun s => deriv (fun r => stagnationU a r y) s) = fun _ => a := by
    funext s
    exact stagnationU_dx a s y
  have hy : (fun s => deriv (fun r => stagnationU a x r) s) = fun _ => 0 := by
    funext s
    exact stagnationU_dy a x s
  rw [hx, hy]
  simp

/-- The y-velocity is affine, so its planar Laplacian vanishes. -/
example (a x y : ℝ) :
    planarScalarLaplacian (stagnationV a) x y = 0 := by
  unfold planarScalarLaplacian
  have hx : (fun s => deriv (fun r => stagnationV a r y) s) = fun _ => 0 := by
    funext s
    exact stagnationV_dx a s y
  have hy : (fun s => deriv (fun r => stagnationV a x r) s) = fun _ => -a := by
    funext s
    exact stagnationV_dy a x s
  rw [hx, hy]
  simp

/-- The x-momentum residual vanishes: pressure gradient cancels `a²x`, and the
viscous term is zero because `u` is affine. -/
example
    (ρ ν a x y : ℝ) (hρ : ρ ≠ 0) :
    steadyPlanarNSXResidual ρ ν (fun _ _ => 0)
      (stagnationU a) (stagnationV a) (stagnationPressure ρ a) x y = 0 := by
  unfold steadyPlanarNSXResidual
  have h_conv :
      steadyPlanarConvectiveX (stagnationU a) (stagnationV a) x y =
        a ^ 2 * x := by
    unfold steadyPlanarConvectiveX
    rw [stagnationU_dx, stagnationU_dy]
    unfold stagnationU stagnationV
    ring
  have h_pressure :
      deriv (fun s => stagnationPressure ρ a s y) x =
        -ρ * a ^ 2 * x := by
    unfold stagnationPressure
    ring_nf
    simp
    ring
  have h_lap :
      planarScalarLaplacian (stagnationU a) x y = 0 := by
    unfold planarScalarLaplacian
    have hx : (fun s => deriv (fun r => stagnationU a r y) s) = fun _ => a := by
      funext s
      exact stagnationU_dx a s y
    have hy : (fun s => deriv (fun r => stagnationU a x r) s) = fun _ => 0 := by
      funext s
      exact stagnationU_dy a x s
    rw [hx, hy]
    simp
  rw [h_conv, h_pressure, h_lap]
  field_simp [hρ]
  ring

/-- The y-momentum residual vanishes by the same explicit cancellation. -/
example
    (ρ ν a x y : ℝ) (hρ : ρ ≠ 0) :
    steadyPlanarNSYResidual ρ ν (fun _ _ => 0)
      (stagnationU a) (stagnationV a) (stagnationPressure ρ a) x y = 0 := by
  unfold steadyPlanarNSYResidual
  have h_conv :
      steadyPlanarConvectiveY (stagnationU a) (stagnationV a) x y =
        a ^ 2 * y := by
    unfold steadyPlanarConvectiveY
    rw [stagnationV_dx, stagnationV_dy]
    unfold stagnationU stagnationV
    ring
  have h_pressure :
      deriv (fun s => stagnationPressure ρ a x s) y =
        -ρ * a ^ 2 * y := by
    unfold stagnationPressure
    ring_nf
    simp
    ring
  have h_lap :
      planarScalarLaplacian (stagnationV a) x y = 0 := by
    unfold planarScalarLaplacian
    have hx : (fun s => deriv (fun r => stagnationV a r y) s) = fun _ => 0 := by
      funext s
      exact stagnationV_dx a s y
    have hy : (fun s => deriv (fun r => stagnationV a x r) s) = fun _ => -a := by
      funext s
      exact stagnationV_dy a x s
    rw [hx, hy]
    simp
  rw [h_conv, h_pressure, h_lap]
  field_simp [hρ]
  ring

/-- The explicit stagnation field and pressure solve steady planar
incompressible Navier-Stokes with zero body force. -/
example
    (ρ ν a : ℝ) (hρ : 0 < ρ) :
    SatisfiesSteadyPlanarIncompressibleNavierStokes ρ ν
      (fun _ _ => 0) (fun _ _ => 0)
      (stagnationU a) (stagnationV a) (stagnationPressure ρ a) := by
  have h_all :
      ∀ x y,
        planarDivergence (stagnationU a) (stagnationV a) x y = 0 ∧
          steadyPlanarNSXResidual ρ ν (fun _ _ => 0)
            (stagnationU a) (stagnationV a) (stagnationPressure ρ a) x y = 0 ∧
          steadyPlanarNSYResidual ρ ν (fun _ _ => 0)
            (stagnationU a) (stagnationV a) (stagnationPressure ρ a) x y = 0 := by
    intro x y
    have hρ_ne : ρ ≠ 0 := ne_of_gt hρ
    have h_div :
        planarDivergence (stagnationU a) (stagnationV a) x y = 0 := by
      unfold planarDivergence
      rw [stagnationU_dx, stagnationV_dy]
      ring
    have h_conv_x :
        steadyPlanarConvectiveX (stagnationU a) (stagnationV a) x y =
          a ^ 2 * x := by
      unfold steadyPlanarConvectiveX
      rw [stagnationU_dx, stagnationU_dy]
      unfold stagnationU stagnationV
      ring
    have h_conv_y :
        steadyPlanarConvectiveY (stagnationU a) (stagnationV a) x y =
          a ^ 2 * y := by
      unfold steadyPlanarConvectiveY
      rw [stagnationV_dx, stagnationV_dy]
      unfold stagnationU stagnationV
      ring
    have h_pressure_x :
        deriv (fun s => stagnationPressure ρ a s y) x =
          -ρ * a ^ 2 * x := by
      unfold stagnationPressure
      ring_nf
      simp
      ring
    have h_pressure_y :
        deriv (fun s => stagnationPressure ρ a x s) y =
          -ρ * a ^ 2 * y := by
      unfold stagnationPressure
      ring_nf
      simp
      ring
    have h_lap_u :
        planarScalarLaplacian (stagnationU a) x y = 0 := by
      unfold planarScalarLaplacian
      have hx : (fun s => deriv (fun r => stagnationU a r y) s) = fun _ => a := by
        funext s
        exact stagnationU_dx a s y
      have hy : (fun s => deriv (fun r => stagnationU a x r) s) = fun _ => 0 := by
        funext s
        exact stagnationU_dy a x s
      rw [hx, hy]
      simp
    have h_lap_v :
        planarScalarLaplacian (stagnationV a) x y = 0 := by
      unfold planarScalarLaplacian
      have hx : (fun s => deriv (fun r => stagnationV a r y) s) = fun _ => 0 := by
        funext s
        exact stagnationV_dx a s y
      have hy : (fun s => deriv (fun r => stagnationV a x r) s) = fun _ => -a := by
        funext s
        exact stagnationV_dy a x s
      rw [hx, hy]
      simp
    have h_ns_x :
        steadyPlanarNSXResidual ρ ν (fun _ _ => 0)
          (stagnationU a) (stagnationV a) (stagnationPressure ρ a) x y = 0 := by
      unfold steadyPlanarNSXResidual
      rw [h_conv_x, h_pressure_x, h_lap_u]
      field_simp [hρ_ne]
      ring
    have h_ns_y :
        steadyPlanarNSYResidual ρ ν (fun _ _ => 0)
          (stagnationU a) (stagnationV a) (stagnationPressure ρ a) x y = 0 := by
      unfold steadyPlanarNSYResidual
      rw [h_conv_y, h_pressure_y, h_lap_v]
      field_simp [hρ_ne]
      ring
    exact ⟨h_div, h_ns_x, h_ns_y⟩
  exact ⟨
    fun x y => (h_all x y).1,
    fun x y => (h_all x y).2.1,
    fun x y => (h_all x y).2.2⟩

end PhysicsLogic.Examples.PlanarStagnationFlow
