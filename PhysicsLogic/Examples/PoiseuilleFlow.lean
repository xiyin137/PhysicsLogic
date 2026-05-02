import PhysicsLogic.FluidMechanics.NavierStokes
import Mathlib.Tactic

/-!
# Poiseuille Flow

This file is the first theorem-bearing FluidMechanics canonical instance.  It
proves the steady pipe-flow Navier-Stokes balance for the explicit parabolic
Poiseuille axial velocity profile.
-/

set_option autoImplicit false

namespace PhysicsLogic.Examples.PoiseuilleFlow

open PhysicsLogic.FluidMechanics

/-- Steady laminar pipe-flow axial velocity
`u(r) = (ΔP / (4 μ L)) (R² - r²)`. -/
noncomputable def poiseuilleAxialVelocity (R ΔP μ L : ℝ) (r : ℝ) : ℝ :=
  (ΔP / (4 * μ * L)) * (R ^ 2 - r ^ 2)

/-- Constant pressure gradient `dp/dz = -ΔP/L` along a pipe of length `L`. -/
noncomputable def poiseuillePressureGradient (ΔP L : ℝ) : ℝ :=
  -ΔP / L

/-- The radial derivative of the Poiseuille parabolic profile. -/
example (R ΔP μ L r : ℝ) :
    deriv (poiseuilleAxialVelocity R ΔP μ L) r =
      -(ΔP * r) / (2 * μ * L) := by
  unfold poiseuilleAxialVelocity
  ring_nf
  simp
  ring_nf

/-- The derivative of `r u'(r)`, the numerator in the cylindrical radial
Laplacian. -/
example (R ΔP μ L r : ℝ) :
    deriv (fun s => s * deriv (poiseuilleAxialVelocity R ΔP μ L) s) r =
      -ΔP * r / (μ * L) := by
  have h_deriv (s : ℝ) :
      deriv (poiseuilleAxialVelocity R ΔP μ L) s =
        -(ΔP * s) / (2 * μ * L) := by
    unfold poiseuilleAxialVelocity
    ring_nf
    simp
    ring
  simp [h_deriv]
  ring_nf
  simp
  ring_nf

/-- The cylindrical radial Laplacian of the Poiseuille profile is the constant
required by the pressure gradient.  The statement is made away from the pipe
axis, where the cylindrical expression has the explicit `1/r` factor. -/
example
    (R ΔP μ L r : ℝ) (hr : r ≠ 0) :
    cylindricalRadialLaplacian (poiseuilleAxialVelocity R ΔP μ L) r =
      -ΔP / (μ * L) := by
  unfold cylindricalRadialLaplacian
  have h_radial :
      deriv (fun s => s * deriv (poiseuilleAxialVelocity R ΔP μ L) s) r =
        -ΔP * r / (μ * L) := by
    have h_deriv (s : ℝ) :
        deriv (poiseuilleAxialVelocity R ΔP μ L) s =
          -(ΔP * s) / (2 * μ * L) := by
      unfold poiseuilleAxialVelocity
      ring_nf
      simp
      ring
    simp [h_deriv]
    ring_nf
    simp
    ring_nf
  rw [h_radial]
  field_simp [hr]

/-- The parabolic profile vanishes at the pipe wall. -/
example (R ΔP μ L : ℝ) :
    poiseuilleAxialVelocity R ΔP μ L R = 0 := by
  unfold poiseuilleAxialVelocity
  ring

/-- The symmetric wall point also has zero axial velocity. -/
example (R ΔP μ L : ℝ) :
    poiseuilleAxialVelocity R ΔP μ L (-R) = 0 := by
  unfold poiseuilleAxialVelocity
  ring

/-- The centerline derivative vanishes by symmetry. -/
example (R ΔP μ L : ℝ) :
    deriv (poiseuilleAxialVelocity R ΔP μ L) 0 = 0 := by
  unfold poiseuilleAxialVelocity
  ring_nf
  simp

/-- Primitive for the cylindrical volumetric flux integrand
`2π r u(r)` of the Poiseuille profile.  Evaluating this primitive from the
axis to the wall gives the Hagen-Poiseuille flow-rate law. -/
noncomputable def poiseuilleVolumetricFluxPrimitive
    (R ΔP μ L : ℝ) (r : ℝ) : ℝ :=
  (Real.pi * ΔP / (2 * μ * L)) * (R ^ 2 * r ^ 2 / 2 - r ^ 4 / 4)

/-- The derivative of the flux primitive is the cylindrical flux density
`2π r u(r)`. -/
example (R ΔP μ L r : ℝ) :
    deriv (poiseuilleVolumetricFluxPrimitive R ΔP μ L) r =
      2 * Real.pi * r * poiseuilleAxialVelocity R ΔP μ L r := by
  unfold poiseuilleVolumetricFluxPrimitive poiseuilleAxialVelocity
  ring_nf
  norm_num
  ring_nf

/-- Evaluating the flux primitive at the wall gives the Hagen-Poiseuille
volumetric flow rate `π ΔP R^4 / (8 μ L)`. -/
example (R ΔP μ L : ℝ) :
    poiseuilleVolumetricFluxPrimitive R ΔP μ L R -
        poiseuilleVolumetricFluxPrimitive R ΔP μ L 0 =
      Real.pi * ΔP * R ^ 4 / (8 * μ * L) := by
  unfold poiseuilleVolumetricFluxPrimitive
  ring

/-- Poiseuille's parabolic profile satisfies the steady, pressure-driven,
axisymmetric axial Navier-Stokes balance in the pipe interior. -/
theorem poiseuille_satisfies_steady_pipe_axial_navier_stokes
    (R ΔP μ L : ℝ) (_hR : 0 < R) (hμ : 0 < μ) (_hL : 0 < L) :
    SatisfiesSteadyPipeAxialNavierStokes
      (poiseuillePressureGradient ΔP L) μ 0
      (poiseuilleAxialVelocity R ΔP μ L) 0 R := by
  constructor
  intro r h_inner _h_outer
  have h_lap :
      cylindricalRadialLaplacian (poiseuilleAxialVelocity R ΔP μ L) r =
        (poiseuillePressureGradient ΔP L - 0) / μ := by
    calc
      cylindricalRadialLaplacian (poiseuilleAxialVelocity R ΔP μ L) r =
          -ΔP / (μ * L) :=
        by
          unfold cylindricalRadialLaplacian
          have h_radial :
              deriv
                  (fun s =>
                    s * deriv (poiseuilleAxialVelocity R ΔP μ L) s) r =
                -ΔP * r / (μ * L) := by
            have h_deriv (s : ℝ) :
                deriv (poiseuilleAxialVelocity R ΔP μ L) s =
                  -(ΔP * s) / (2 * μ * L) := by
              unfold poiseuilleAxialVelocity
              ring_nf
              simp
              ring
            simp [h_deriv]
            ring_nf
            simp
            ring_nf
          rw [h_radial]
          field_simp [ne_of_gt h_inner]
      _ = (poiseuillePressureGradient ΔP L - 0) / μ := by
        unfold poiseuillePressureGradient
        field_simp [ne_of_gt hμ]
        ring
  unfold steadyPipeAxialResidual
  rw [h_lap]
  field_simp [ne_of_gt hμ]
  ring

end PhysicsLogic.Examples.PoiseuilleFlow
