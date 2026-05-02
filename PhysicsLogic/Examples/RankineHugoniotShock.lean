import PhysicsLogic.FluidMechanics.Compressible
import Mathlib.Tactic

/-!
# Rankine-Hugoniot Shock

This module replaces compressible-flow theorem records with a concrete normal
shock calculation.  The downstream velocity is derived from mass-flux
continuity, and the downstream pressure is derived from normal-momentum
continuity.
-/

set_option autoImplicit false

namespace PhysicsLogic.Examples.RankineHugoniotShock

open PhysicsLogic.FluidMechanics

/-- Unit normal in the x-direction. -/
noncomputable def xNormal : Fin 3 → ℝ
  | 0 => 1
  | _ => 0

/-- Velocity vector with only an x-component. -/
noncomputable def xVelocity (u : ℝ) : Fin 3 → ℝ
  | 0 => u
  | _ => 0

/-- Downstream normal velocity forced by the mass-flux jump condition. -/
noncomputable def downstreamVelocityFromMassFlux
    (ρUp ρDown uUp : ℝ) : ℝ :=
  ρUp * uUp / ρDown

/-- Downstream pressure forced by the normal-momentum jump condition once the
downstream velocity has been fixed. -/
noncomputable def downstreamPressureFromMomentum
    (ρUp ρDown pUp uUp uDown : ℝ) : ℝ :=
  pUp + ρUp * uUp ^ 2 - ρDown * uDown ^ 2

/-- The x-axis velocity has normal component equal to its scalar speed. -/
theorem xVelocity_dot_xNormal (u : ℝ) :
    (∑ i : Fin 3, xVelocity u i * xNormal i) = u := by
  have h_components :
      ∀ i : Fin 3, xVelocity u i * xNormal i = if i = 0 then u else 0 := by
    intro i
    fin_cases i <;> simp [xVelocity, xNormal]
  rw [Fin.sum_univ_three]
  simp [h_components]

/-- The downstream velocity definition enforces mass-flux continuity. -/
theorem downstream_mass_flux_eq
    (ρUp ρDown uUp : ℝ) (hρDown : ρDown ≠ 0) :
    ρUp * uUp =
      ρDown * downstreamVelocityFromMassFlux ρUp ρDown uUp := by
  calc
    ρUp * uUp =
        ρDown * (ρUp * uUp / ρDown) := by
      field_simp [hρDown]
    _ = ρDown * downstreamVelocityFromMassFlux ρUp ρDown uUp := by rfl

/-- The downstream pressure definition enforces normal-momentum continuity. -/
theorem downstream_pressure_momentum_eq
    (ρUp ρDown pUp uUp uDown : ℝ) :
    pUp + ρUp * uUp ^ 2 =
      downstreamPressureFromMomentum ρUp ρDown pUp uUp uDown +
        ρDown * uDown ^ 2 := by
  calc
    pUp + ρUp * uUp ^ 2 =
        (pUp + ρUp * uUp ^ 2 - ρDown * uDown ^ 2) +
          ρDown * uDown ^ 2 := by
      ring
    _ = downstreamPressureFromMomentum ρUp ρDown pUp uUp uDown +
        ρDown * uDown ^ 2 := by rfl

/-- A concrete one-dimensional normal shock satisfies the Rankine-Hugoniot mass
and normal-momentum jump conditions by construction of the downstream state. -/
theorem normalShock_rankineHugoniotConditions
    (ρUp ρDown pUp uUp : ℝ) (hρDown : ρDown ≠ 0) :
    rankineHugoniotConditions
      (xVelocity uUp)
      (xVelocity (downstreamVelocityFromMassFlux ρUp ρDown uUp))
      ρUp ρDown pUp
      (downstreamPressureFromMomentum ρUp ρDown pUp uUp
        (downstreamVelocityFromMassFlux ρUp ρDown uUp))
      xNormal := by
  constructor
  · rw [xVelocity_dot_xNormal, xVelocity_dot_xNormal]
    exact downstream_mass_flux_eq ρUp ρDown uUp hρDown
  · rw [xVelocity_dot_xNormal, xVelocity_dot_xNormal]
    exact downstream_pressure_momentum_eq ρUp ρDown pUp uUp
      (downstreamVelocityFromMassFlux ρUp ρDown uUp)

end PhysicsLogic.Examples.RankineHugoniotShock
