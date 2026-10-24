import PhysicsLogic.Framework.SelfGravitatingEquilibriumMassLimit

/-!
# Independent Nonuniform Newtonian Fluid Sphere

In units with G=1, the prescribed matter interior is 0 < r < 1 and
rho(r)=2-r^2. Enclosed mass and hydrostatic pressure are actual polynomial
functions. This tests the public radial-mass API without importing either
stellar paper or a production countermodel. No degenerate EOS, relativistic
solution, mass limit, or stability conclusion is asserted.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogicConsumer.StellarHydrostatics

open PhysicsLogic.Framework

def sphere : SphericalMassProfile where
  enclosedMass := fun radius => (8 * Real.pi / 3) * radius ^ 3 - (4 * Real.pi / 5) * radius ^ 5
  gravitationalSourceDensity := fun radius => 2 - radius ^ 2

def pressure (radius : Real) : Real :=
  (8 * Real.pi / 3) * (1 - radius ^ 2) -
    (16 * Real.pi / 15) * (1 - radius ^ 4) +
      (2 * Real.pi / 15) * (1 - radius ^ 6)

theorem sphere_has_actual_radial_mass_balance (radius : Real) : sphere.MassBalanceAt radius := by
  change HasDerivAt (fun coordinate : Real =>
    (8 * Real.pi / 3) * coordinate ^ 3 - (4 * Real.pi / 5) * coordinate ^ 5)
    (4 * Real.pi * radius ^ 2 * (2 - radius ^ 2)) radius
  convert (((hasDerivAt_id radius).pow 3).const_mul (8 * Real.pi / 3)).sub
    (((hasDerivAt_id radius).pow 5).const_mul (4 * Real.pi / 5)) using 1
  dsimp
  ring

theorem density_is_positive_in_the_matter_interior (radius : Real)
    (positive : 0 < radius) (interior : radius < 1) :
    0 < sphere.gravitationalSourceDensity radius := by
  change 0 < 2 - radius ^ 2
  nlinarith

theorem the_library_exhibits_growing_enclosed_mass (radius : Real)
    (positive : 0 < radius) (interior : radius < 1) :
    sphere.NonvacuousMassGrowthAt radius :=
  sphere.positive_source_and_mass_balance_give_mass_growth radius positive
    (density_is_positive_in_the_matter_interior radius positive interior)
    (sphere_has_actual_radial_mass_balance radius)

theorem the_library_recovers_declining_density_from_actual_mass (radius : Real)
    (positive : 0 < radius) :
    2 - radius ^ 2 = deriv sphere.enclosedMass radius / (4 * Real.pi * radius ^ 2) :=
  sphere.actual_mass_gradient_recovers_gravitational_source radius positive
    (sphere_has_actual_radial_mass_balance radius)

theorem the_library_rejects_alternative_density_for_the_same_mass
    (alternative : SphericalMassProfile) (sameMass : alternative.enclosedMass = sphere.enclosedMass)
    (radius : Real) (positive : 0 < radius) (balance : alternative.MassBalanceAt radius) :
    alternative.gravitationalSourceDensity radius = 2 - radius ^ 2 :=
  alternative.same_mass_profile_cannot_have_two_gravitational_sources sphere sameMass radius positive
    balance (sphere_has_actual_radial_mass_balance radius)

theorem the_library_excludes_spatially_constant_mass (mass : Real) :
    sphere.enclosedMass ≠ fun _ => mass :=
  sphere.nonvacuous_mass_growth_excludes_constant_mass (1 / 2)
    (the_library_exhibits_growing_enclosed_mass (1 / 2) (by norm_num) (by norm_num)) mass

theorem pressure_has_actual_newtonian_gradient (radius : Real) (_positive : 0 < radius) :
    HasDerivAt pressure
      (-(sphere.enclosedMass radius * sphere.gravitationalSourceDensity radius) / radius ^ 2) radius := by
  have quadratic := (hasDerivAt_const radius (1 : Real)).sub ((hasDerivAt_id radius).pow 2)
  have quartic := (hasDerivAt_const radius (1 : Real)).sub ((hasDerivAt_id radius).pow 4)
  have sextic := (hasDerivAt_const radius (1 : Real)).sub ((hasDerivAt_id radius).pow 6)
  convert ((quadratic.const_mul (8 * Real.pi / 3)).sub
    (quartic.const_mul (16 * Real.pi / 15))).add (sextic.const_mul (2 * Real.pi / 15)) using 1
  dsimp [sphere]
  field_simp [ne_of_gt _positive]
  ring

theorem pressure_is_positive_in_the_matter_interior (radius : Real)
    (positive : 0 < radius) (interior : radius < 1) : 0 < pressure radius := by
  have factorization : pressure radius =
      (Real.pi / 15) * (1 - radius ^ 2) * (26 - 14 * radius ^ 2 + 2 * radius ^ 4) := by
    unfold pressure
    ring
  rw [factorization]
  have radialFactor : 0 < 1 - radius ^ 2 := by nlinarith
  have matterFactor : 0 < 26 - 14 * radius ^ 2 + 2 * radius ^ 4 := by
    nlinarith [pow_nonneg (le_of_lt positive) 4]
  exact mul_pos (mul_pos (div_pos Real.pi_pos (by norm_num)) radialFactor) matterFactor

theorem surface_pressure_vanishes : pressure 1 = 0 := by
  simp only [pressure, one_pow, sub_self, mul_zero, add_zero]

theorem the_regular_center_has_positive_density_but_zero_mass_gradient :
    sphere.gravitationalSourceDensity 0 = 2 ∧ deriv sphere.enclosedMass 0 = 0 := by
  constructor
  · norm_num [sphere]
    rfl
  · rw [(sphere_has_actual_radial_mass_balance 0).deriv]
    norm_num

theorem half_radius_has_computed_mass_density_and_gradient :
    sphere.enclosedMass (1 / 2) = 37 * Real.pi / 120 ∧
      sphere.gravitationalSourceDensity (1 / 2) = 7 / 4 ∧
      deriv sphere.enclosedMass (1 / 2) = 7 * Real.pi / 4 := by
  rw [(sphere_has_actual_radial_mass_balance (1 / 2)).deriv]
  dsimp [sphere]
  constructor
  · ring
  constructor
  · norm_num
  · ring

theorem the_polynomial_extension_is_not_physical_matter_at_radius_two :
    ¬sphere.NonvacuousMassGrowthAt 2 := by
  intro growth
  have positive := growth.2.1
  norm_num [sphere] at positive

end PhysicsLogicConsumer.StellarHydrostatics
