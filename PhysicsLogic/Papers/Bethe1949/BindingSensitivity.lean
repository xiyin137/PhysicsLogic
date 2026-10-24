import PhysicsLogic.Framework.EffectiveRangeBoundStateExtraction
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Binding-Energy Sensitivity and the Printed Radius Formula

Bethe 1949, p. 38 (2), p. 40 (20a), and p. 41 (25)-(27).
Equation (25) prints a plus sign in the first-order change of 1/gamma.
At fixed nucleon mass and hbar, (2) and (20a) instead require a negative
radius derivative. Both readings are retained below. The incompatibility
is conditional on those fixed constants; it is not an author-approved erratum.

The nominal decimal values are source readouts in units of 10^-13 cm, not
exact physical constants. The source's first-order uncertainty formulas are
not asserted as exact finite-change laws or as rigorous error enclosures.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Bethe1949.BindingSensitivity

open PhysicsLogic.Framework Filter
open scoped Topology

noncomputable section

/-- Literal first-order profile printed in (25), including its plus sign. -/
def printedRadius (baseline change : Real) : Real := baseline * (1 + change / 2)

/-- Positive radius from (2) and (20a), with the mass and hbar held fixed. -/
def kinematicRadius (baseline change : Real) : Real := baseline / Real.sqrt (1 + change)

/-- Dividing the energy-radius relation by the baseline binding energy. -/
def normalizedBindingInvariant (radius : Real → Real) (change : Real) : Real :=
  (1 + change) * radius change ^ 2

/-- Literal affine readout in (27), in units of 10^-13 cm. -/
def printedTripletRange (bindingChange freeCrossSectionChange paraChange : Real) : Real :=
  156 / 100 + 27 / 10 * bindingChange + 5 * freeCrossSectionChange - 3 / 2 * paraChange

/-- The source's positive binding energy is minus the shared bound-state
energy. Here the reduced mass is half the nucleon mass in (2). -/
theorem the_actual_bound_energy_fixes_the_energy_radius_product
    (hbar reducedMass radius : Real) (mass : 0 < reducedMass) (nonzero : radius ≠ 0) :
    (-NeutralBoundState.bindingEnergy hbar reducedMass radius⁻¹) * radius ^ 2 =
      hbar ^ 2 / (2 * reducedMass) := by
  unfold NeutralBoundState.bindingEnergy
  field_simp [mass.ne', nonzero]

theorem the_same_mass_and_hbar_give_the_normalized_binding_invariant
    (radius : Real → Real) (hbar reducedMass baselineEnergy baseline change : Real)
    (mass : 0 < reducedMass) (energy : 0 < baselineEnergy)
    (baselinePositive : 0 < baseline) (radiusPositive : 0 < radius change)
    (reference : -NeutralBoundState.bindingEnergy hbar reducedMass baseline⁻¹ = baselineEnergy)
    (changed : -NeutralBoundState.bindingEnergy hbar reducedMass (radius change)⁻¹ =
      baselineEnergy * (1 + change)) :
    normalizedBindingInvariant radius change = baseline ^ 2 := by
  have first := the_actual_bound_energy_fixes_the_energy_radius_product
    hbar reducedMass baseline mass baselinePositive.ne'
  have second := the_actual_bound_energy_fixes_the_energy_radius_product
    hbar reducedMass (radius change) mass radiusPositive.ne'
  rw [reference] at first
  rw [changed] at second
  have product : baselineEnergy *
      (normalizedBindingInvariant radius change - baseline ^ 2) = 0 := by
    unfold normalizedBindingInvariant
    nlinarith [first, second]
  exact sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_left energy.ne')

theorem the_positive_energy_change_retains_the_fixed_mass_invariant
    (baseline change : Real) (positiveEnergy : 0 < 1 + change) :
    normalizedBindingInvariant (kinematicRadius baseline) change = baseline ^ 2 := by
  unfold normalizedBindingInvariant kinematicRadius
  rw [div_pow, Real.sq_sqrt positiveEnergy.le]
  field_simp

theorem the_printed_radius_has_positive_relative_sensitivity (baseline : Real) :
    HasDerivAt (printedRadius baseline) (baseline / 2) 0 := by
  convert ((((hasDerivAt_id (0 : Real)).div_const 2).const_add 1).const_mul baseline) using 1
  simp [div_eq_mul_inv]

theorem the_fixed_mass_radius_has_negative_relative_sensitivity (baseline : Real) :
    HasDerivAt (kinematicRadius baseline) (-baseline / 2) 0 := by
  have root : HasDerivAt (fun change : Real => Real.sqrt (1 + change)) (1 / 2) 0 := by
    simpa using ((hasDerivAt_id (0 : Real)).const_add 1).sqrt (by norm_num)
  convert (root.inv (by norm_num)).const_mul baseline using 1
  simp [div_eq_mul_inv]

theorem the_binding_invariant_retains_both_energy_and_radius_derivatives
    (radius : Real → Real) (baseline slope : Real)
    (origin : radius 0 = baseline) (derivative : HasDerivAt radius slope 0) :
    HasDerivAt (normalizedBindingInvariant radius) (baseline ^ 2 + 2 * baseline * slope) 0 := by
  convert (((hasDerivAt_id (0 : Real)).const_add 1).mul (derivative.pow 2)) using 1
  simp [origin]

/-- This conclusion uses the local fixed-mass relation, not a chosen formula
for the radius. It therefore tests the first-order reading of (25). -/
theorem a_local_fixed_mass_binding_law_requires_negative_radius_slope
    (radius : Real → Real) (baseline slope : Real) (positive : 0 < baseline)
    (origin : radius 0 = baseline) (derivative : HasDerivAt radius slope 0)
    (binding : ∀ᶠ change in 𝓝 (0 : Real),
      normalizedBindingInvariant radius change = baseline ^ 2) :
    slope = -baseline / 2 := by
  have constant : HasDerivAt (normalizedBindingInvariant radius) 0 0 :=
    (hasDerivAt_const (0 : Real) (baseline ^ 2)).congr_of_eventuallyEq binding
  have same := (the_binding_invariant_retains_both_energy_and_radius_derivatives
    radius baseline slope origin derivative).unique constant
  have product : baseline * (baseline + 2 * slope) = 0 := by nlinarith [same]
  have zero := (mul_eq_zero.mp product).resolve_left positive.ne'
  linarith

theorem the_printed_radius_does_not_preserve_the_binding_law_to_first_order
    (baseline : Real) (positive : 0 < baseline) :
    ¬HasDerivAt (normalizedBindingInvariant (printedRadius baseline)) 0 0 := by
  intro preserved
  have computed := the_binding_invariant_retains_both_energy_and_radius_derivatives
    (printedRadius baseline) baseline (baseline / 2) (by simp [printedRadius])
    (the_printed_radius_has_positive_relative_sensitivity baseline)
  have impossible := computed.unique preserved
  nlinarith [sq_pos_of_pos positive]

theorem the_printed_and_kinematic_radius_profiles_agree_at_baseline_but_have_opposite_slopes
    (baseline : Real) (positive : 0 < baseline) :
    printedRadius baseline 0 = kinematicRadius baseline 0 ∧
      deriv (printedRadius baseline) 0 = baseline / 2 ∧
      deriv (kinematicRadius baseline) 0 = -baseline / 2 ∧
      deriv (printedRadius baseline) 0 ≠ deriv (kinematicRadius baseline) 0 := by
  rw [(the_printed_radius_has_positive_relative_sensitivity baseline).deriv,
    (the_fixed_mass_radius_has_negative_relative_sensitivity baseline).deriv]
  exact ⟨by simp [printedRadius, kinematicRadius], rfl, rfl, by linarith⟩

/-- Equation (19) inverted at the chosen radius, before adding its separate
bound-energy range-replacement error. -/
theorem the_shared_range_inverse_has_a_radius_polynomial
    (inverseLength radius : Real) :
    NeutralBoundState.extractedRange inverseLength radius⁻¹ =
      2 * radius - 2 * inverseLength * radius ^ 2 := by
  by_cases nonzero : radius = 0
  · simp [nonzero, NeutralBoundState.extractedRange]
  · unfold NeutralBoundState.extractedRange
    field_simp

theorem the_range_sensitivity_keeps_the_radius_response
    (radius : Real → Real) (inverseLength baseline slope : Real)
    (origin : radius 0 = baseline) (derivative : HasDerivAt radius slope 0) :
    HasDerivAt (fun change => NeutralBoundState.extractedRange inverseLength (radius change)⁻¹)
      ((2 - 4 * inverseLength * baseline) * slope) 0 := by
  simp_rw [the_shared_range_inverse_has_a_radius_polynomial]
  convert (derivative.const_mul 2).sub ((derivative.pow 2).const_mul (2 * inverseLength)) using 1
  simp [origin]
  ring

theorem the_printed_range_formula_has_positive_binding_sensitivity :
    HasDerivAt (fun change => printedTripletRange change 0 0) (27 / 10) 0 := by
  convert ((hasDerivAt_id (0 : Real)).const_mul (27 / 10)).const_add (156 / 100) using 1 <;>
    simp [printedTripletRange]

/-- The nominal source values R=4.332 and a_t=5.28 produce opposite signs
under the two radius responses. No equality to the rounded 2.7 is claimed. -/
theorem the_nominal_range_response_distinguishes_the_two_radius_signs :
    deriv (fun change => NeutralBoundState.extractedRange (25 / 132)
      (kinematicRadius (1083 / 250) change)⁻¹) 0 = 152703 / 55000 ∧
    deriv (fun change => NeutralBoundState.extractedRange (25 / 132)
      (printedRadius (1083 / 250) change)⁻¹) 0 = -(152703 / 55000) ∧
    (0 : Real) < 152703 / 55000 ∧ (0 : Real) < 27 / 10 := by
  rw [(the_range_sensitivity_keeps_the_radius_response _ (25 / 132) (1083 / 250) _
    (by simp [kinematicRadius])
    (the_fixed_mass_radius_has_negative_relative_sensitivity (1083 / 250))).deriv,
    (the_range_sensitivity_keeps_the_radius_response _ (25 / 132) (1083 / 250) _
      (by simp [printedRadius])
      (the_printed_radius_has_positive_relative_sensitivity (1083 / 250))).deriv]
  norm_num

end
end PhysicsLogic.Papers.Bethe1949.BindingSensitivity
