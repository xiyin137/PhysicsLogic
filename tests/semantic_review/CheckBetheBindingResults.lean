import PhysicsLogic.Papers.Bethe1949.BindingSensitivity

open PhysicsLogic.Framework PhysicsLogic.Papers.Bethe1949.BindingSensitivity Filter
open scoped Topology

example : ∀ (h m r : Real), 0 < m → r ≠ 0 →
    (-NeutralBoundState.bindingEnergy h m r⁻¹) * r ^ 2 = h ^ 2 / (2 * m) :=
  the_actual_bound_energy_fixes_the_energy_radius_product

example : ∀ (r : Real → Real) (h m e b x : Real), 0 < m → 0 < e → 0 < b → 0 < r x →
    -NeutralBoundState.bindingEnergy h m b⁻¹ = e →
    -NeutralBoundState.bindingEnergy h m (r x)⁻¹ = e * (1 + x) →
    normalizedBindingInvariant r x = b ^ 2 :=
  the_same_mass_and_hbar_give_the_normalized_binding_invariant

example : ∀ (r : Real → Real) (b s : Real), 0 < b → r 0 = b → HasDerivAt r s 0 →
    (∀ᶠ x in 𝓝 (0 : Real), normalizedBindingInvariant r x = b ^ 2) → s = -b / 2 :=
  a_local_fixed_mass_binding_law_requires_negative_radius_slope

example : ∀ b : Real, 0 < b →
    ¬HasDerivAt (normalizedBindingInvariant (printedRadius b)) 0 0 :=
  the_printed_radius_does_not_preserve_the_binding_law_to_first_order

example : ∀ b : Real, 0 < b → printedRadius b 0 = kinematicRadius b 0 ∧
    deriv (printedRadius b) 0 = b / 2 ∧ deriv (kinematicRadius b) 0 = -b / 2 ∧
    deriv (printedRadius b) 0 ≠ deriv (kinematicRadius b) 0 :=
  the_printed_and_kinematic_radius_profiles_agree_at_baseline_but_have_opposite_slopes

example : HasDerivAt (fun x => printedTripletRange x 0 0) (27 / 10) 0 :=
  the_printed_range_formula_has_positive_binding_sensitivity

example : deriv (fun x => NeutralBoundState.extractedRange (25 / 132)
    (kinematicRadius (1083 / 250) x)⁻¹) 0 = 152703 / 55000 ∧
    deriv (fun x => NeutralBoundState.extractedRange (25 / 132)
      (printedRadius (1083 / 250) x)⁻¹) 0 = -(152703 / 55000) ∧
    (0 : Real) < 152703 / 55000 ∧ (0 : Real) < 27 / 10 :=
  the_nominal_range_response_distinguishes_the_two_radius_signs

#print axioms a_local_fixed_mass_binding_law_requires_negative_radius_slope
#print axioms the_printed_radius_does_not_preserve_the_binding_law_to_first_order
