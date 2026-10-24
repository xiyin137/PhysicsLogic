import PhysicsLogic.Papers.Bell1964.CommonProbabilityLaw

set_option autoImplicit false

open MeasureTheory PhysicsLogic.Papers.Bell1964
open CommonProbabilityLaw

universe u
variable {H : Type u} [MeasurableSpace H]

-- One law, local responses, binary outcomes and the full unit-direction prediction.
example : ∀ (distribution : Measure H)
    (left right : {direction : Fin 3 → Real // ∑ i, direction i * direction i = 1} → H → Real),
    distribution Set.univ = 1 →
    (∀ setting, AEStronglyMeasurable (left setting) distribution ∧
      AEStronglyMeasurable (right setting) distribution) →
    (∀ setting state, (left setting state = 1 ∨ left setting state = -1) ∧
      (right setting state = 1 ∨ right setting state = -1)) →
    ¬∀ a b, (∫ state, left a state * right b state ∂distribution) =
      -(∑ i, a.val i * b.val i) :=
  no_normalized_local_binary_spin_integral_model

#print axioms no_normalized_local_binary_spin_integral_model
