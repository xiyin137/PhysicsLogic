import PhysicsLogic.Papers.Bell1964.CommonProbabilityLaw

set_option autoImplicit false

open MeasureTheory PhysicsLogic.Papers.Bell1964
open CommonProbabilityLaw

universe u
variable {H : Type u} [MeasurableSpace H]

-- This contract also compiles when the later no-go theorem is absent.
example :
    (∃ data : CommonProbabilityLaw UnitSetting H,
      data.Normalized ∧ data.MeasurableResponses ∧ data.ReproducesSinglet) ↔
    ∃ distribution : Measure H,
      ∃ left right : {direction : Fin 3 → Real // ∑ i, direction i * direction i = 1} → H → Real,
        distribution Set.univ = 1 ∧
        (∀ setting, AEStronglyMeasurable (left setting) distribution ∧
          AEStronglyMeasurable (right setting) distribution) ∧
        (∀ setting state, (left setting state = 1 ∨ left setting state = -1) ∧
          (right setting state = 1 ∨ right setting state = -1)) ∧
        ∀ a b, (∫ state, left a state * right b state ∂distribution) =
          -(∑ i, a.val i * b.val i) :=
  common_law_exists_iff_explicit_local_spin_readouts

#print axioms common_law_exists_iff_explicit_local_spin_readouts
