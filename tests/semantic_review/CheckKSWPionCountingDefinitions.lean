import PhysicsLogic.Papers.KaplanSavageWise1998

set_option autoImplicit false
open PhysicsLogic.Papers.KaplanSavageWise1998
variable {C S P G T O R F : Type}

example (f : NuclearScatteringFramework C S P G T O R F) (c : C) (s : S) (p : P) :
    f.quarkMassCountertermNotSubdominantToOnePionExchange c s p =
    (f.potentialPionAtSubleadingOrder c s p ∧
      f.quarkMassCountertermAtSubleadingOrder c s p ∧
      ∃ t : S,
        f.amplitudeExpansionCoefficient
          (f.truncatedAmplitudeValueWithTermAt f.quarkMassContact c t p) 1 ≠
        f.amplitudeExpansionCoefficient
          (f.truncatedAmplitudeValueWithoutTermAt f.quarkMassContact c t p) 1) := rfl

example (f : NuclearScatteringFramework C S P G T O R F) (c : C) (p : P) :
    f.weinbergPowerCountingConsistent c p =
    (∀ s : S, f.KSWMixedExpansionAt c s p -> f.potentialPionAtSubleadingOrder c s p ->
      ∀ t : S, f.amplitudesAgreeThrough
        (f.truncatedAmplitudeValueWithTermAt f.quarkMassContact c t p)
        (f.truncatedAmplitudeValueWithoutTermAt f.quarkMassContact c t p) 1) := rfl

example (f : NuclearScatteringFramework C S P G T O R F) (c : C) (s : S) (p : P) :
    f.ExplicitPionSubleadingCalculation c s p =
    (f.pionScaleMomentum p -> f.KSWMixedExpansionAt c s p ->
      f.potentialPionAtSubleadingOrder c s p ∧
      f.radiationPionsAbsentAtSubleadingOrder c p ∧
      f.logarithmicScaleDependenceAtSubleadingOrder c p ∧
      f.PionSubleadingCoefficientFamily c ∧
      f.quarkMassCountertermAtSubleadingOrder c s p ∧
      f.pionInclusiveRGControlledCouplings ∧
      f.subleadingAmplitudeComplete c s p ∧
      f.PionCountertermInsertionAt c p) := rfl
