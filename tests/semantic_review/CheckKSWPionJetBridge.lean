import PhysicsLogic.Papers.KaplanSavageWise1998

set_option autoImplicit false
open PhysicsLogic.Papers.KaplanSavageWise1998
variable {C S P G T O R F : Type}

example (f : NuclearScatteringFramework C S P G T O R F) (c : C) (p : P) :
    f.PionSubleadingCoefficientCalculationAt c p =
      (c = f.singletChannel ∧ (f.pionCoefficientData c).CalibratedAt p ∧
        IsOpen (Set.range f.subtractionScaleValueAt) ∧
        IsPreconnected (Set.range f.subtractionScaleValueAt)) := rfl

example (f : NuclearScatteringFramework C S P G T O R F) (c : C) (p : P) :
    f.PionSubleadingCoefficientCalculationAt c p =
    (c = f.singletChannel ∧ ∃ leading first derivative massInsertion : Real, ∃ s0 : S,
      let j := PionAmplitudeJet.fromReferenceValues f.nucleonMassValue
        f.pionAxialCouplingValue f.pionDecayConstantValue (f.subtractionScaleValueAt s0)
        leading first derivative massInsertion
      j.AdmissibleOn f.pionMassValue (f.momentumValue p) (Set.range f.subtractionScaleValueAt) ∧
      IsOpen (Set.range f.subtractionScaleValueAt) ∧
      IsPreconnected (Set.range f.subtractionScaleValueAt) ∧
      (∀ s, 1 - f.nucleonMassValue / (4 * Real.pi) * leading *
        (f.subtractionScaleValueAt s - f.subtractionScaleValueAt s0) ≠ 0) ∧
      j.couplings.axialCoupling ≠ 0 ∧ leading ≠ 0 ∧
      ∀ s,
        f.amplitudeExpansionCoefficient
          (f.truncatedAmplitudeValueWithTermAt f.quarkMassContact c s p) 0 =
          j.leadingCoefficient (f.momentumValue p) (f.subtractionScaleValueAt s) ∧
        f.amplitudeExpansionCoefficient
          (f.truncatedAmplitudeValueWithoutTermAt f.quarkMassContact c s p) 0 =
          j.leadingCoefficient (f.momentumValue p) (f.subtractionScaleValueAt s) ∧
        f.amplitudeExpansionCoefficient
          (f.truncatedAmplitudeValueWithTermAt f.quarkMassContact c s p) 1 =
          j.firstCoefficient f.pionMassValue (f.momentumValue p) (f.subtractionScaleValueAt s) ∧
        f.amplitudeExpansionCoefficient
          (f.truncatedAmplitudeValueWithoutTermAt f.quarkMassContact c s p) 1 =
          j.withoutMassInsertion.firstCoefficient f.pionMassValue (f.momentumValue p)
            (f.subtractionScaleValueAt s)) := by
  apply propext
  change (c = f.singletChannel ∧ (f.pionCoefficientData c).CalculationAt p) ↔ _
  rw [PionCoefficientData.calculation_at_iff_reference_domain]
  rfl
