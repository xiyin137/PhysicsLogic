import PhysicsLogic.Papers.KaplanSavageWise1998

set_option autoImplicit false
open PhysicsLogic.Papers.KaplanSavageWise1998

example {C S P G T O R F : Type} (f : NuclearScatteringFramework C S P G T O R F) (c : C) :
    f.pionCoefficientData c =
      { mass := f.nucleonMassValue
        axialCoupling := f.pionAxialCouplingValue
        decayConstant := f.pionDecayConstantValue
        pionMass := f.pionMassValue
        scaleValue := f.subtractionScaleValueAt
        momentumValue := f.momentumValue
        selectedMomentum := f.pionScaleMomentum
        withMassInsertion := fun s p =>
          (f.amplitudeExpansionCoefficient (f.truncatedAmplitudeValueWithTermAt f.quarkMassContact c s p) 0,
           f.amplitudeExpansionCoefficient (f.truncatedAmplitudeValueWithTermAt f.quarkMassContact c s p) 1)
        withoutMassInsertion := fun s p =>
          (f.amplitudeExpansionCoefficient (f.truncatedAmplitudeValueWithoutTermAt f.quarkMassContact c s p) 0,
           f.amplitudeExpansionCoefficient (f.truncatedAmplitudeValueWithoutTermAt f.quarkMassContact c s p) 1) } := rfl
variable {C S P G T O R F : Type}

example (f : NuclearScatteringFramework C S P G T O R F) (c : C) (p : P) (j : PionAmplitudeJet) :
    f.PionCoefficientReadoutAt c p j =
    (∀ s,
      f.amplitudeExpansionCoefficient (f.truncatedAmplitudeValueWithTermAt f.quarkMassContact c s p) 0 =
        j.leadingCoefficient (f.momentumValue p) (f.subtractionScaleValueAt s) ∧
      f.amplitudeExpansionCoefficient (f.truncatedAmplitudeValueWithoutTermAt f.quarkMassContact c s p) 0 =
        j.leadingCoefficient (f.momentumValue p) (f.subtractionScaleValueAt s) ∧
      f.amplitudeExpansionCoefficient (f.truncatedAmplitudeValueWithTermAt f.quarkMassContact c s p) 1 =
        j.firstCoefficient f.pionMassValue (f.momentumValue p) (f.subtractionScaleValueAt s) ∧
      f.amplitudeExpansionCoefficient (f.truncatedAmplitudeValueWithoutTermAt f.quarkMassContact c s p) 1 =
        j.withoutMassInsertion.firstCoefficient f.pionMassValue (f.momentumValue p)
          (f.subtractionScaleValueAt s)) := rfl

example (f : NuclearScatteringFramework C S P G T O R F) (c : C) :
    f.PionSubleadingCoefficientFamily c =
    (c = f.singletChannel ∧ ∃ leading first derivative massInsertion : Real, ∃ s0 : S,
      let j := PionAmplitudeJet.fromReferenceValues f.nucleonMassValue
        f.pionAxialCouplingValue f.pionDecayConstantValue (f.subtractionScaleValueAt s0)
        leading first derivative massInsertion
      IsOpen (Set.range f.subtractionScaleValueAt) ∧
      IsPreconnected (Set.range f.subtractionScaleValueAt) ∧
      (∀ s, 1 - f.nucleonMassValue / (4 * Real.pi) * leading *
        (f.subtractionScaleValueAt s - f.subtractionScaleValueAt s0) ≠ 0) ∧
      j.couplings.axialCoupling ≠ 0 ∧ leading ≠ 0 ∧
      ∀ p, f.pionScaleMomentum p ->
        j.AdmissibleOn f.pionMassValue (f.momentumValue p) (Set.range f.subtractionScaleValueAt) ∧
        f.PionCoefficientReadoutAt c p j) := rfl
