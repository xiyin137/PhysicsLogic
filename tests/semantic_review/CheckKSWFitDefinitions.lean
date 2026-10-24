import PhysicsLogic.Papers.KaplanSavageWise1998

set_option autoImplicit false
open PhysicsLogic.Papers.KaplanSavageWise1998

variable {C S P K T O R F : Type}

example (f : NuclearScatteringFramework C S P K T O R F) (fit : F) :
    f.singletFitJet fit =
      { couplings := {
          mass := f.nucleonMassValue
          axialCoupling := f.pionInclusiveRetainedFlow.axialCoupling
          pionDecayConstant := f.pionInclusiveRetainedFlow.pionDecayConstant
          c0 := f.singletFitLeadingC0 fit
          c2 := f.singletFitC2 fit
          d2 := f.singletFitD2 fit }
        firstC0 := f.singletFitFirstC0 fit } := rfl

example (f : NuclearScatteringFramework C S P K T O R F)
    (fit : F) (channel : C) (scale : S) (momentum : P) :
    f.SingletFitCoefficientReadbackAt fit channel scale momentum =
    (let j := f.singletFitJet fit
     let mu := f.subtractionScaleValueAt scale
     channel = f.singletChannel ∧
      0 < f.pionMassValue ∧ 0 < f.momentumValue momentum ∧ 0 < mu ∧
      j.couplings.PhysicalAt ∧
      j.couplings.c0 mu + j.firstC0 mu =
        f.couplingValueAsReal (f.pionInclusiveCouplingValueAt f.c0 scale) ∧
      j.couplings.c2 mu = f.couplingValueAsReal (f.pionInclusiveCouplingValueAt f.c2 scale) ∧
      j.couplings.d2 mu = f.couplingValueAsReal (f.pionInclusiveCouplingValueAt f.d2 scale) ∧
      ∀ q : P, 0 < f.momentumValue q ->
        f.amplitudeExpansionCoefficient
          (f.truncatedAmplitudeValueWithTermAt f.quarkMassContact channel scale q) 0 =
            j.leadingCoefficient (f.momentumValue q) mu ∧
        f.amplitudeExpansionCoefficient
          (f.truncatedAmplitudeValueWithTermAt f.quarkMassContact channel scale q) 1 =
            j.firstCoefficient f.pionMassValue (f.momentumValue q) mu) := rfl

-- Every clause of the former readback is recovered for the constructed model.
example (f : NuclearScatteringFramework C S P K T O R F)
    (fit : F) (channel : C) (scale : S) (momentum : P) :
    f.SingletFitCoefficientReadbackAt fit channel scale momentum ↔
    (let j := f.singletFitJet fit
     let mu := f.subtractionScaleValueAt scale
     channel = f.singletChannel ∧
      0 < f.pionMassValue ∧ 0 < f.momentumValue momentum ∧ 0 < mu ∧
      j.couplings.PhysicalAt ∧
      j.couplings.mass = f.nucleonMassValue ∧
      j.couplings.axialCoupling = f.pionInclusiveRetainedFlow.axialCoupling ∧
      j.couplings.pionDecayConstant = f.pionInclusiveRetainedFlow.pionDecayConstant ∧
      j.couplings.c0 mu + j.firstC0 mu =
        f.couplingValueAsReal (f.pionInclusiveCouplingValueAt f.c0 scale) ∧
      j.couplings.c2 mu = f.couplingValueAsReal (f.pionInclusiveCouplingValueAt f.c2 scale) ∧
      j.couplings.d2 mu = f.couplingValueAsReal (f.pionInclusiveCouplingValueAt f.d2 scale) ∧
      ∀ q : P, 0 < f.momentumValue q ->
        f.amplitudeExpansionCoefficient
          (f.truncatedAmplitudeValueWithTermAt f.quarkMassContact channel scale q) 0 =
            j.leadingCoefficient (f.momentumValue q) mu ∧
        f.amplitudeExpansionCoefficient
          (f.truncatedAmplitudeValueWithTermAt f.quarkMassContact channel scale q) 1 =
            j.firstCoefficient f.pionMassValue (f.momentumValue q) mu) := by
  simp [NuclearScatteringFramework.SingletFitCoefficientReadbackAt,
    NuclearScatteringFramework.singletFitJet, NuclearScatteringFramework.pionCoefficientJet,
    NuclearScatteringFramework.pionInclusiveRetainedFlow]

example (f : NuclearScatteringFramework C S P K T O R F)
    (fit : F) (c d : K) (channel : C) (scale : S) (momentum : P) (order : O) :
    f.amplitudeUsesOnlyPionMassCombinationThrough fit c d channel scale momentum order =
    (c = f.c0 ∧ d = f.d2 ∧ order = f.subleadingOrder ∧
      f.SingletFitCoefficientReadbackAt fit channel scale momentum ∧
      ∀ s d s' d' : Real,
        s + d * f.pionMassValue ^ 2 = s' + d' * f.pionMassValue ^ 2 ->
        ∀ p > 0,
          ((f.singletFitJet fit).withSubleadingContacts s d).firstCoefficient
              f.pionMassValue p (f.subtractionScaleValueAt scale) =
          ((f.singletFitJet fit).withSubleadingContacts s' d').firstCoefficient
              f.pionMassValue p (f.subtractionScaleValueAt scale)) := rfl

example (f : NuclearScatteringFramework C S P K T O R F)
    (fit : F) (c d : K) (channel : C) (scale : S) (momentum : P) (order : O) :
    f.individualFitValuesNotSeparatelyMeaningfulThrough fit c d channel scale momentum order =
    (let j := f.singletFitJet fit
     let mu := f.subtractionScaleValueAt scale
     c = f.c0 ∧ d = f.d2 ∧ order = f.subleadingOrder ∧
      f.SingletFitCoefficientReadbackAt fit channel scale momentum ∧
      ∃ s d : Real,
        j.couplings.c0 mu + s ≠ f.couplingValueAsReal (f.pionInclusiveCouplingValueAt f.c0 scale) ∧
        d ≠ f.couplingValueAsReal (f.pionInclusiveCouplingValueAt f.d2 scale) ∧
        ∀ q : P, 0 < f.momentumValue q ->
          (j.withSubleadingContacts s d).leadingCoefficient (f.momentumValue q) mu =
            f.amplitudeExpansionCoefficient
              (f.truncatedAmplitudeValueWithTermAt f.quarkMassContact channel scale q) 0 ∧
          (j.withSubleadingContacts s d).firstCoefficient f.pionMassValue (f.momentumValue q) mu =
            f.amplitudeExpansionCoefficient
              (f.truncatedAmplitudeValueWithTermAt f.quarkMassContact channel scale q) 1) := rfl
