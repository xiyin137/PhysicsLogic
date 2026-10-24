import PhysicsLogic.Papers.KaplanSavageWise1998

set_option autoImplicit false
open PhysicsLogic.Papers.KaplanSavageWise1998
variable {C S P G T O R F : Type}

example (f : NuclearScatteringFramework C S P G T O R F) (c : C) (p : P) :
    (f.PionSubleadingCoefficientCalculationAt c p ↔ c = f.singletChannel ∧
      (f.pionCoefficientData c).CalculationAt p) ∧
    (f.PionSubleadingCoefficientFamily c ↔ c = f.singletChannel ∧
      (f.pionCoefficientData c).CalculationFamily) ∧
    (f.quarkMassCountertermRequired c p ↔ (f.pionCoefficientData c).RequiresMassInsertionAt p) :=
  PhysicsLogic.Papers.KaplanSavageWise1998.NuclearScatteringFramework.pion_coefficient_argument_iff_selected_data f c p

example (f g : NuclearScatteringFramework C S P G T O R F)
    (same : f.pionCoefficientData f.singletChannel = g.pionCoefficientData g.singletChannel) (p : P) :
    (f.PionSubleadingCoefficientCalculationAt f.singletChannel p ↔
      g.PionSubleadingCoefficientCalculationAt g.singletChannel p) ∧
    (f.PionSubleadingCoefficientFamily f.singletChannel ↔ g.PionSubleadingCoefficientFamily g.singletChannel) ∧
    (f.quarkMassCountertermRequired f.singletChannel p ↔ g.quarkMassCountertermRequired g.singletChannel p) :=
  PhysicsLogic.Papers.KaplanSavageWise1998.NuclearScatteringFramework.singlet_coefficient_argument_preserved_by_same_data f g same p

example (f : NuclearScatteringFramework C S P G T O R F) (coupled : C) (fit : F -> Real -> Real) :
    ({ f with coupledChannel := coupled, singletFitLeadingC0 := fit }).pionCoefficientData f.singletChannel =
      f.pionCoefficientData f.singletChannel := rfl

-- Changing every unretained coefficient leaves all three complete contracts
-- unchanged, not merely the output of the formula-only calculation.
example (f : NuclearScatteringFramework C S P G T O R F)
    (higher : f.AmplitudeValue -> Nat -> Complex) (p : P) :
    let g := { f with amplitudeExpansionCoefficient := fun a n =>
      if n ≤ 1 then f.amplitudeExpansionCoefficient a n else higher a n }
    (f.PionSubleadingCoefficientCalculationAt f.singletChannel p ↔
      g.PionSubleadingCoefficientCalculationAt g.singletChannel p) ∧
    (f.PionSubleadingCoefficientFamily f.singletChannel ↔ g.PionSubleadingCoefficientFamily g.singletChannel) ∧
    (f.quarkMassCountertermRequired f.singletChannel p ↔ g.quarkMassCountertermRequired g.singletChannel p) := by
  exact f.singlet_coefficient_argument_preserved_by_same_data
    { f with amplitudeExpansionCoefficient := fun a n =>
      if n ≤ 1 then f.amplitudeExpansionCoefficient a n else higher a n } rfl p

example (f : NuclearScatteringFramework C S P G T O R F) (c : C) (p : P) :
    f.PionSubleadingCoefficientCalculationAt c p ↔
    (c = f.singletChannel ∧ ∃ j : PionAmplitudeJet, ∃ s0 : S,
      j.couplings.mass = f.nucleonMassValue ∧
      j.couplings.axialCoupling = f.pionInclusiveRetainedFlow.axialCoupling ∧
      j.couplings.pionDecayConstant = f.pionInclusiveRetainedFlow.pionDecayConstant ∧
      j.AdmissibleOn f.pionMassValue (f.momentumValue p) (Set.range f.subtractionScaleValueAt) ∧
      IsOpen (Set.range f.subtractionScaleValueAt) ∧
      IsPreconnected (Set.range f.subtractionScaleValueAt) ∧
      (∀ s, j.RunsAt (f.subtractionScaleValueAt s)) ∧
      j.couplings.axialCoupling ≠ 0 ∧ j.couplings.c0 (f.subtractionScaleValueAt s0) ≠ 0 ∧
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
            (f.subtractionScaleValueAt s)) :=
  PhysicsLogic.Papers.KaplanSavageWise1998.NuclearScatteringFramework.pion_coefficient_calculation_iff_calibrated_jet f c p

example (f : NuclearScatteringFramework C S P G T O R F) (c : C) (p : P) :
    f.PionSubleadingCoefficientCalculationAt c p ↔
    (c = f.singletChannel ∧ ∃ j : PionAmplitudeJet, ∃ region : Set Real, ∃ mu0 : Real,
      j.couplings.mass = f.nucleonMassValue ∧
      j.couplings.axialCoupling = f.pionInclusiveRetainedFlow.axialCoupling ∧
      j.couplings.pionDecayConstant = f.pionInclusiveRetainedFlow.pionDecayConstant ∧
      j.AdmissibleOn f.pionMassValue (f.momentumValue p) region ∧
      IsOpen region ∧ IsPreconnected region ∧ (∀ mu ∈ region, j.RunsAt mu) ∧
      (∀ s, f.subtractionScaleValueAt s ∈ region) ∧
      (∀ mu ∈ region, ∃ s, f.subtractionScaleValueAt s = mu) ∧
      mu0 ∈ region ∧ j.couplings.axialCoupling ≠ 0 ∧ j.couplings.c0 mu0 ≠ 0 ∧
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
            (f.subtractionScaleValueAt s)) :=
  PhysicsLogic.Papers.KaplanSavageWise1998.NuclearScatteringFramework.pion_coefficient_calculation_iff_explicit_scale_coverage f c p

example (f : NuclearScatteringFramework C S P G T O R F) (c : C) (p : P) :
    f.PionSubleadingCoefficientCalculationAt c p -> f.quarkMassCountertermRequired c p :=
  PhysicsLogic.Papers.KaplanSavageWise1998.NuclearScatteringFramework.pion_coefficient_calculation_requires_the_mass_counterterm f c p

example (f : NuclearScatteringFramework C S P G T O R F) (c : C) (p : P) :
    f.PionSubleadingCoefficientCalculationAt c p ->
    ∃ t : S,
      f.amplitudeExpansionCoefficient
        (f.truncatedAmplitudeValueWithTermAt f.quarkMassContact c t p) 1 ≠
      f.amplitudeExpansionCoefficient
        (f.truncatedAmplitudeValueWithoutTermAt f.quarkMassContact c t p) 1 :=
  PhysicsLogic.Papers.KaplanSavageWise1998.NuclearScatteringFramework.pion_coefficient_calculation_exposes_a_nonzero_mass_insertion f c p

example (f : NuclearScatteringFramework C S P G T O R F) (c : C) (s : S) (p : P) :
    f.pionScaleMomentum p -> f.KSWMixedExpansionAt c s p ->
    f.ExplicitPionSubleadingCalculation c s p -> f.WeinbergCountingFailureAt c s p :=
  PhysicsLogic.Papers.KaplanSavageWise1998.NuclearScatteringFramework.weinberg_counting_fails_for_declared_resummed_system f c s p

-- This is a continuum RG contract, not a claim inferred from a finite sample.
example (f : NuclearScatteringFramework C S P G T O R F) (c : C) (p : P)
    (finite : (Set.range f.subtractionScaleValueAt).Finite) :
    ¬f.PionSubleadingCoefficientCalculationAt c p := by
  intro calculation
  obtain ⟨_, _, witness, _, _, _, _, openImage, _⟩ :=
    (f.pion_coefficient_calculation_iff_calibrated_jet c p).mp calculation
  exact finite.not_infinite (infinite_of_mem_nhds (f.subtractionScaleValueAt witness)
    (openImage.mem_nhds ⟨witness, rfl⟩))

#print axioms PhysicsLogic.Papers.KaplanSavageWise1998.NuclearScatteringFramework.pion_coefficient_calculation_iff_explicit_scale_coverage
#print axioms PhysicsLogic.Papers.KaplanSavageWise1998.NuclearScatteringFramework.pion_coefficient_calculation_requires_the_mass_counterterm
#print axioms PhysicsLogic.Papers.KaplanSavageWise1998.NuclearScatteringFramework.pion_coefficient_calculation_exposes_a_nonzero_mass_insertion
