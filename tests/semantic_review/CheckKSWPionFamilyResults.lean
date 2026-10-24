import PhysicsLogic.Papers.KaplanSavageWise1998

set_option autoImplicit false
open PhysicsLogic.Papers.KaplanSavageWise1998
variable {C S P G T O R F : Type}

example (f : NuclearScatteringFramework C S P G T O R F) (c : C) (p : P) :
    f.PionSubleadingCoefficientFamily c -> f.pionScaleMomentum p ->
      f.PionSubleadingCoefficientCalculationAt c p :=
  PhysicsLogic.Papers.KaplanSavageWise1998.NuclearScatteringFramework.pion_coefficient_family_specializes_at_momentum
    f c p

example (f : NuclearScatteringFramework C S P G T O R F) (c : C)
    (inhabited : ∃ p, f.pionScaleMomentum p) :
    f.PionSubleadingCoefficientFamily c ↔
      c = f.singletChannel ∧ ∃ j : PionAmplitudeJet, ∃ s0 : S,
        j.couplings.mass = f.nucleonMassValue ∧
        j.couplings.axialCoupling = f.pionAxialCouplingValue ∧
        j.couplings.pionDecayConstant = f.pionDecayConstantValue ∧
        IsOpen (Set.range f.subtractionScaleValueAt) ∧
        IsPreconnected (Set.range f.subtractionScaleValueAt) ∧
        (∀ s, j.RunsAt (f.subtractionScaleValueAt s)) ∧
        j.couplings.axialCoupling ≠ 0 ∧ j.couplings.c0 (f.subtractionScaleValueAt s0) ≠ 0 ∧
        ∀ p, f.pionScaleMomentum p ->
          j.AdmissibleOn f.pionMassValue (f.momentumValue p) (Set.range f.subtractionScaleValueAt) ∧
          f.PionCoefficientReadoutAt c p j :=
  PhysicsLogic.Papers.KaplanSavageWise1998.NuclearScatteringFramework.pion_coefficient_family_iff_common_calibrated_jet
    f c inhabited

#print axioms PhysicsLogic.Papers.KaplanSavageWise1998.NuclearScatteringFramework.pion_coefficient_family_iff_common_calibrated_jet
