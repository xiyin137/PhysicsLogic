import PhysicsLogic.Papers.KaplanSavageWise1998

open PhysicsLogic.Papers.KaplanSavageWise1998

example {C S P K T O R F : Type}
    (f : NuclearScatteringFramework C S P K T O R F) (c s r d : Real -> Real) :
    f.pionCoefficientJet c s r d =
      ({ couplings := {
           mass := f.nucleonMassValue
           axialCoupling := f.pionAxialCouplingValue
           pionDecayConstant := f.pionDecayConstantValue
           c0 := c
           c2 := r
           d2 := d }
         firstC0 := s } : PionAmplitudeJet) := rfl
