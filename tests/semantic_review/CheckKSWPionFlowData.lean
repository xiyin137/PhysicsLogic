import PhysicsLogic.Papers.KaplanSavageWise1998

open PhysicsLogic.Papers.KaplanSavageWise1998

example {C S P K T O R F : Type}
    (f : NuclearScatteringFramework C S P K T O R F) :
    f.pionInclusiveRetainedFlow =
      ({ mass := f.nucleonMassValue
         axialCoupling := f.pionAxialCouplingValue
         pionDecayConstant := f.pionDecayConstantValue
         c0 := f.pionInclusiveC0
         c2 := f.pionInclusiveC2
         d2 := f.pionInclusiveD2 } : PionInclusiveRGFlow) := rfl

example {C S P K T O R F : Type}
    (f : NuclearScatteringFramework C S P K T O R F) (mass : Real) :
    NuclearScatteringFramework.pionInclusiveRetainedFlow
      ({ f with nucleonMassValue := mass } : NuclearScatteringFramework C S P K T O R F) =
        { f.pionInclusiveRetainedFlow with mass := mass } := rfl
