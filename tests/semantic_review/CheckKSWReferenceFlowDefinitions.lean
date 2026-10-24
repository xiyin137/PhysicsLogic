import PhysicsLogic.Papers.KaplanSavageWise1998.PionAmplitudeJetFlow

open PhysicsLogic.Papers.KaplanSavageWise1998

example (M gA f reference c s r d : Real) :
    PionAmplitudeJet.fromReferenceValues M gA f reference c s r d =
    (let a := M / (4 * Real.pi)
     let h := gA ^ 2 / f ^ 2
     let z := fun mu : Real => 1 - a * c * (mu - reference)
     { couplings := {
         mass := M
         axialCoupling := gA
         pionDecayConstant := f
         c0 := fun mu => c / z mu
         c2 := fun mu => r / z mu ^ 2
         d2 := fun mu => (d + a ^ 2 * h * c ^ 2 / 2 * Real.log (mu / reference)) / z mu ^ 2 }
       firstC0 := fun mu => (s + h / 2) / z mu ^ 2 - h / 2 } : PionAmplitudeJet) := rfl
