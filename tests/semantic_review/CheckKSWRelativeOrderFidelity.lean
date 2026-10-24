import PhysicsLogic.Papers.KaplanSavageWise1998.Fidelity

set_option autoImplicit false
open PhysicsLogic.Papers.KaplanSavageWise1998

example : Fidelity.countermodelMatrix .scaleRequirementNotLeadingPowerCounting =
    (let j := PionAmplitudeJet.Diagnostics.unitaryJet
     (j.AdmissibleOn 1 1 (Set.Ioi 0) ∧
       (∀ mu > 0, j.RunsAt mu) ∧
       (∀ left > 0, ∀ right > 0,
         j.leadingCoefficient 1 left = j.leadingCoefficient 1 right ∧
         j.firstCoefficient 1 1 left = j.firstCoefficient 1 1 right) ∧
       (∃ other > 0, j.withoutMassInsertion.firstCoefficient 1 1 other ≠
         j.withoutMassInsertion.firstCoefficient 1 1 1) ∧
       j.leadingCoefficient 1 2 ≠ 0 ∧
       j.firstCoefficient 1 1 2 ≠ j.withoutMassInsertion.firstCoefficient 1 1 2) ∧
     ¬(¬Filter.Tendsto
       (fun Q : Real => ‖(j.firstCoefficient 1 1 2 - j.withoutMassInsertion.firstCoefficient 1 1 2) /
         (j.leadingCoefficient 1 2 / (Q : Complex))‖)
       (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))) := rfl
