import PhysicsLogic.Papers.KaplanSavageWise1998.Fidelity

set_option autoImplicit false
open PhysicsLogic.Papers.KaplanSavageWise1998

example : Fidelity.countermodelMatrix .combinationFitNotIndividualCouplingMeaning =
    (let reported := PionAmplitudeJet.Diagnostics.unitaryJet.withSubleadingContacts (-1 / 2) 1
     let alternative := PionAmplitudeJet.Diagnostics.unitaryJet.withSubleadingContacts (-3 / 2) 2
     (reported.couplings.PhysicalAt ∧ alternative.couplings.PhysicalAt ∧
       reported.couplings.axialCoupling ≠ 0 ∧
       reported.couplings.c0 1 + reported.firstC0 1 ≠ 0 ∧ reported.couplings.d2 1 ≠ 0 ∧
       ∀ p > 0, reported.leadingCoefficient p 1 = alternative.leadingCoefficient p 1 ∧
         reported.firstCoefficient 1 p 1 = alternative.firstCoefficient 1 p 1) ∧
     ¬(reported.couplings.c0 1 + reported.firstC0 1 =
         alternative.couplings.c0 1 + alternative.firstC0 1 ∧
       reported.couplings.d2 1 = alternative.couplings.d2 1)) := rfl
