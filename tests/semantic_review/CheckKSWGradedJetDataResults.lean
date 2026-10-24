import PhysicsLogic.Papers.KaplanSavageWise1998

open PhysicsLogic.Papers.KaplanSavageWise1998

example {C S P K T O R F : Type} : ∀
    (f : NuclearScatteringFramework C S P K T O R F)
    (c s r d : Real -> Real) (old : PionAmplitudeJet),
    old = f.pionCoefficientJet c s r d ↔
      old.couplings.mass = f.nucleonMassValue ∧
      old.couplings.axialCoupling = f.pionAxialCouplingValue ∧
      old.couplings.pionDecayConstant = f.pionDecayConstantValue ∧
      old.couplings.c0 = c ∧ old.firstC0 = s ∧
      old.couplings.c2 = r ∧ old.couplings.d2 = d :=
  PhysicsLogic.Papers.KaplanSavageWise1998.NuclearScatteringFramework.pion_coefficient_jet_eq_iff_calibrated_data

-- Matching all four contact functions does not excuse any changed constant.
example {C S P K T O R F : Type}
    (f : NuclearScatteringFramework C S P K T O R F) (c s r d : Real -> Real) :
    let j := f.pionCoefficientJet c s r d
    ({ j with couplings := { j.couplings with mass := f.nucleonMassValue + 1 } } : PionAmplitudeJet) ≠ j ∧
    ({ j with couplings := { j.couplings with axialCoupling := f.pionAxialCouplingValue + 1 } } : PionAmplitudeJet) ≠ j ∧
    ({ j with couplings := { j.couplings with pionDecayConstant := f.pionDecayConstantValue + 1 } } : PionAmplitudeJet) ≠ j := by
  refine ⟨?_, ?_, ?_⟩
  · intro equal
    have mismatch := congrArg (fun j : PionAmplitudeJet => j.couplings.mass) equal
    change f.nucleonMassValue + 1 = f.nucleonMassValue at mismatch
    linarith
  · intro equal
    have mismatch := congrArg (fun j : PionAmplitudeJet => j.couplings.axialCoupling) equal
    change f.pionAxialCouplingValue + 1 = f.pionAxialCouplingValue at mismatch
    linarith
  · intro equal
    have mismatch := congrArg (fun j : PionAmplitudeJet => j.couplings.pionDecayConstant) equal
    change f.pionDecayConstantValue + 1 = f.pionDecayConstantValue at mismatch
    linarith

#print axioms PhysicsLogic.Papers.KaplanSavageWise1998.NuclearScatteringFramework.pion_coefficient_jet_eq_iff_calibrated_data
