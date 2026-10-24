import PhysicsLogic.Papers.KaplanSavageWise1998.PionCoefficientArgument

open PhysicsLogic.Papers.KaplanSavageWise1998
variable {S P : Type} (a : PionCoefficientData S P)

example (p : P) (j : PionAmplitudeJet) : a.ReadoutAt p j =
    (∀ s,
      (a.withMassInsertion s p).1 = j.leadingCoefficient (a.momentumValue p) (a.scaleValue s) ∧
      (a.withoutMassInsertion s p).1 = j.leadingCoefficient (a.momentumValue p) (a.scaleValue s) ∧
      (a.withMassInsertion s p).2 = j.firstCoefficient a.pionMass (a.momentumValue p) (a.scaleValue s) ∧
      (a.withoutMassInsertion s p).2 =
        j.withoutMassInsertion.firstCoefficient a.pionMass (a.momentumValue p) (a.scaleValue s)) := rfl

example (p : P) : a.CalculationAt p =
    (∃ c s r d : Real, ∃ w : S,
      let j := PionAmplitudeJet.fromReferenceValues a.mass a.axialCoupling a.decayConstant (a.scaleValue w) c s r d
      j.AdmissibleOn a.pionMass (a.momentumValue p) (Set.range a.scaleValue) ∧
      IsOpen (Set.range a.scaleValue) ∧ IsPreconnected (Set.range a.scaleValue) ∧
      (∀ t, 1 - a.mass / (4 * Real.pi) * c * (a.scaleValue t - a.scaleValue w) ≠ 0) ∧
      j.couplings.axialCoupling ≠ 0 ∧ c ≠ 0 ∧ a.ReadoutAt p j) := by
  apply propext
  constructor
  · rintro ⟨⟨c, s, r, d, w, domain, regular, axial, contact, readout⟩, opened, connected⟩
    exact ⟨c, s, r, d, w, domain, opened, connected, regular, axial, contact, readout⟩
  · rintro ⟨c, s, r, d, w, domain, opened, connected, regular, axial, contact, readout⟩
    exact ⟨⟨c, s, r, d, w, domain, regular, axial, contact, readout⟩, opened, connected⟩

example (p : P) : a.CalibratedAt p =
    (∃ c s r d : Real, ∃ w : S,
      let j := PionAmplitudeJet.fromReferenceValues a.mass a.axialCoupling a.decayConstant (a.scaleValue w) c s r d
      j.AdmissibleOn a.pionMass (a.momentumValue p) (Set.range a.scaleValue) ∧
      (∀ t, 1 - a.mass / (4 * Real.pi) * c * (a.scaleValue t - a.scaleValue w) ≠ 0) ∧
      j.couplings.axialCoupling ≠ 0 ∧ c ≠ 0 ∧ a.ReadoutAt p j) := rfl

example (p : P) : a.CalculationAt p =
    (a.CalibratedAt p ∧ IsOpen (Set.range a.scaleValue) ∧ IsPreconnected (Set.range a.scaleValue)) := rfl

example : a.CalculationFamily =
    (∃ c s r d : Real, ∃ w : S,
      let j := PionAmplitudeJet.fromReferenceValues a.mass a.axialCoupling a.decayConstant (a.scaleValue w) c s r d
      IsOpen (Set.range a.scaleValue) ∧ IsPreconnected (Set.range a.scaleValue) ∧
      (∀ t, 1 - a.mass / (4 * Real.pi) * c * (a.scaleValue t - a.scaleValue w) ≠ 0) ∧
      j.couplings.axialCoupling ≠ 0 ∧ c ≠ 0 ∧
      ∀ p, a.selectedMomentum p ->
        j.AdmissibleOn a.pionMass (a.momentumValue p) (Set.range a.scaleValue) ∧ a.ReadoutAt p j) := rfl

example (p : P) : a.RequiresMassInsertionAt p =
    ((∀ s t, a.withMassInsertion s p = a.withMassInsertion t p) ∧
      ∃ s t, a.withoutMassInsertion s p ≠ a.withoutMassInsertion t p) := rfl
