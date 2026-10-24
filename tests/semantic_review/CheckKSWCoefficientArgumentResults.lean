import PhysicsLogic.Papers.KaplanSavageWise1998.PionCoefficientArgument

open PhysicsLogic.Papers.KaplanSavageWise1998

example {S P : Type} (a : PionCoefficientData S P) (p : P) :
    a.CalculationAt p ↔
      ∃ c s r d : Real, ∃ w : S,
        let j := PionAmplitudeJet.fromReferenceValues a.mass a.axialCoupling a.decayConstant (a.scaleValue w) c s r d
        j.AdmissibleOn a.pionMass (a.momentumValue p) (Set.range a.scaleValue) ∧
        IsOpen (Set.range a.scaleValue) ∧ IsPreconnected (Set.range a.scaleValue) ∧
        (∀ t, 1 - a.mass / (4 * Real.pi) * c * (a.scaleValue t - a.scaleValue w) ≠ 0) ∧
        j.couplings.axialCoupling ≠ 0 ∧ c ≠ 0 ∧ a.ReadoutAt p j :=
  PhysicsLogic.Papers.KaplanSavageWise1998.PionCoefficientData.calculation_at_iff_reference_domain a p

example {S P : Type} (a : PionCoefficientData S P) (p : P) (calibrated : a.CalibratedAt p) :
    a.RequiresMassInsertionAt p ↔ ∃ s t, a.scaleValue s ≠ a.scaleValue t :=
  PhysicsLogic.Papers.KaplanSavageWise1998.PionCoefficientData.calibrated_counterterm_iff_separated_scales a p calibrated

example {S P : Type} (a : PionCoefficientData S P) (p : P) (calculation : a.CalculationAt p) :
    ∃ s t, a.scaleValue s ≠ a.scaleValue t :=
  PhysicsLogic.Papers.KaplanSavageWise1998.PionCoefficientData.calculation_has_separated_scales a p calculation

example {S P : Type} (a : PionCoefficientData S P) (p : P)
    (calibrated : a.CalibratedAt p) (separated : ∃ s t, a.scaleValue s ≠ a.scaleValue t) :
    let observe := PionAmplitudeJet.retainedScatteringReadout a.mass (a.momentumValue p)
    (∀ s,
      Complex.normSq (observe (a.withMassInsertion s p)).1 = 1 ∧
      Complex.normSq (observe (a.withoutMassInsertion s p)).1 = 1 ∧
      (observe (a.withMassInsertion s p)).2.im = 0 ∧
      (observe (a.withoutMassInsertion s p)).2.im = 0) ∧
    (∀ s t, observe (a.withMassInsertion s p) = observe (a.withMassInsertion t p)) ∧
    (∀ s t, (observe (a.withoutMassInsertion s p)).1 = (observe (a.withoutMassInsertion t p)).1) ∧
    ∃ s t, (observe (a.withoutMassInsertion s p)).2 ≠ (observe (a.withoutMassInsertion t p)).2 :=
  PhysicsLogic.Papers.KaplanSavageWise1998.PionCoefficientData.calibrated_scattering_readout_requires_mass_insertion
    a p calibrated separated

example {S P : Type} (a : PionCoefficientData S P) (p : P)
    (family : a.CalculationFamily) (inside : a.selectedMomentum p) : a.CalculationAt p :=
  PhysicsLogic.Papers.KaplanSavageWise1998.PionCoefficientData.family_specializes_at_momentum a p family inside

example {S P : Type} (a : PionCoefficientData S P) (p : P)
    (calculation : a.CalculationAt p) : a.RequiresMassInsertionAt p :=
  PhysicsLogic.Papers.KaplanSavageWise1998.PionCoefficientData.calculation_requires_mass_insertion a p calculation

example {S P : Type} (a : PionCoefficientData S P) (p : P)
    (calculation : a.CalculationAt p) :
    ∃ s, (a.withMassInsertion s p).2 ≠ (a.withoutMassInsertion s p).2 :=
  PhysicsLogic.Papers.KaplanSavageWise1998.PionCoefficientData.calculation_exposes_a_nonzero_insertion a p calculation

example {S P : Type} (a : PionCoefficientData S P) (p : P)
    (mass : a.mass ≠ 0) (momentum : a.momentumValue p ≠ 0)
    (regular : ∀ s,
      (PionAmplitudeJet.retainedScatteringReadout a.mass (a.momentumValue p) (a.withMassInsertion s p)).1 ≠ 0 ∧
      (PionAmplitudeJet.retainedScatteringReadout a.mass (a.momentumValue p) (a.withoutMassInsertion s p)).1 ≠ 0) :
    let observe := PionAmplitudeJet.retainedScatteringReadout a.mass (a.momentumValue p)
    a.RequiresMassInsertionAt p ↔
      (∀ s t, observe (a.withMassInsertion s p) = observe (a.withMassInsertion t p)) ∧
      ∃ s t, observe (a.withoutMassInsertion s p) ≠ observe (a.withoutMassInsertion t p) :=
  PhysicsLogic.Papers.KaplanSavageWise1998.PionCoefficientData.counterterm_requirement_iff_scattering_readout a p mass momentum regular

example {S P : Type} (a : PionCoefficientData S P) (p : P)
    (calculation : a.CalculationAt p) :
    let observe := PionAmplitudeJet.retainedScatteringReadout a.mass (a.momentumValue p)
    (∀ s,
      Complex.normSq (observe (a.withMassInsertion s p)).1 = 1 ∧
      Complex.normSq (observe (a.withoutMassInsertion s p)).1 = 1 ∧
      (observe (a.withMassInsertion s p)).2.im = 0 ∧
      (observe (a.withoutMassInsertion s p)).2.im = 0) ∧
    (∀ s t, observe (a.withMassInsertion s p) = observe (a.withMassInsertion t p)) ∧
    (∀ s t, (observe (a.withoutMassInsertion s p)).1 = (observe (a.withoutMassInsertion t p)).1) ∧
    ∃ s t, (observe (a.withoutMassInsertion s p)).2 ≠ (observe (a.withoutMassInsertion t p)).2 :=
  PhysicsLogic.Papers.KaplanSavageWise1998.PionCoefficientData.calculation_requires_mass_insertion_in_scattering_readout a p calculation

namespace CoefficientArgumentFixture

private abbrev Positive := {x : Real // 0 < x}
private noncomputable def jet := PionAmplitudeJet.fromReferenceValues (4 * Real.pi) 1 1 1 (-1) (-1 / 2) 0 0

-- Actual interacting retained coefficients. This is not a nuclear fit or
-- a full-EFT remainder estimate.
private noncomputable def control : PionCoefficientData Positive Positive where
  mass := 4 * Real.pi
  axialCoupling := 1
  decayConstant := 1
  pionMass := 1
  scaleValue := Subtype.val
  momentumValue := Subtype.val
  selectedMomentum := fun p => (p : Real) ≤ 1
  withMassInsertion := fun s p => (jet.leadingCoefficient p s, jet.firstCoefficient 1 p s)
  withoutMassInsertion := fun s p =>
    (jet.leadingCoefficient p s, jet.withoutMassInsertion.firstCoefficient 1 p s)

private theorem control_family : control.CalculationFamily := by
  have image : Set.range (Subtype.val : Positive -> Real) = Set.Ioi 0 := by
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      exact s.property
    · intro positive
      exact ⟨⟨x, positive⟩, rfl⟩
  refine ⟨-1, -1 / 2, 0, 0, ⟨1, by norm_num⟩, ?_, ?_, ?_, by norm_num [control, PionAmplitudeJet.fromReferenceValues], by norm_num, ?_⟩
  · change IsOpen (Set.range (Subtype.val : Positive -> Real))
    rw [image]
    exact isOpen_Ioi
  · change IsPreconnected (Set.range (Subtype.val : Positive -> Real))
    rw [image]
    exact isPreconnected_Ioi
  · intro s
    change 1 - (4 * Real.pi) / (4 * Real.pi) * (-1) * ((s : Real) - 1) ≠ 0
    rw [div_self (by positivity : (4 * Real.pi : Real) ≠ 0)]
    convert ne_of_gt s.property using 1 <;> ring
  · intro p _
    constructor
    · refine ⟨⟨?_, ?_⟩, ?_, p.property, ?_⟩
      · change 0 < 4 * Real.pi
        positivity
      · change (0 : Real) < 1
        norm_num
      · change (0 : Real) < 1
        norm_num
      · rintro mu ⟨s, rfl⟩
        exact s.property
    · intro s
      exact ⟨rfl, rfl, rfl, rfl⟩

-- Every higher-order extension has exactly the same projected data.
private noncomputable def extended (higher : Positive -> Positive -> Nat -> Complex)
    (s p : Positive) (n : Nat) : Complex :=
  if n = 0 then (control.withMassInsertion s p).1
  else if n = 1 then (control.withMassInsertion s p).2 else higher s p n

example (higher : Positive -> Positive -> Nat -> Complex) (s p : Positive) :
    (extended higher s p 0, extended higher s p 1) = control.withMassInsertion s p := rfl

example : control.RequiresMassInsertionAt ⟨1, by norm_num⟩ ∧
    (∃ s, (control.withMassInsertion s ⟨1, by norm_num⟩).2 ≠
      (control.withoutMassInsertion s ⟨1, by norm_num⟩).2) ∧
    extended (fun s _ _ => (s : Real)) ⟨1, by norm_num⟩ ⟨1, by norm_num⟩ 2 ≠
      extended (fun s _ _ => (s : Real)) ⟨2, by norm_num⟩ ⟨1, by norm_num⟩ 2 := by
  have calculation := control.family_specializes_at_momentum ⟨1, by norm_num⟩ control_family (by norm_num [control])
  exact ⟨control.calculation_requires_mass_insertion _ calculation,
    control.calculation_exposes_a_nonzero_insertion _ calculation, by norm_num [extended]⟩

example :
    let observe := PionAmplitudeJet.retainedScatteringReadout (4 * Real.pi) 1
    (∀ s,
      Complex.normSq (observe (control.withMassInsertion s ⟨1, by norm_num⟩)).1 = 1 ∧
      Complex.normSq (observe (control.withoutMassInsertion s ⟨1, by norm_num⟩)).1 = 1 ∧
      (observe (control.withMassInsertion s ⟨1, by norm_num⟩)).2.im = 0 ∧
      (observe (control.withoutMassInsertion s ⟨1, by norm_num⟩)).2.im = 0) ∧
    ∃ s t, (observe (control.withoutMassInsertion s ⟨1, by norm_num⟩)).2 ≠
      (observe (control.withoutMassInsertion t ⟨1, by norm_num⟩)).2 := by
  have calculation := control.family_specializes_at_momentum ⟨1, by norm_num⟩ control_family (by norm_num [control])
  have result := control.calculation_requires_mass_insertion_in_scattering_readout _ calculation
  exact ⟨result.1, result.2.2.2⟩

private def sampleScale (other : Positive) (label : Bool) : Positive :=
  if label then other else ⟨1, by norm_num⟩

private noncomputable def sampled (other : Positive) : PionCoefficientData Bool Positive where
  mass := control.mass
  axialCoupling := control.axialCoupling
  decayConstant := control.decayConstant
  pionMass := control.pionMass
  scaleValue := fun label => sampleScale other label
  momentumValue := control.momentumValue
  selectedMomentum := control.selectedMomentum
  withMassInsertion := fun label p => control.withMassInsertion (sampleScale other label) p
  withoutMassInsertion := fun label p => control.withoutMassInsertion (sampleScale other label) p

private theorem sampled_calibrated (other p : Positive) : (sampled other).CalibratedAt p := by
  refine ⟨-1, -1 / 2, 0, 0, false, ?_, ?_, by norm_num [sampled, control, PionAmplitudeJet.fromReferenceValues], by norm_num, ?_⟩
  · refine ⟨⟨?_, ?_⟩, ?_, p.property, ?_⟩
    · change 0 < 4 * Real.pi
      positivity
    · change (0 : Real) < 1
      norm_num
    · change (0 : Real) < 1
      norm_num
    · rintro mu ⟨label, rfl⟩
      exact (sampleScale other label).property
  · intro label
    change 1 - (4 * Real.pi) / (4 * Real.pi) * (-1) *
      ((sampleScale other label : Real) - 1) ≠ 0
    rw [div_self (by positivity : (4 * Real.pi : Real) ≠ 0)]
    convert ne_of_gt (sampleScale other label).property using 1 <;> ring
  · intro label
    exact ⟨rfl, rfl, rfl, rfl⟩

-- The interacting argument works on just two physical scale values, where
-- the original connected-domain contract is false.
example :
    (sampled ⟨2, by norm_num⟩).CalibratedAt ⟨1, by norm_num⟩ ∧
    (sampled ⟨2, by norm_num⟩).RequiresMassInsertionAt ⟨1, by norm_num⟩ ∧
    ¬ (sampled ⟨2, by norm_num⟩).CalculationAt ⟨1, by norm_num⟩ := by
  have calibrated := sampled_calibrated ⟨2, by norm_num⟩ ⟨1, by norm_num⟩
  refine ⟨calibrated, ?_, ?_⟩
  · apply ((sampled ⟨2, by norm_num⟩).calibrated_counterterm_iff_separated_scales _ calibrated).mpr
    exact ⟨false, true, by norm_num [sampled, sampleScale]⟩
  · intro calculation
    have midpoint := calculation.2.2.ordConnected.out
      (show (1 : Real) ∈ Set.range (sampled ⟨2, by norm_num⟩).scaleValue from ⟨false, rfl⟩)
      (show (2 : Real) ∈ Set.range (sampled ⟨2, by norm_num⟩).scaleValue from ⟨true, rfl⟩)
      (show (3 / 2 : Real) ∈ Set.Icc 1 2 by constructor <;> norm_num)
    obtain ⟨label, value⟩ := midpoint
    cases label <;> norm_num [sampled, sampleScale] at value

-- Two labels at one physical scale cannot diagnose scale dependence.
example :
    (sampled ⟨1, by norm_num⟩).CalibratedAt ⟨1, by norm_num⟩ ∧
    ¬ (sampled ⟨1, by norm_num⟩).RequiresMassInsertionAt ⟨1, by norm_num⟩ := by
  have calibrated := sampled_calibrated ⟨1, by norm_num⟩ ⟨1, by norm_num⟩
  refine ⟨calibrated, ?_⟩
  intro required
  obtain ⟨left, right, different⟩ :=
    ((sampled ⟨1, by norm_num⟩).calibrated_counterterm_iff_separated_scales _ calibrated).mp required
  cases left <;> cases right <;> norm_num [sampled, sampleScale] at different

example :
    let observe := PionAmplitudeJet.retainedScatteringReadout (4 * Real.pi) 1
    ∃ left right,
      (observe ((sampled ⟨2, by norm_num⟩).withoutMassInsertion left ⟨1, by norm_num⟩)).2 ≠
      (observe ((sampled ⟨2, by norm_num⟩).withoutMassInsertion right ⟨1, by norm_num⟩)).2 := by
  exact ((sampled ⟨2, by norm_num⟩).calibrated_scattering_readout_requires_mass_insertion ⟨1, by norm_num⟩
    (sampled_calibrated _ _) ⟨false, true, by norm_num [sampled, sampleScale]⟩).2.2.2

end CoefficientArgumentFixture

#print axioms PhysicsLogic.Papers.KaplanSavageWise1998.PionCoefficientData.calculation_requires_mass_insertion
#print axioms PhysicsLogic.Papers.KaplanSavageWise1998.PionCoefficientData.calculation_exposes_a_nonzero_insertion
#print axioms PhysicsLogic.Papers.KaplanSavageWise1998.PionCoefficientData.counterterm_requirement_iff_scattering_readout
#print axioms PhysicsLogic.Papers.KaplanSavageWise1998.PionCoefficientData.calculation_requires_mass_insertion_in_scattering_readout
#print axioms PhysicsLogic.Papers.KaplanSavageWise1998.PionCoefficientData.calibrated_counterterm_iff_separated_scales
#print axioms PhysicsLogic.Papers.KaplanSavageWise1998.PionCoefficientData.calibrated_scattering_readout_requires_mass_insertion
