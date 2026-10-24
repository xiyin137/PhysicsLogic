import PhysicsLogic.Papers.KaplanSavageWise1998.PionAmplitudeJetFlow

/-!
# The Singlet Counterterm Argument's Coefficient Data

This is the selected printed-equation-(15) argument, including its readout, not
the whole nuclear-scattering framework. The nine fields retain physical
constants, sampled kinematics, the selected momentum family, and both
coefficient pairs. Identification with the singlet graphs and validity
of the retained expansion remain external. No fit or coupled-channel data
are needed by this calculation; the paper adapter proves the exact bridge.
Each pair is (A_{-1}, A_0) in common-soft scaling, not a fixed-mass
Taylor expansion. Higher coefficients are not part of this interface;
the paper adapter retains them and proves the exact retained-order bridge.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.KaplanSavageWise1998

structure PionCoefficientData (Scale Momentum : Type*) where
  mass : Real
  axialCoupling : Real
  decayConstant : Real
  pionMass : Real
  scaleValue : Scale -> Real
  momentumValue : Momentum -> Real
  selectedMomentum : Momentum -> Prop
  withMassInsertion : Scale -> Momentum -> Complex × Complex
  withoutMassInsertion : Scale -> Momentum -> Complex × Complex

namespace PionCoefficientData
noncomputable section
variable {Scale Momentum : Type*}

def ReadoutAt (data : PionCoefficientData Scale Momentum)
    (momentum : Momentum) (jet : PionAmplitudeJet) : Prop :=
  ∀ scale,
    (data.withMassInsertion scale momentum).1 =
      jet.leadingCoefficient (data.momentumValue momentum) (data.scaleValue scale) ∧
    (data.withoutMassInsertion scale momentum).1 =
      jet.leadingCoefficient (data.momentumValue momentum) (data.scaleValue scale) ∧
    (data.withMassInsertion scale momentum).2 =
      jet.firstCoefficient data.pionMass (data.momentumValue momentum) (data.scaleValue scale) ∧
    (data.withoutMassInsertion scale momentum).2 =
      jet.withoutMassInsertion.firstCoefficient data.pionMass
        (data.momentumValue momentum) (data.scaleValue scale)

/-- One global calibration of the sampled coefficients. The sampled scales
need not form a continuum; positivity and the excluded contact pole remain. -/
def CalibratedAt (data : PionCoefficientData Scale Momentum) (momentum : Momentum) : Prop :=
  ∃ c s r d : Real, ∃ witness : Scale,
    let jet := PionAmplitudeJet.fromReferenceValues data.mass data.axialCoupling data.decayConstant
      (data.scaleValue witness) c s r d
    jet.AdmissibleOn data.pionMass (data.momentumValue momentum) (Set.range data.scaleValue) ∧
    (∀ scale, 1 - data.mass / (4 * Real.pi) * c *
      (data.scaleValue scale - data.scaleValue witness) ≠ 0) ∧
    jet.couplings.axialCoupling ≠ 0 ∧ c ≠ 0 ∧
    data.ReadoutAt momentum jet

/-- The original continuous-domain contract, retained for the differential
running equivalence. These topological clauses are not needed after calibration. -/
def CalculationAt (data : PionCoefficientData Scale Momentum) (momentum : Momentum) : Prop :=
  data.CalibratedAt momentum ∧ IsOpen (Set.range data.scaleValue) ∧
    IsPreconnected (Set.range data.scaleValue)

/-- One reference-scale choice before the momentum quantifier. -/
def CalculationFamily (data : PionCoefficientData Scale Momentum) : Prop :=
  ∃ c s r d : Real, ∃ witness : Scale,
    let jet := PionAmplitudeJet.fromReferenceValues data.mass data.axialCoupling data.decayConstant
      (data.scaleValue witness) c s r d
    IsOpen (Set.range data.scaleValue) ∧
    IsPreconnected (Set.range data.scaleValue) ∧
    (∀ scale, 1 - data.mass / (4 * Real.pi) * c *
      (data.scaleValue scale - data.scaleValue witness) ≠ 0) ∧
    jet.couplings.axialCoupling ≠ 0 ∧ c ≠ 0 ∧
    ∀ momentum, data.selectedMomentum momentum ->
      jet.AdmissibleOn data.pionMass (data.momentumValue momentum) (Set.range data.scaleValue) ∧
      data.ReadoutAt momentum jet

def RequiresMassInsertionAt (data : PionCoefficientData Scale Momentum) (momentum : Momentum) : Prop :=
  (∀ left right,
    data.withMassInsertion left momentum = data.withMassInsertion right momentum) ∧
  (∃ left right,
    data.withoutMassInsertion left momentum ≠ data.withoutMassInsertion right momentum)

theorem calculation_at_iff_reference_domain (data : PionCoefficientData Scale Momentum)
    (momentum : Momentum) :
    data.CalculationAt momentum ↔
      ∃ c s r d : Real, ∃ witness : Scale,
        let jet := PionAmplitudeJet.fromReferenceValues data.mass data.axialCoupling data.decayConstant
          (data.scaleValue witness) c s r d
        jet.AdmissibleOn data.pionMass (data.momentumValue momentum) (Set.range data.scaleValue) ∧
        IsOpen (Set.range data.scaleValue) ∧ IsPreconnected (Set.range data.scaleValue) ∧
        (∀ scale, 1 - data.mass / (4 * Real.pi) * c *
          (data.scaleValue scale - data.scaleValue witness) ≠ 0) ∧
        jet.couplings.axialCoupling ≠ 0 ∧ c ≠ 0 ∧ data.ReadoutAt momentum jet := by
  constructor
  · rintro ⟨⟨c, s, r, d, witness, domain, regular, axial, contact, readout⟩, openScales, connected⟩
    exact ⟨c, s, r, d, witness, domain, openScales, connected, regular, axial, contact, readout⟩
  · rintro ⟨c, s, r, d, witness, domain, openScales, connected, regular, axial, contact, readout⟩
    exact ⟨⟨c, s, r, d, witness, domain, regular, axial, contact, readout⟩, openScales, connected⟩

/-- Calibration already ensures the retained prediction is constant with
graph V. Two distinct sampled scale values are necessary and sufficient to
detect its omission; openness and connectedness supply no additional content. -/
theorem calibrated_counterterm_iff_separated_scales (data : PionCoefficientData Scale Momentum)
    (momentum : Momentum) (calibrated : data.CalibratedAt momentum) :
    data.RequiresMassInsertionAt momentum ↔
      ∃ left right, data.scaleValue left ≠ data.scaleValue right := by
  obtain ⟨c, s, r, d, witness, domain, regular, axial, contact, readout⟩ := calibrated
  let jet := PionAmplitudeJet.fromReferenceValues data.mass data.axialCoupling data.decayConstant
    (data.scaleValue witness) c s r d
  have referencePositive := domain.2.2.2 _ ⟨witness, rfl⟩
  have constant (scale : Scale) := PionAmplitudeJet.reference_coefficients_agree_at_any_regular_scale
    data.mass data.axialCoupling data.decayConstant (data.scaleValue witness) c s r d
    data.pionMass (data.momentumValue momentum) (data.scaleValue scale)
    referencePositive domain.2.1 domain.2.2.1 (domain.2.2.2 _ ⟨scale, rfl⟩) (regular scale)
  have withConstant (left right : Scale) :
      data.withMassInsertion left momentum = data.withMassInsertion right momentum := by
    apply Prod.ext
    · exact (readout left).1.trans ((constant left).1.trans
        ((constant right).1.symm.trans (readout right).1.symm))
    · exact (readout left).2.2.1.trans ((constant left).2.trans
        ((constant right).2.symm.trans (readout right).2.2.1.symm))
  have withoutEq (left right : Scale) :
      data.withoutMassInsertion left momentum = data.withoutMassInsertion right momentum ↔
        data.scaleValue left = data.scaleValue right := by
    have firstEq := PionAmplitudeJet.reference_omission_agrees_iff_scales_agree
      data.mass data.axialCoupling data.decayConstant (data.scaleValue witness) c s r d
      data.pionMass (data.momentumValue momentum) (data.scaleValue left) (data.scaleValue right)
      domain.1 referencePositive domain.2.1 domain.2.2.1
      (domain.2.2.2 _ ⟨left, rfl⟩) (domain.2.2.2 _ ⟨right, rfl⟩)
      axial contact (regular left) (regular right)
    constructor
    · intro same
      apply firstEq.mp
      exact (readout left).2.2.2.symm.trans ((congrArg Prod.snd same).trans (readout right).2.2.2)
    · intro same
      apply Prod.ext
      · exact (readout left).2.1.trans (same ▸ (readout right).2.1.symm)
      · exact (readout left).2.2.2.trans ((firstEq.mpr same).trans (readout right).2.2.2.symm)
  constructor
  · rintro ⟨_, left, right, different⟩
    exact ⟨left, right, fun same => different ((withoutEq left right).mpr same)⟩
  · rintro ⟨left, right, different⟩
    exact ⟨withConstant, left, right, fun same => different ((withoutEq left right).mp same)⟩

theorem calculation_has_separated_scales (data : PionCoefficientData Scale Momentum)
    (momentum : Momentum) (calculation : data.CalculationAt momentum) :
    ∃ left right, data.scaleValue left ≠ data.scaleValue right := by
  obtain ⟨_, _, _, _, witness, _⟩ := calculation.1
  obtain ⟨a, b, ordered, inside⟩ := calculation.2.1.exists_Ioo_subset ⟨_, witness, rfl⟩
  obtain ⟨x, ax, xb⟩ := exists_between ordered
  obtain ⟨y, xy, yb⟩ := exists_between xb
  obtain ⟨left, leftValue⟩ := inside ⟨ax, xb⟩
  obtain ⟨right, rightValue⟩ := inside ⟨lt_trans ax xy, yb⟩
  exact ⟨left, right, by rw [leftValue, rightValue]; exact ne_of_lt xy⟩

theorem family_specializes_at_momentum (data : PionCoefficientData Scale Momentum)
    (momentum : Momentum) (family : data.CalculationFamily)
    (inside : data.selectedMomentum momentum) : data.CalculationAt momentum := by
  obtain ⟨c, s, r, d, witness, openScales, connected, regular,
    axialNonzero, contactNonzero, readouts⟩ := family
  obtain ⟨domain, readout⟩ := readouts momentum inside
  exact ⟨⟨c, s, r, d, witness, domain, regular, axialNonzero, contactNonzero, readout⟩,
    openScales, connected⟩

/-- The complete readout-level inference uses the actual coefficient/RG
calculation, including a nonzero interacting witness and the sampled domain. -/
theorem calculation_requires_mass_insertion (data : PionCoefficientData Scale Momentum)
    (momentum : Momentum) (calculation : data.CalculationAt momentum) :
    data.RequiresMassInsertionAt momentum := by
  exact (data.calibrated_counterterm_iff_separated_scales momentum calculation.1).mpr
    (data.calculation_has_separated_scales momentum calculation)

theorem calculation_exposes_a_nonzero_insertion (data : PionCoefficientData Scale Momentum)
    (momentum : Momentum) (calculation : data.CalculationAt momentum) :
    ∃ scale, (data.withMassInsertion scale momentum).2 ≠ (data.withoutMassInsertion scale momentum).2 := by
  classical
  obtain ⟨constant, left, right, different⟩ :=
    data.calculation_requires_mass_insertion momentum calculation
  obtain ⟨_, _, _, _, _, _, _, _, _, readout⟩ := calculation.1
  by_contra absent
  push_neg at absent
  apply different
  apply Prod.ext
  · exact (readout left).2.1.trans ((readout left).1.symm.trans
      ((congrArg Prod.fst (constant left right)).trans ((readout right).1.trans (readout right).2.1.symm)))
  · exact (absent left).symm.trans ((congrArg Prod.snd (constant left right)).trans (absent right))

/-- An exact change of readout, not a separately assigned phase-invariance
predicate. The normalization and regular leading S-matrices are explicit;
the calculation below derives these conditions on its physical domain. -/
theorem counterterm_requirement_iff_scattering_readout
    (data : PionCoefficientData Scale Momentum) (momentum : Momentum)
    (massNonzero : data.mass ≠ 0) (momentumNonzero : data.momentumValue momentum ≠ 0)
    (regular : ∀ scale,
      (PionAmplitudeJet.retainedScatteringReadout data.mass (data.momentumValue momentum)
        (data.withMassInsertion scale momentum)).1 ≠ 0 ∧
      (PionAmplitudeJet.retainedScatteringReadout data.mass (data.momentumValue momentum)
        (data.withoutMassInsertion scale momentum)).1 ≠ 0) :
    let observe := PionAmplitudeJet.retainedScatteringReadout data.mass (data.momentumValue momentum)
    data.RequiresMassInsertionAt momentum ↔
      (∀ left right, observe (data.withMassInsertion left momentum) =
        observe (data.withMassInsertion right momentum)) ∧
      (∃ left right, observe (data.withoutMassInsertion left momentum) ≠
        observe (data.withoutMassInsertion right momentum)) := by
  let observe := PionAmplitudeJet.retainedScatteringReadout data.mass (data.momentumValue momentum)
  constructor
  · rintro ⟨constant, left, right, different⟩
    refine ⟨fun left right => congrArg observe (constant left right), left, right, ?_⟩
    intro equal
    exact different ((PionAmplitudeJet.retained_scattering_readout_eq_iff _ _ _ _
      massNonzero momentumNonzero (regular left).2).mp equal)
  · rintro ⟨constant, left, right, different⟩
    refine ⟨fun left right => (PionAmplitudeJet.retained_scattering_readout_eq_iff _ _ _ _
      massNonzero momentumNonzero (regular left).1).mp (constant left right), left, right, ?_⟩
    intro equal
    exact different (congrArg observe equal)

/-- The same coefficient calculation has a unitary leading elastic value
and real local phase increments. Removing graph V preserves the leading
value but makes the first phase increment depend on subtraction scale.
No extra phase data, branch choice, fit or truncation bound is assumed. -/
theorem calibrated_scattering_readout_requires_mass_insertion
    (data : PionCoefficientData Scale Momentum) (momentum : Momentum)
    (calibrated : data.CalibratedAt momentum)
    (separated : ∃ left right, data.scaleValue left ≠ data.scaleValue right) :
    let observe := PionAmplitudeJet.retainedScatteringReadout data.mass (data.momentumValue momentum)
    (∀ scale,
      Complex.normSq (observe (data.withMassInsertion scale momentum)).1 = 1 ∧
      Complex.normSq (observe (data.withoutMassInsertion scale momentum)).1 = 1 ∧
      (observe (data.withMassInsertion scale momentum)).2.im = 0 ∧
      (observe (data.withoutMassInsertion scale momentum)).2.im = 0) ∧
    (∀ left right, observe (data.withMassInsertion left momentum) =
      observe (data.withMassInsertion right momentum)) ∧
    (∀ left right, (observe (data.withoutMassInsertion left momentum)).1 =
      (observe (data.withoutMassInsertion right momentum)).1) ∧
    (∃ left right, (observe (data.withoutMassInsertion left momentum)).2 ≠
      (observe (data.withoutMassInsertion right momentum)).2) := by
  let observe := PionAmplitudeJet.retainedScatteringReadout data.mass (data.momentumValue momentum)
  have argument := (data.calibrated_counterterm_iff_separated_scales momentum calibrated).mpr separated
  obtain ⟨c, s, r, d, witness, domain, _, _, _, readout⟩ := calibrated
  let jet := PionAmplitudeJet.fromReferenceValues data.mass data.axialCoupling data.decayConstant
    (data.scaleValue witness) c s r d
  have massPositive : 0 < data.mass := domain.1.1
  have momentumPositive : 0 < data.momentumValue momentum := domain.2.2.1
  have withReadback (scale : Scale) : data.withMassInsertion scale momentum =
      (jet.leadingCoefficient (data.momentumValue momentum) (data.scaleValue scale),
       jet.firstCoefficient data.pionMass (data.momentumValue momentum) (data.scaleValue scale)) :=
    Prod.ext (readout scale).1 (readout scale).2.2.1
  have withoutReadback (scale : Scale) : data.withoutMassInsertion scale momentum =
      (jet.withoutMassInsertion.leadingCoefficient (data.momentumValue momentum) (data.scaleValue scale),
       jet.withoutMassInsertion.firstCoefficient data.pionMass (data.momentumValue momentum) (data.scaleValue scale)) :=
    Prod.ext (readout scale).2.1 (readout scale).2.2.2
  have physical : ∀ scale,
      Complex.normSq (observe (data.withMassInsertion scale momentum)).1 = 1 ∧
      Complex.normSq (observe (data.withoutMassInsertion scale momentum)).1 = 1 ∧
      (observe (data.withMassInsertion scale momentum)).2.im = 0 ∧
      (observe (data.withoutMassInsertion scale momentum)).2.im = 0 := by
    intro scale
    rw [withReadback, withoutReadback]
    exact ⟨jet.retained_scattering_readout_has_unitary_leading_value _ _ _ momentumPositive,
      jet.withoutMassInsertion.retained_scattering_readout_has_unitary_leading_value _ _ _ momentumPositive,
      jet.first_phase_increment_is_real _ _ _ domain.2.1 momentumPositive (domain.2.2.2 _ ⟨scale, rfl⟩),
      jet.withoutMassInsertion.first_phase_increment_is_real _ _ _ domain.2.1 momentumPositive
        (domain.2.2.2 _ ⟨scale, rfl⟩)⟩
  have regular : ∀ scale,
      (observe (data.withMassInsertion scale momentum)).1 ≠ 0 ∧
      (observe (data.withoutMassInsertion scale momentum)).1 ≠ 0 := by
    intro scale
    constructor
    · intro zero
      have norm := (physical scale).1
      rw [zero] at norm
      norm_num at norm
    · intro zero
      have norm := (physical scale).2.1
      rw [zero] at norm
      norm_num at norm
  have observed := (data.counterterm_requirement_iff_scattering_readout momentum
    (ne_of_gt massPositive) (ne_of_gt momentumPositive) regular).mp argument
  have sameLeading (scale : Scale) : (observe (data.withoutMassInsertion scale momentum)).1 =
      (observe (data.withMassInsertion scale momentum)).1 := by
    dsimp only [observe, PionAmplitudeJet.retainedScatteringReadout]
    rw [(readout scale).2.1, (readout scale).1]
  have constantLeading (left right : Scale) :
      (observe (data.withoutMassInsertion left momentum)).1 =
        (observe (data.withoutMassInsertion right momentum)).1 :=
    (sameLeading left).trans ((congrArg Prod.fst (observed.1 left right)).trans (sameLeading right).symm)
  obtain ⟨left, right, different⟩ := observed.2
  exact ⟨physical, observed.1, constantLeading, left, right,
    fun equal => different (Prod.ext (constantLeading left right) equal)⟩

/-- Compatibility with the original open, connected source contract. The
deduction uses only its calibration and the existence of distinct scales. -/
theorem calculation_requires_mass_insertion_in_scattering_readout
    (data : PionCoefficientData Scale Momentum) (momentum : Momentum)
    (calculation : data.CalculationAt momentum) :
    let observe := PionAmplitudeJet.retainedScatteringReadout data.mass (data.momentumValue momentum)
    (∀ scale,
      Complex.normSq (observe (data.withMassInsertion scale momentum)).1 = 1 ∧
      Complex.normSq (observe (data.withoutMassInsertion scale momentum)).1 = 1 ∧
      (observe (data.withMassInsertion scale momentum)).2.im = 0 ∧
      (observe (data.withoutMassInsertion scale momentum)).2.im = 0) ∧
    (∀ left right, observe (data.withMassInsertion left momentum) =
      observe (data.withMassInsertion right momentum)) ∧
    (∀ left right, (observe (data.withoutMassInsertion left momentum)).1 =
      (observe (data.withoutMassInsertion right momentum)).1) ∧
    (∃ left right, (observe (data.withoutMassInsertion left momentum)).2 ≠
      (observe (data.withoutMassInsertion right momentum)).2) := by
  exact data.calibrated_scattering_readout_requires_mass_insertion momentum calculation.1
    (data.calculation_has_separated_scales momentum calculation)

end
end PionCoefficientData
end PhysicsLogic.Papers.KaplanSavageWise1998
