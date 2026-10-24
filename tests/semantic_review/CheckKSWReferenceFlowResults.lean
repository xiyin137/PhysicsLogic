import PhysicsLogic.Papers.KaplanSavageWise1998.PionAmplitudeJetFlow

open PhysicsLogic.Papers.KaplanSavageWise1998
open scoped Topology
noncomputable section

example (M gA f reference c s r d m p mu : Real)
    (ref : 0 < reference) (massive : 0 < m) (momentum : 0 < p) (positive : 0 < mu)
    (regular : 1 - M / (4 * Real.pi) * c * (mu - reference) ≠ 0) :
    let j := PionAmplitudeJet.fromReferenceValues M gA f reference c s r d
    j.leadingCoefficient p mu = j.leadingCoefficient p reference ∧
      j.firstCoefficient m p mu = j.firstCoefficient m p reference :=
  PhysicsLogic.Papers.KaplanSavageWise1998.PionAmplitudeJet.reference_coefficients_agree_at_any_regular_scale
    M gA f reference c s r d m p mu ref massive momentum positive regular

example (M gA f reference c s r d m p mu : Real)
    (ref : 0 < reference) (massive : 0 < m) (momentum : 0 < p) (positive : 0 < mu)
    (contact : c ≠ 0) (regular : 1 - M / (4 * Real.pi) * c * (mu - reference) ≠ 0) :
    let j := PionAmplitudeJet.fromReferenceValues M gA f reference c s r d
    j.withoutMassInsertion.firstCoefficient m p mu - j.withoutMassInsertion.firstCoefficient m p reference =
      j.couplings.pionLogPrefactor m reference p * (Real.log (mu / reference) : Complex) :=
  PhysicsLogic.Papers.KaplanSavageWise1998.PionAmplitudeJet.reference_omission_has_logarithmic_scale_difference
    M gA f reference c s r d m p mu ref massive momentum positive contact regular

example (M gA f reference c s r d m p left right : Real)
    (physical : 0 < M ∧ 0 < f) (ref : 0 < reference) (massive : 0 < m) (momentum : 0 < p)
    (leftPositive : 0 < left) (rightPositive : 0 < right) (axial : gA ≠ 0) (contact : c ≠ 0)
    (leftRegular : 1 - M / (4 * Real.pi) * c * (left - reference) ≠ 0)
    (rightRegular : 1 - M / (4 * Real.pi) * c * (right - reference) ≠ 0) :
    let j := PionAmplitudeJet.fromReferenceValues M gA f reference c s r d
    j.withoutMassInsertion.firstCoefficient m p left = j.withoutMassInsertion.firstCoefficient m p right ↔ left = right :=
  PhysicsLogic.Papers.KaplanSavageWise1998.PionAmplitudeJet.reference_omission_agrees_iff_scales_agree
    M gA f reference c s r d m p left right physical ref massive momentum leftPositive rightPositive axial contact leftRegular rightRegular

example (M gA f reference c s r d : Real) (positive : 0 < reference) :
    let j := PionAmplitudeJet.fromReferenceValues M gA f reference c s r d
    j.couplings.c0 reference = c ∧ j.firstC0 reference = s ∧
      j.couplings.c2 reference = r ∧ j.couplings.d2 reference = d :=
  PhysicsLogic.Papers.KaplanSavageWise1998.PionAmplitudeJet.reference_values_are_recovered
    M gA f reference c s r d positive

example (M gA f reference c s r d mu : Real)
    (referencePositive : 0 < reference) (positive : 0 < mu)
    (regular : 1 - M / (4 * Real.pi) * c * (mu - reference) ≠ 0) :
    (PionAmplitudeJet.fromReferenceValues M gA f reference c s r d).RunsAt mu :=
  PhysicsLogic.Papers.KaplanSavageWise1998.PionAmplitudeJet.reference_values_satisfy_the_graded_running
    M gA f reference c s r d mu referencePositive positive regular

example (j : PionAmplitudeJet) (m p : Real) (scales : Set Real)
    (domain : j.AdmissibleOn m p scales) (openScales : IsOpen scales)
    (connected : IsPreconnected scales) (running : ∀ mu ∈ scales, j.RunsAt mu)
    (reference : Real) (inside : reference ∈ scales) (nonzero : j.couplings.c0 reference ≠ 0) :
    ∀ mu ∈ scales,
      let z := 1 - j.couplings.mass / (4 * Real.pi) * j.couplings.c0 reference * (mu - reference)
      z ≠ 0 ∧ j.couplings.c0 mu ≠ 0 ∧ j.couplings.c0 mu = j.couplings.c0 reference / z :=
  PhysicsLogic.Papers.KaplanSavageWise1998.PionAmplitudeJet.reference_contact_controls_the_whole_domain
    j m p scales domain openScales connected running reference inside nonzero

example (j : PionAmplitudeJet) (m p : Real) (scales : Set Real)
    (domain : j.AdmissibleOn m p scales) (openScales : IsOpen scales)
    (connected : IsPreconnected scales) (running : ∀ mu ∈ scales, j.RunsAt mu)
    (reference : Real) (inside : reference ∈ scales) (nonzero : j.couplings.c0 reference ≠ 0) :
    let reconstructed := PionAmplitudeJet.fromReferenceValues j.couplings.mass j.couplings.axialCoupling
      j.couplings.pionDecayConstant reference (j.couplings.c0 reference)
      (j.firstC0 reference) (j.couplings.c2 reference) (j.couplings.d2 reference)
    ∀ mu ∈ scales,
      1 - j.couplings.mass / (4 * Real.pi) * j.couplings.c0 reference * (mu - reference) ≠ 0 ∧
      j.couplings.c0 mu = reconstructed.couplings.c0 mu ∧ j.firstC0 mu = reconstructed.firstC0 mu ∧
      j.couplings.c2 mu = reconstructed.couplings.c2 mu ∧ j.couplings.d2 mu = reconstructed.couplings.d2 mu :=
  PhysicsLogic.Papers.KaplanSavageWise1998.PionAmplitudeJet.graded_running_is_determined_by_one_scale
    j m p scales domain openScales connected running reference inside nonzero

example (j : PionAmplitudeJet) (m p : Real) (scales : Set Real)
    (domain : j.AdmissibleOn m p scales) (openScales : IsOpen scales)
    (connected : IsPreconnected scales) (reference : Real) (inside : reference ∈ scales)
    (nonzero : j.couplings.c0 reference ≠ 0) :
    (∀ mu ∈ scales, j.RunsAt mu) ↔
      let reconstructed := PionAmplitudeJet.fromReferenceValues j.couplings.mass j.couplings.axialCoupling
        j.couplings.pionDecayConstant reference (j.couplings.c0 reference)
        (j.firstC0 reference) (j.couplings.c2 reference) (j.couplings.d2 reference)
      ∀ mu ∈ scales,
        1 - j.couplings.mass / (4 * Real.pi) * j.couplings.c0 reference * (mu - reference) ≠ 0 ∧
        j.couplings.c0 mu = reconstructed.couplings.c0 mu ∧ j.firstC0 mu = reconstructed.firstC0 mu ∧
        j.couplings.c2 mu = reconstructed.couplings.c2 mu ∧ j.couplings.d2 mu = reconstructed.couplings.d2 mu :=
  PhysicsLogic.Papers.KaplanSavageWise1998.PionAmplitudeJet.graded_running_iff_reference_reconstruction
    j m p scales domain openScales connected reference inside nonzero

example (left right : PionAmplitudeJet) (m p mu : Real)
    (mass : left.couplings.mass = right.couplings.mass)
    (axial : left.couplings.axialCoupling = right.couplings.axialCoupling)
    (decay : left.couplings.pionDecayConstant = right.couplings.pionDecayConstant)
    (c : left.couplings.c0 mu = right.couplings.c0 mu) (s : left.firstC0 mu = right.firstC0 mu)
    (r : left.couplings.c2 mu = right.couplings.c2 mu) (d : left.couplings.d2 mu = right.couplings.d2 mu) :
    left.leadingCoefficient p mu = right.leadingCoefficient p mu ∧
      left.firstCoefficient m p mu = right.firstCoefficient m p mu ∧
      left.withoutMassInsertion.firstCoefficient m p mu = right.withoutMassInsertion.firstCoefficient m p mu :=
  PhysicsLogic.Papers.KaplanSavageWise1998.PionAmplitudeJet.retained_predictions_eq_of_contact_values
    left right m p mu mass axial decay c s r d

-- The reference data recover the existing interacting, scale-running model.
example (mu : Real) (positive : 0 < mu) :
    let j := PionAmplitudeJet.fromReferenceValues (4 * Real.pi) 1 1 1 (-1) (-1 / 2) 0 0
    j.couplings.c0 mu = PionAmplitudeJet.Diagnostics.unitaryJet.couplings.c0 mu ∧
      j.firstC0 mu = PionAmplitudeJet.Diagnostics.unitaryJet.firstC0 mu ∧
      j.couplings.c2 mu = PionAmplitudeJet.Diagnostics.unitaryJet.couplings.c2 mu ∧
      j.couplings.d2 mu = PionAmplitudeJet.Diagnostics.unitaryJet.couplings.d2 mu := by
  simp [PionAmplitudeJet.fromReferenceValues, PionAmplitudeJet.Diagnostics.unitaryJet,
    PionAmplitudeJetCalculus.Diagnostic.unitaryLeadingFlow, Real.pi_ne_zero]
  constructor <;> ring

-- Positive scales alone do not exclude a pole in the reconstructed flow.
example : ¬ ∀ mu > (0 : Real),
    1 - (4 * Real.pi) / (4 * Real.pi) * 1 * (mu - 1) ≠ 0 := by
  intro regular
  have atPole := regular 2 (by norm_num)
  norm_num [Real.pi_ne_zero] at atPole
  exact atPole (sub_self (1 : Real))

private def changedOutside : PionAmplitudeJet :=
  { PionAmplitudeJet.Diagnostics.unitaryJet with couplings :=
      { PionAmplitudeJet.Diagnostics.unitaryJet.couplings with c2 := fun mu => if 0 < mu then 0 else 1 } }

-- The complete positive-scale running does not determine data outside it.
example : (∀ mu > 0, changedOutside.RunsAt mu) ∧ changedOutside ≠ PionAmplitudeJet.Diagnostics.unitaryJet := by
  constructor
  · intro mu positive
    have running := PionAmplitudeJet.Diagnostics.unitary_jet_runs mu positive
    refine ⟨running.1, running.2.1, ?_, running.2.2.2⟩
    have derivative : HasDerivAt (fun v : Real => if 0 < v then (0 : Real) else 1) 0 mu := by
      apply (hasDerivAt_const mu (0 : Real)).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioi.mem_nhds positive] with v hv
      exact if_pos hv
    simpa only [changedOutside, if_pos positive, mul_zero] using derivative
  · intro equal
    have values := congrArg (fun j : PionAmplitudeJet => j.couplings.c2 (-1)) equal
    norm_num [changedOutside, PionAmplitudeJet.Diagnostics.unitaryJet,
      PionAmplitudeJetCalculus.Diagnostic.unitaryLeadingFlow] at values

example (left right : PionAmplitudeJet) (p mu : Real) (positive : 0 < p)
    (mass : left.couplings.mass = right.couplings.mass) :
    left.leadingCoefficient p mu = right.leadingCoefficient p mu ↔
      left.couplings.c0 mu = right.couplings.c0 mu :=
  PhysicsLogic.Papers.KaplanSavageWise1998.PionAmplitudeJet.leading_coefficient_eq_iff_contact_eq
    left right p mu positive mass

example :
    let left := PionAmplitudeJet.fromReferenceValues (4 * Real.pi) 1 1 1 (-1) (-1 / 2) 0 0
    let right := PionAmplitudeJet.fromReferenceValues (4 * Real.pi) 1 1 1 (-1 / 2) (-1 / 2) 0 0
    (left.AdmissibleOn 1 1 (Set.Ioi 0) ∧ right.AdmissibleOn 1 2 (Set.Ioi 0) ∧
      ∀ mu > 0, left.RunsAt mu ∧ right.RunsAt mu) ∧
    ¬ ∃ shared : PionAmplitudeJet, shared.couplings.mass = 4 * Real.pi ∧
      shared.leadingCoefficient 1 1 = left.leadingCoefficient 1 1 ∧
      shared.leadingCoefficient 2 1 = right.leadingCoefficient 2 1 :=
  PhysicsLogic.Papers.KaplanSavageWise1998.PionAmplitudeJet.Diagnostics.separate_momentum_models_need_not_share_a_leading_contact

#print axioms PhysicsLogic.Papers.KaplanSavageWise1998.PionAmplitudeJet.graded_running_iff_reference_reconstruction
