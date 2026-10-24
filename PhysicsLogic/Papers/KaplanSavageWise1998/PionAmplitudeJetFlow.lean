import PhysicsLogic.Papers.KaplanSavageWise1998.PionAmplitudeJetCalculus

/-!
# Reference-Scale Data for the Graded Pion Amplitude

The original paper specifies running couplings by their values at one
subtraction scale, after the printed beta equations (17)-(18).
Here this is applied to the separate retained grades c,s,r,d, not to an
exact nominal C0 trajectory or a four-parameter nuclear fit. Positive
scales and the excluded running-contact pole are explicit boundaries.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Topology

namespace PhysicsLogic.Papers.KaplanSavageWise1998.PionAmplitudeJet

/-- Reconstruct the four graded contact functions from one reference scale.
The logarithm is a ratio of scales; values at poles or nonpositive scales
are totalized Lean expressions, not assertions of physical validity. -/
def fromReferenceValues (M gA f reference c s r d : Real) : PionAmplitudeJet :=
  let a := M / (4 * Real.pi)
  let h := gA ^ 2 / f ^ 2
  let z := fun mu : Real => 1 - a * c * (mu - reference)
  { couplings := {
      mass := M
      axialCoupling := gA
      pionDecayConstant := f
      c0 := fun mu => c / z mu
      c2 := fun mu => r / z mu ^ 2
      d2 := fun mu => (d + a ^ 2 * h * c ^ 2 / 2 * Real.log (mu / reference)) / z mu ^ 2 }
    firstC0 := fun mu => (s + h / 2) / z mu ^ 2 - h / 2 }

theorem reference_values_are_recovered (M gA f reference c s r d : Real)
    (positive : 0 < reference) :
    let j := fromReferenceValues M gA f reference c s r d
    j.couplings.c0 reference = c ∧ j.firstC0 reference = s ∧
      j.couplings.c2 reference = r ∧ j.couplings.d2 reference = d := by
  simp [fromReferenceValues, ne_of_gt positive]

open PionAmplitudeJetCalculus in
private theorem reference_transfer_algebra
    (c s r d a x h m pSquared kII kIII kIV step logRatio : Complex)
    (massive : m ≠ 0) (regular : 1 + c * a * x ≠ 0)
    (transfer : 1 - a * c * step ≠ 0) :
    let z := 1 - a * c * step;
    -((s + h / 2) / z ^ 2 - h / 2) / (1 + (c / z) * a * (x + step)) ^ 2 +
      normalizedSubleading (c / z) (r / z ^ 2)
        ((d + a ^ 2 * h * c ^ 2 / 2 * logRatio) / z ^ 2)
        a (x + step) h m pSquared kII kIII (kIV + logRatio) =
      -s / (1 + c * a * x) ^ 2 +
        normalizedSubleading c r d a x h m pSquared kII kIII kIV := by
  let z := 1 - a * c * step
  have zNonzero : z ≠ 0 := transfer
  have dressing : 1 + (c / z) * a * (x + step) = (1 + c * a * x) / z := by
    field_simp [z, transfer]
    ring
  change -((s + h / 2) / z ^ 2 - h / 2) / _ + _ = _
  dsimp [normalizedSubleading]
  rw [dressing]
  dsimp only [z]
  generalize hD : 1 + c * a * x = den at regular ⊢
  field_simp [transfer, regular, massive]
  rw [← hD]
  ring

/-- Once the four reference values are fixed, scale cancellation is an
algebraic identity at every positive regular scale. No open or connected
set of sampled scales is needed for this direction of the argument. -/
theorem reference_coefficients_agree_at_any_regular_scale
    (M gA f reference c s r d m p mu : Real)
    (referencePositive : 0 < reference) (massive : 0 < m)
    (momentum : 0 < p) (positive : 0 < mu)
    (regular : 1 - M / (4 * Real.pi) * c * (mu - reference) ≠ 0) :
    let jet := fromReferenceValues M gA f reference c s r d
    jet.leadingCoefficient p mu = jet.leadingCoefficient p reference ∧
      jet.firstCoefficient m p mu = jet.firstCoefficient m p reference := by
  let jet := fromReferenceValues M gA f reference c s r d
  let a := M / (4 * Real.pi)
  let h := gA ^ 2 / f ^ 2
  let z := 1 - a * c * (mu - reference)
  have zNonzero : (z : Complex) ≠ 0 := Complex.ofReal_ne_zero.mpr regular
  have refValues := reference_values_are_recovered M gA f reference c s r d referencePositive
  have refDressing : jet.couplings.pionDiagramDenominator reference p =
      1 + (c : Complex) * (a : Complex) * ((reference : Complex) + Complex.I * p) := by
    rw [← PionAmplitudeJetCalculus.source_denominator]
    change 1 + (jet.couplings.c0 reference : Complex) * (a : Complex) *
      ((reference : Complex) + Complex.I * p) = _
    rw [refValues.1]
  have refRegular : 1 + (c : Complex) * (a : Complex) *
      ((reference : Complex) + Complex.I * p) ≠ 0 := by
    rw [← refDressing]
    exact jet.couplings.real_dressing_cannot_vanish_at_positive_momentum reference p momentum
  have transfer : 1 - (a : Complex) * c * ((mu : Complex) - reference) ≠ 0 := by
    exact_mod_cast regular
  have logRatio : Real.log (mu / reference) = Real.log mu - Real.log reference :=
    Real.log_div (ne_of_gt positive) (ne_of_gt referencePositive)
  have muDressing : jet.couplings.pionDiagramDenominator mu p =
      (1 + (c : Complex) * (a : Complex) * ((reference : Complex) + Complex.I * p)) /
        (z : Complex) := by
    rw [← PionAmplitudeJetCalculus.source_denominator]
    change 1 + ((c / z : Real) : Complex) * (a : Complex) *
      ((mu : Complex) + Complex.I * p) = _
    push_cast
    field_simp
    dsimp [z]
    push_cast
    ring
  constructor
  · change -(jet.couplings.c0 mu : Complex) / jet.couplings.pionDiagramDenominator mu p =
      -(jet.couplings.c0 reference : Complex) / jet.couplings.pionDiagramDenominator reference p
    rw [muDressing, refDressing, refValues.1]
    change -((c / z : Real) : Complex) / _ = _
    push_cast
    field_simp
  · rw [jet.first_coefficient_eq_normal_form m p mu massive positive,
      jet.first_coefficient_eq_normal_form m p reference massive referencePositive]
    have identity := reference_transfer_algebra (c : Complex) s r d a
      ((reference : Complex) + Complex.I * p) h m (p ^ 2)
      (PionAmplitudeJetCalculus.kernelII jet.couplings m p)
      (PionAmplitudeJetCalculus.kernelIII m p)
      (PionAmplitudeJetCalculus.kernelIV m p + (Real.log reference : Complex))
      ((mu : Complex) - reference) (Real.log (mu / reference))
      (Complex.ofReal_ne_zero.mpr (ne_of_gt massive)) refRegular transfer
    convert identity using 1 <;>
      dsimp [jet, fromReferenceValues, PionAmplitudeJetCalculus.sourceFirstCoefficient,
        PionAmplitudeJetCalculus.firstCoefficient, PionAmplitudeJetCalculus.normalizedSubleading,
        PionAmplitudeJetCalculus.denominator, PionAmplitudeJetCalculus.leading,
        PionAmplitudeJetCalculus.three, PionAmplitudeJetCalculus.four,
        PionAmplitudeJetCalculus.alpha, PionAmplitudeJetCalculus.h, a, h] <;>
      simp only [logRatio, div_self (ne_of_gt referencePositive), Real.log_one] <;> try push_cast
    all_goals
      try simp only [sub_self, mul_zero, sub_zero, div_one,
        Complex.ofReal_zero, mul_zero, add_zero]
      ring

/-- The uncanceled scale dependence is the source's logarithmic prefactor
times log(mu/reference), with every other calibrated datum held fixed. -/
theorem reference_omission_has_logarithmic_scale_difference
    (M gA f reference c s r d m p mu : Real)
    (referencePositive : 0 < reference) (massive : 0 < m)
    (momentum : 0 < p) (positive : 0 < mu) (contact : c ≠ 0)
    (regular : 1 - M / (4 * Real.pi) * c * (mu - reference) ≠ 0) :
    let jet := fromReferenceValues M gA f reference c s r d
    jet.withoutMassInsertion.firstCoefficient m p mu -
      jet.withoutMassInsertion.firstCoefficient m p reference =
      jet.couplings.pionLogPrefactor m reference p * (Real.log (mu / reference) : Complex) := by
  let jet := fromReferenceValues M gA f reference c s r d
  let a := M / (4 * Real.pi)
  let h := gA ^ 2 / f ^ 2
  let z := 1 - a * c * (mu - reference)
  have zNonzero : z ≠ 0 := regular
  have values := reference_values_are_recovered M gA f reference c s r d referencePositive
  have refContact : jet.couplings.c0 reference = c := values.1
  have refMassContact : jet.couplings.d2 reference = d := values.2.2.2
  have constant := reference_coefficients_agree_at_any_regular_scale
    M gA f reference c s r d m p mu referencePositive massive momentum positive regular
  have nonzero : jet.couplings.c0 mu ≠ 0 := div_ne_zero contact zNonzero
  have omission (v : Real) :
      jet.withoutMassInsertion.firstCoefficient m p v - jet.firstCoefficient m p v =
        ((jet.couplings.d2 v * m ^ 2 : Real) : Complex) /
          jet.couplings.pionDiagramDenominator v p ^ 2 := by
    have difference := jet.subleading_contact_prediction_difference m p v
      (jet.firstC0 v) 0 (jet.firstC0 v) (jet.couplings.d2 v)
    convert difference using 1 <;> push_cast <;> ring
  have ratio : jet.couplings.d2 mu / jet.couplings.c0 mu ^ 2 =
      d / c ^ 2 + a ^ 2 * h / 2 * Real.log (mu / reference) := by
    change ((d + a ^ 2 * h * c ^ 2 / 2 * Real.log (mu / reference)) / z ^ 2) /
      (c / z) ^ 2 = _
    field_simp
  have insertion (v : Real) (cNonzero : jet.couplings.c0 v ≠ 0) :
      ((jet.couplings.d2 v * m ^ 2 : Real) : Complex) /
          jet.couplings.pionDiagramDenominator v p ^ 2 =
        ((jet.couplings.d2 v / jet.couplings.c0 v ^ 2 : Real) : Complex) *
          (m : Complex) ^ 2 * jet.leadingCoefficient p v ^ 2 := by
    have cComplex := Complex.ofReal_ne_zero.mpr cNonzero
    dsimp [leadingCoefficient, PionInclusiveRGFlow.pionDiagramLeadingAmplitude]
    push_cast
    field_simp
  calc
    _ = ((jet.couplings.d2 mu * m ^ 2 : Real) : Complex) /
          jet.couplings.pionDiagramDenominator mu p ^ 2 -
        ((jet.couplings.d2 reference * m ^ 2 : Real) : Complex) /
          jet.couplings.pionDiagramDenominator reference p ^ 2 := by
      rw [← omission mu, ← omission reference, constant.2]
      ring
    _ = _ := by
      rw [insertion mu nonzero, insertion reference (by rw [refContact]; exact contact),
        ratio, constant.1, refContact, refMassContact]
      dsimp [PionInclusiveRGFlow.pionLogPrefactor, a, h, jet, fromReferenceValues,
        leadingCoefficient]
      push_cast
      ring

/-- Two distinct positive regular scales already distinguish the omitted
counterterm prediction. They need not form an open or connected set. -/
theorem reference_omission_agrees_iff_scales_agree
    (M gA f reference c s r d m p left right : Real)
    (physical : 0 < M ∧ 0 < f) (referencePositive : 0 < reference)
    (massive : 0 < m) (momentum : 0 < p)
    (leftPositive : 0 < left) (rightPositive : 0 < right)
    (axial : gA ≠ 0) (contact : c ≠ 0)
    (leftRegular : 1 - M / (4 * Real.pi) * c * (left - reference) ≠ 0)
    (rightRegular : 1 - M / (4 * Real.pi) * c * (right - reference) ≠ 0) :
    let jet := fromReferenceValues M gA f reference c s r d
    jet.withoutMassInsertion.firstCoefficient m p left =
      jet.withoutMassInsertion.firstCoefficient m p right ↔ left = right := by
  let jet := fromReferenceValues M gA f reference c s r d
  have refContact : jet.couplings.c0 reference = c :=
    (reference_values_are_recovered M gA f reference c s r d referencePositive).1
  have leftDifference := reference_omission_has_logarithmic_scale_difference
    M gA f reference c s r d m p left referencePositive massive momentum leftPositive contact leftRegular
  have rightDifference := reference_omission_has_logarithmic_scale_difference
    M gA f reference c s r d m p right referencePositive massive momentum rightPositive contact rightRegular
  have domain : jet.couplings.PionDiagramDomainAt m reference p :=
    ⟨physical, massive, referencePositive, le_of_lt momentum,
      jet.couplings.real_dressing_cannot_vanish_at_positive_momentum reference p momentum⟩
  have prefactor : jet.couplings.pionLogPrefactor m reference p ≠ 0 :=
    (jet.couplings.pion_log_prefactor_nonzero_iff m reference p domain).mpr
      ⟨axial, by rw [refContact]; exact contact⟩
  constructor
  · intro equal
    have logs := mul_left_cancel₀ prefactor (leftDifference.symm.trans
      ((congrArg (fun value => value - jet.withoutMassInsertion.firstCoefficient m p reference) equal).trans rightDifference))
    have realLogs := Complex.ofReal_injective logs
    rw [Real.log_div (ne_of_gt leftPositive) (ne_of_gt referencePositive),
      Real.log_div (ne_of_gt rightPositive) (ne_of_gt referencePositive)] at realLogs
    exact Real.log_injOn_pos leftPositive rightPositive (sub_left_inj.mp realLogs)
  · intro equal
    rw [equal]

theorem reference_values_satisfy_the_graded_running
    (M gA f reference c s r d mu : Real)
    (referencePositive : 0 < reference) (positive : 0 < mu)
    (regular : 1 - M / (4 * Real.pi) * c * (mu - reference) ≠ 0) :
    (fromReferenceValues M gA f reference c s r d).RunsAt mu := by
  let a := M / (4 * Real.pi)
  let h := gA ^ 2 / f ^ 2
  let z := fun v : Real => 1 - a * c * (v - reference)
  have zNonzero : z mu ≠ 0 := regular
  have zDerivative : HasDerivAt z (-a * c) mu := by
    convert (hasDerivAt_const mu (1 : Real)).sub
      (((hasDerivAt_id mu).sub_const reference).const_mul (a * c)) using 1 <;>
      dsimp [z] <;> ring
  have logDerivative : HasDerivAt (fun v : Real => Real.log (v / reference)) (1 / mu) mu := by
    convert (Real.hasDerivAt_log (div_ne_zero (ne_of_gt positive)
      (ne_of_gt referencePositive))).comp mu ((hasDerivAt_id mu).div_const reference) using 1 <;>
      field_simp
  have leading := (hasDerivAt_const mu c).div zDerivative zNonzero
  have first := ((hasDerivAt_const mu (s + h / 2)).div
    (zDerivative.pow 2) (pow_ne_zero 2 zNonzero)).sub_const (h / 2)
  have derivative := (hasDerivAt_const mu r).div
    (zDerivative.pow 2) (pow_ne_zero 2 zNonzero)
  have mass := ((logDerivative.const_mul (a ^ 2 * h * c ^ 2 / 2)).const_add d).div
    (zDerivative.pow 2) (pow_ne_zero 2 zNonzero)
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert leading using 1 <;> dsimp [fromReferenceValues, a, z] <;> field_simp <;> ring
  · change HasDerivAt (fun v => (s + h / 2) / z v ^ 2 - h / 2)
      (2 * a * (c / z mu) * ((s + h / 2) / z mu ^ 2 - h / 2) + a * (c / z mu) * h) mu
    convert first using 1 <;> dsimp <;> field_simp <;> ring
  · convert derivative using 1 <;> dsimp [fromReferenceValues, a, z] <;> field_simp <;> ring
  · convert mass using 1 <;>
      dsimp [fromReferenceValues, PionInclusiveRGFlow.pionLogCountertermSlope, a, h, z] <;>
      field_simp <;> ring

private theorem leading_equality_gives_reference_transfer
    (jet : PionAmplitudeJet) (p mu reference : Real) (momentum : 0 < p)
    (same : jet.leadingCoefficient p mu = jet.leadingCoefficient p reference) :
    jet.couplings.c0 mu *
      (1 - jet.couplings.mass / (4 * Real.pi) * jet.couplings.c0 reference * (mu - reference)) =
        jet.couplings.c0 reference := by
  have muRegular := jet.couplings.real_dressing_cannot_vanish_at_positive_momentum mu p momentum
  have referenceRegular := jet.couplings.real_dressing_cannot_vanish_at_positive_momentum reference p momentum
  simp only [leadingCoefficient, PionInclusiveRGFlow.pionDiagramLeadingAmplitude,
    neg_div, neg_inj] at same
  have crossed := (div_eq_div_iff muRegular referenceRegular).mp same
  have realPart := congrArg Complex.re crossed
  simp only [PionInclusiveRGFlow.pionDiagramDenominator,
    Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im, zero_mul, mul_zero, zero_add, add_zero,
    one_mul, sub_zero] at realPart
  simp only [mul_div_assoc] at realPart
  nlinarith [realPart]

/-- At a fixed positive momentum and subtraction point the leading
amplitude identifies the real contact. No choice of subleading contacts
can conceal a different leading interaction. -/
theorem leading_coefficient_eq_iff_contact_eq
    (left right : PionAmplitudeJet) (p mu : Real) (positive : 0 < p)
    (mass : left.couplings.mass = right.couplings.mass) :
    left.leadingCoefficient p mu = right.leadingCoefficient p mu ↔
      left.couplings.c0 mu = right.couplings.c0 mu := by
  constructor
  · intro same
    have leftRegular := left.couplings.real_dressing_cannot_vanish_at_positive_momentum mu p positive
    have rightRegular := right.couplings.real_dressing_cannot_vanish_at_positive_momentum mu p positive
    simp only [leadingCoefficient, PionInclusiveRGFlow.pionDiagramLeadingAmplitude,
      neg_div, neg_inj] at same
    have crossed := (div_eq_div_iff leftRegular rightRegular).mp same
    have realPart := congrArg Complex.re crossed
    simp only [PionInclusiveRGFlow.pionDiagramDenominator, mass,
      Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, zero_add, add_zero,
      one_mul, sub_zero] at realPart
    simp only [mul_div_assoc] at realPart
    nlinarith [realPart]
  · intro same
    simp only [leadingCoefficient, PionInclusiveRGFlow.pionDiagramLeadingAmplitude,
      PionInclusiveRGFlow.pionDiagramDenominator, mass, same]

/-- The leading amplitude fixes the running contact at every scale in the
connected domain. In particular, an interacting solution cannot cross zero
or its reconstruction pole inside that domain. -/
theorem reference_contact_controls_the_whole_domain
    (jet : PionAmplitudeJet) (m p : Real) (scales : Set Real)
    (domain : jet.AdmissibleOn m p scales) (openScales : IsOpen scales)
    (connected : IsPreconnected scales) (running : ∀ mu ∈ scales, jet.RunsAt mu)
    (reference : Real) (referenceIn : reference ∈ scales)
    (nonzero : jet.couplings.c0 reference ≠ 0) :
    ∀ mu ∈ scales,
      let z := 1 - jet.couplings.mass / (4 * Real.pi) * jet.couplings.c0 reference * (mu - reference)
      z ≠ 0 ∧ jet.couplings.c0 mu ≠ 0 ∧ jet.couplings.c0 mu = jet.couplings.c0 reference / z := by
  intro mu inside
  have same := (jet.coefficients_agree_on_connected_scales m p scales domain openScales
    connected running mu reference inside referenceIn).1
  have transfer := leading_equality_gives_reference_transfer jet p mu reference domain.2.2.1 same
  have productNonzero : jet.couplings.c0 mu *
      (1 - jet.couplings.mass / (4 * Real.pi) * jet.couplings.c0 reference * (mu - reference)) ≠ 0 := by
    rwa [transfer]
  exact ⟨(mul_ne_zero_iff.mp productNonzero).2, (mul_ne_zero_iff.mp productNonzero).1,
    (eq_div_iff (mul_ne_zero_iff.mp productNonzero).2).mpr transfer⟩

private theorem insertion_ratio_derivative
    (c k : Real -> Real) (a source mu : Real)
    (cRunning : HasDerivAt c (a * c mu ^ 2) mu)
    (kRunning : HasDerivAt k (2 * a * c mu * k mu + source) mu)
    (nonzero : c mu ≠ 0) :
    HasDerivAt (fun v => k v / c v ^ 2) (source / c mu ^ 2) mu := by
  convert kRunning.div (cRunning.pow 2) (pow_ne_zero 2 nonzero) using 1
  dsimp
  field_simp
  ring

/-- All four running functions are fixed on the physical domain by their
values at one interacting reference scale. No values outside that domain
are identified, and no all-orders nominal trajectory is asserted. -/
theorem graded_running_is_determined_by_one_scale
    (jet : PionAmplitudeJet) (m p : Real) (scales : Set Real)
    (domain : jet.AdmissibleOn m p scales) (openScales : IsOpen scales)
    (connected : IsPreconnected scales) (running : ∀ mu ∈ scales, jet.RunsAt mu)
    (reference : Real) (referenceIn : reference ∈ scales)
    (nonzero : jet.couplings.c0 reference ≠ 0) :
    let reconstructed := fromReferenceValues jet.couplings.mass jet.couplings.axialCoupling
      jet.couplings.pionDecayConstant reference (jet.couplings.c0 reference)
      (jet.firstC0 reference) (jet.couplings.c2 reference) (jet.couplings.d2 reference)
    ∀ mu ∈ scales,
      1 - jet.couplings.mass / (4 * Real.pi) * jet.couplings.c0 reference * (mu - reference) ≠ 0 ∧
      jet.couplings.c0 mu = reconstructed.couplings.c0 mu ∧
      jet.firstC0 mu = reconstructed.firstC0 mu ∧
      jet.couplings.c2 mu = reconstructed.couplings.c2 mu ∧
      jet.couplings.d2 mu = reconstructed.couplings.d2 mu := by
  let a := jet.couplings.mass / (4 * Real.pi)
  let h := jet.couplings.axialCoupling ^ 2 / jet.couplings.pionDecayConstant ^ 2
  let k := a ^ 2 * h / 2
  have contact := jet.reference_contact_controls_the_whole_domain m p scales domain
    openScales connected running reference referenceIn nonzero
  have source (mu : Real) : jet.couplings.pionLogCountertermSlope mu =
      k * jet.couplings.c0 mu ^ 2 := by
    dsimp [PionInclusiveRGFlow.pionLogCountertermSlope, k, a, h]
    ring
  have firstStationary (mu : Real) (inside : mu ∈ scales) :
      HasDerivAt (fun v => (jet.firstC0 v + h / 2) / jet.couplings.c0 v ^ 2) 0 mu := by
    have first : HasDerivAt (fun v => jet.firstC0 v + h / 2)
        (2 * a * jet.couplings.c0 mu * (jet.firstC0 mu + h / 2) + 0) mu := by
      convert (running mu inside).2.1.add_const (h / 2) using 1 <;> dsimp [a, h] <;> ring
    simpa using insertion_ratio_derivative jet.couplings.c0 (fun v => jet.firstC0 v + h / 2)
      a 0 mu (running mu inside).1 first (contact mu inside).2.1
  have derivativeStationary (mu : Real) (inside : mu ∈ scales) :
      HasDerivAt (fun v => jet.couplings.c2 v / jet.couplings.c0 v ^ 2) 0 mu := by
    have derivative : HasDerivAt jet.couplings.c2
        (2 * a * jet.couplings.c0 mu * jet.couplings.c2 mu + 0) mu := by
      simpa using (running mu inside).2.2.1
    simpa using insertion_ratio_derivative jet.couplings.c0 jet.couplings.c2 a 0 mu
      (running mu inside).1 derivative (contact mu inside).2.1
  have massStationary (mu : Real) (inside : mu ∈ scales) :
      HasDerivAt (fun v => jet.couplings.d2 v / jet.couplings.c0 v ^ 2 - k * Real.log (v / reference)) 0 mu := by
    have mass := (running mu inside).2.2.2
    rw [source] at mass
    have ratio := insertion_ratio_derivative jet.couplings.c0 jet.couplings.d2 a
      (k * jet.couplings.c0 mu ^ 2 / mu) mu (running mu inside).1 mass (contact mu inside).2.1
    have logarithm : HasDerivAt (fun v : Real => Real.log (v / reference)) (1 / mu) mu := by
      convert (Real.hasDerivAt_log (div_ne_zero (ne_of_gt (domain.2.2.2 mu inside))
        (ne_of_gt (domain.2.2.2 reference referenceIn)))).comp mu
        ((hasDerivAt_id mu).div_const reference) using 1 <;>
        field_simp [ne_of_gt (domain.2.2.2 reference referenceIn), ne_of_gt (domain.2.2.2 mu inside)]
    convert ratio.sub (logarithm.const_mul k) using 1
    field_simp [(contact mu inside).2.1, ne_of_gt (domain.2.2.2 mu inside)]
    ring
  have constant (value : Real -> Real)
      (stationary : ∀ mu ∈ scales, HasDerivAt value 0 mu) (mu : Real) (inside : mu ∈ scales) :
      value mu = value reference :=
    openScales.is_const_of_deriv_eq_zero connected
      (fun v hv => (stationary v hv).differentiableAt.differentiableWithinAt)
      (fun v hv => (stationary v hv).deriv) inside referenceIn
  dsimp only
  intro mu inside
  let z := 1 - a * jet.couplings.c0 reference * (mu - reference)
  have zNonzero : z ≠ 0 := (contact mu inside).1
  have cNonzero := (contact mu inside).2.1
  have cFormula : jet.couplings.c0 mu = jet.couplings.c0 reference / z := (contact mu inside).2.2
  have firstRatio := constant _ firstStationary mu inside
  have derivativeRatio := constant _ derivativeStationary mu inside
  have massRatio := constant _ massStationary mu inside
  simp only [div_self (ne_of_gt (domain.2.2.2 reference referenceIn)), Real.log_one,
    mul_zero, sub_zero] at massRatio
  refine ⟨zNonzero, cFormula, ?_, ?_, ?_⟩
  · change jet.firstC0 mu = (jet.firstC0 reference + h / 2) / z ^ 2 - h / 2
    calc
      jet.firstC0 mu = ((jet.firstC0 mu + h / 2) / jet.couplings.c0 mu ^ 2) *
          jet.couplings.c0 mu ^ 2 - h / 2 := by field_simp; ring
      _ = ((jet.firstC0 reference + h / 2) / jet.couplings.c0 reference ^ 2) *
          (jet.couplings.c0 reference / z) ^ 2 - h / 2 := by rw [firstRatio, cFormula]
      _ = _ := by field_simp
  · change jet.couplings.c2 mu = jet.couplings.c2 reference / z ^ 2
    calc
      jet.couplings.c2 mu = (jet.couplings.c2 mu / jet.couplings.c0 mu ^ 2) *
          jet.couplings.c0 mu ^ 2 := by field_simp
      _ = (jet.couplings.c2 reference / jet.couplings.c0 reference ^ 2) *
          (jet.couplings.c0 reference / z) ^ 2 := by rw [derivativeRatio, cFormula]
      _ = _ := by field_simp
  · change jet.couplings.d2 mu =
      (jet.couplings.d2 reference + a ^ 2 * h * jet.couplings.c0 reference ^ 2 / 2 *
        Real.log (mu / reference)) / z ^ 2
    calc
      jet.couplings.d2 mu = (jet.couplings.d2 mu / jet.couplings.c0 mu ^ 2) *
          jet.couplings.c0 mu ^ 2 := by field_simp
      _ = (jet.couplings.d2 reference / jet.couplings.c0 reference ^ 2 +
          k * Real.log (mu / reference)) * (jet.couplings.c0 reference / z) ^ 2 := by
        rw [← sub_eq_iff_eq_add.mp massRatio, cFormula]
      _ = _ := by dsimp [k]; field_simp <;> ring

/-- Exact replacement of the four differential equations on the complete
open connected domain by their reference-scale reconstruction. Values and
derivatives outside that domain remain unconstrained. -/
theorem graded_running_iff_reference_reconstruction
    (jet : PionAmplitudeJet) (m p : Real) (scales : Set Real)
    (domain : jet.AdmissibleOn m p scales) (openScales : IsOpen scales)
    (connected : IsPreconnected scales) (reference : Real) (referenceIn : reference ∈ scales)
    (nonzero : jet.couplings.c0 reference ≠ 0) :
    (∀ mu ∈ scales, jet.RunsAt mu) ↔
      let reconstructed := fromReferenceValues jet.couplings.mass jet.couplings.axialCoupling
        jet.couplings.pionDecayConstant reference (jet.couplings.c0 reference)
        (jet.firstC0 reference) (jet.couplings.c2 reference) (jet.couplings.d2 reference)
      ∀ mu ∈ scales,
        1 - jet.couplings.mass / (4 * Real.pi) * jet.couplings.c0 reference * (mu - reference) ≠ 0 ∧
        jet.couplings.c0 mu = reconstructed.couplings.c0 mu ∧
        jet.firstC0 mu = reconstructed.firstC0 mu ∧
        jet.couplings.c2 mu = reconstructed.couplings.c2 mu ∧
        jet.couplings.d2 mu = reconstructed.couplings.d2 mu := by
  constructor
  · intro running
    exact jet.graded_running_is_determined_by_one_scale m p scales domain openScales
      connected running reference referenceIn nonzero
  · intro agreement mu inside
    let reconstructed := fromReferenceValues jet.couplings.mass jet.couplings.axialCoupling
      jet.couplings.pionDecayConstant reference (jet.couplings.c0 reference)
      (jet.firstC0 reference) (jet.couplings.c2 reference) (jet.couplings.d2 reference)
    have cAgree : jet.couplings.c0 =ᶠ[𝓝 mu] reconstructed.couplings.c0 := by
      filter_upwards [openScales.mem_nhds inside] with v hv using (agreement v hv).2.1
    have sAgree : jet.firstC0 =ᶠ[𝓝 mu] reconstructed.firstC0 := by
      filter_upwards [openScales.mem_nhds inside] with v hv using (agreement v hv).2.2.1
    have rAgree : jet.couplings.c2 =ᶠ[𝓝 mu] reconstructed.couplings.c2 := by
      filter_upwards [openScales.mem_nhds inside] with v hv using (agreement v hv).2.2.2.1
    have dAgree : jet.couplings.d2 =ᶠ[𝓝 mu] reconstructed.couplings.d2 := by
      filter_upwards [openScales.mem_nhds inside] with v hv using (agreement v hv).2.2.2.2
    obtain ⟨regular, cSame, sSame, rSame, dSame⟩ := agreement mu inside
    change jet.couplings.c0 mu = reconstructed.couplings.c0 mu at cSame
    change jet.firstC0 mu = reconstructed.firstC0 mu at sSame
    change jet.couplings.c2 mu = reconstructed.couplings.c2 mu at rSame
    change jet.couplings.d2 mu = reconstructed.couplings.d2 mu at dSame
    have actual : reconstructed.RunsAt mu := reference_values_satisfy_the_graded_running
      _ _ _ _ _ _ _ _ _ (domain.2.2.2 reference referenceIn) (domain.2.2.2 mu inside) regular
    have massSlope : reconstructed.couplings.pionLogCountertermSlope mu =
        jet.couplings.pionLogCountertermSlope mu := by
      change jet.couplings.mass ^ 2 * jet.couplings.axialCoupling ^ 2 /
        (32 * Real.pi ^ 2 * jet.couplings.pionDecayConstant ^ 2) * reconstructed.couplings.c0 mu ^ 2 =
        jet.couplings.mass ^ 2 * jet.couplings.axialCoupling ^ 2 /
        (32 * Real.pi ^ 2 * jet.couplings.pionDecayConstant ^ 2) * jet.couplings.c0 mu ^ 2
      rw [cSame]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have result := actual.1.congr_of_eventuallyEq cAgree
      change HasDerivAt jet.couplings.c0
        (jet.couplings.mass / (4 * Real.pi) * reconstructed.couplings.c0 mu ^ 2) mu at result
      simpa only [← cSame] using result
    · have result := actual.2.1.congr_of_eventuallyEq sAgree
      change HasDerivAt jet.firstC0
        (2 * (jet.couplings.mass / (4 * Real.pi)) * reconstructed.couplings.c0 mu * reconstructed.firstC0 mu +
          (jet.couplings.mass / (4 * Real.pi)) * reconstructed.couplings.c0 mu *
          (jet.couplings.axialCoupling ^ 2 / jet.couplings.pionDecayConstant ^ 2)) mu at result
      simpa only [← cSame, ← sSame] using result
    · have result := actual.2.2.1.congr_of_eventuallyEq rAgree
      change HasDerivAt jet.couplings.c2
        (2 * (jet.couplings.mass / (4 * Real.pi)) * reconstructed.couplings.c0 mu * reconstructed.couplings.c2 mu) mu at result
      simpa only [← cSame, ← rSame] using result
    · have result := actual.2.2.2.congr_of_eventuallyEq dAgree
      change HasDerivAt jet.couplings.d2
        (2 * (jet.couplings.mass / (4 * Real.pi)) * reconstructed.couplings.c0 mu * reconstructed.couplings.d2 mu +
          reconstructed.couplings.pionLogCountertermSlope mu / mu) mu at result
      simpa only [massSlope, ← cSame, ← dSame] using result

/-- Retained predictions use the constants and contact values at the
selected scale, not unobserved choices of functions outside that scale. -/
theorem retained_predictions_eq_of_contact_values
    (left right : PionAmplitudeJet) (m p mu : Real)
    (mass : left.couplings.mass = right.couplings.mass)
    (axial : left.couplings.axialCoupling = right.couplings.axialCoupling)
    (decay : left.couplings.pionDecayConstant = right.couplings.pionDecayConstant)
    (c : left.couplings.c0 mu = right.couplings.c0 mu)
    (s : left.firstC0 mu = right.firstC0 mu)
    (r : left.couplings.c2 mu = right.couplings.c2 mu)
    (d : left.couplings.d2 mu = right.couplings.d2 mu) :
    left.leadingCoefficient p mu = right.leadingCoefficient p mu ∧
      left.firstCoefficient m p mu = right.firstCoefficient m p mu ∧
      left.withoutMassInsertion.firstCoefficient m p mu =
        right.withoutMassInsertion.firstCoefficient m p mu := by
  simp only [leadingCoefficient, firstCoefficient, graphII, graphIII, withoutMassInsertion,
    PionInclusiveRGFlow.pionDiagramLeadingAmplitude, PionInclusiveRGFlow.pionDiagramDenominator,
    PionInclusiveRGFlow.twoLoopPionAmplitude, PionInclusiveRGFlow.pionLogPrefactor,
    PionInclusiveRGFlow.dressedMassInsertion, mass, axial, decay, c, s, r, d]
  trivial

namespace Diagnostics

/-- Both momenta support interacting RG trajectories on the positive scale
domain, but these two amplitude readouts cannot belong to a single contact
family. Momentumwise existential choices therefore lose physical content. -/
theorem separate_momentum_models_need_not_share_a_leading_contact :
    let left := fromReferenceValues (4 * Real.pi) 1 1 1 (-1) (-1 / 2) 0 0
    let right := fromReferenceValues (4 * Real.pi) 1 1 1 (-1 / 2) (-1 / 2) 0 0
    (left.AdmissibleOn 1 1 (Set.Ioi 0) ∧ right.AdmissibleOn 1 2 (Set.Ioi 0) ∧
      ∀ mu > 0, left.RunsAt mu ∧ right.RunsAt mu) ∧
    ¬ ∃ shared : PionAmplitudeJet, shared.couplings.mass = 4 * Real.pi ∧
      shared.leadingCoefficient 1 1 = left.leadingCoefficient 1 1 ∧
      shared.leadingCoefficient 2 1 = right.leadingCoefficient 2 1 := by
  dsimp only
  let left := fromReferenceValues (4 * Real.pi) 1 1 1 (-1) (-1 / 2) 0 0
  let right := fromReferenceValues (4 * Real.pi) 1 1 1 (-1 / 2) (-1 / 2) 0 0
  change (left.AdmissibleOn 1 1 (Set.Ioi 0) ∧ right.AdmissibleOn 1 2 (Set.Ioi 0) ∧
    ∀ mu > 0, left.RunsAt mu ∧ right.RunsAt mu) ∧ _
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · norm_num [left, fromReferenceValues, AdmissibleOn, PionInclusiveRGFlow.PhysicalAt, Real.pi_pos]
    · norm_num [right, fromReferenceValues, AdmissibleOn, PionInclusiveRGFlow.PhysicalAt, Real.pi_pos]
    · intro mu positive
      constructor
      · apply reference_values_satisfy_the_graded_running _ _ _ _ _ _ _ _ _ (by norm_num) positive
        norm_num [Real.pi_ne_zero]
        linarith
      · apply reference_values_satisfy_the_graded_running _ _ _ _ _ _ _ _ _ (by norm_num) positive
        norm_num [Real.pi_ne_zero]
        linarith
  · rintro ⟨shared, mass, first, second⟩
    have leftContact := (shared.leading_coefficient_eq_iff_contact_eq left 1 1
      (by norm_num) mass).mp first
    have rightContact := (shared.leading_coefficient_eq_iff_contact_eq right 2 1
      (by norm_num) mass).mp second
    norm_num [left, right, fromReferenceValues] at leftContact rightContact
    linarith

end Diagnostics
end PhysicsLogic.Papers.KaplanSavageWise1998.PionAmplitudeJet
