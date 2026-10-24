import PhysicsLogic.Papers.KaplanSavageWise1998

open PhysicsLogic.Papers.KaplanSavageWise1998
open PhysicsLogic.Framework.ElasticSWave

-- Original author TeX after label 9: a = -23.714 +- 0.013 fm,
-- r0 = 2.73 +- 0.03 fm. The quoted ranges are conditional inputs,
-- not certified confidence intervals. Momentum is in inverse fm.
-- Choose p = 3/20, mu = p/2 and short-distance scale = 7/10.
-- f = M A/(4 pi), g0 = M C0/(4 pi), g2 = M C2/(4 pi).
-- Only the source's zero/one-insertion amplitudes are evaluated here;
-- this is not a potential realization or a full physical remainder bound.
example (mass a r0 : Real) (positiveMass : 0 < mass)
    (lengthRange : -(23727 / 1000 : Real) <= a ∧ a <= -(23701 / 1000 : Real))
    (rangeRange : (270 / 100 : Real) <= r0 ∧ r0 <= (276 / 100 : Real)) :
    let mu : Real := 3 / 40
    let p : Real := 3 / 20
    let g0 : Real := (-mu + a⁻¹)⁻¹
    let g2 : Real := (r0 / 2) * (-mu + a⁻¹)⁻¹ ^ 2
    let leading := contactAmplitude g0 mu p
    let correction := contactInsertionAmplitude g0 (g2 * p ^ 2) mu p
    ‖correction‖ <= (3 / 14 : Real) * ‖leading‖ ∧
      ‖correction‖ < ‖leading‖ ∧
      ∀ n : Nat,
        (5 / 4 : Real) ^ (n + 1) * ‖leading‖ <= ‖(Finset.range (n + 1)).sum (fun j =>
          -(g0 : Complex) * (-(g0 : Complex) * ((mu : Complex) + Complex.I * (p : Complex))) ^ j) - leading‖ := by
  let flow : PionlessRGFlow := ⟨mass, a⁻¹, r0,
    fun mu => (4 * Real.pi / mass) * (-mu + a⁻¹)⁻¹,
    fun mu => (2 * Real.pi / mass) * (-mu + a⁻¹)⁻¹ ^ 2 * r0⟩
  have values : flow.EquationElevenAt := ⟨positiveMass, fun _ _ => ⟨rfl, rfl⟩⟩
  have negativeLength : a < 0 := by linarith [lengthRange.2]
  have window : |a⁻¹| <= (3 / 5 : Real) * (3 / 40) := by
    rw [abs_inv, ← one_div]
    apply (div_le_iff₀ (abs_pos.mpr (ne_of_lt negativeLength))).2
    rw [abs_of_neg negativeLength]
    linarith [lengthRange.2]
  have naturalRange : |(7 / 10 : Real) * (r0 / 2)| <= 1 := by
    rw [abs_of_nonneg (by nlinarith [rangeRange.1] : 0 <= (7 / 10 : Real) * (r0 / 2))]
    linarith [rangeRange.2]
  let g0 : Real := flow.mass / (4 * Real.pi) * flow.c0 (3 / 40)
  let g2 : Real := flow.mass / (4 * Real.pi) * flow.c2 (3 / 40)
  let leading := contactAmplitude g0 (3 / 40) (3 / 20)
  let correction := contactInsertionAmplitude g0 (g2 * (3 / 20) ^ 2) (3 / 40) (3 / 20)
  have localEquations :=
    (ContactChains.local_interaction_equations_iff_source_amplitudes
      g0 (g2 * (3 / 20) ^ 2) (3 / 40) (3 / 20) leading correction).mpr
      ⟨contact_denominator_ne_zero_of_positive_momentum _ _ _ (by norm_num), rfl, rfl⟩
  have core := flow.matched_running_values_control_resummation_and_first_correction
    values (3 / 40) (3 / 20) (7 / 10) 1 (3 / 5) leading correction
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) window naturalRange localEquations
  have ratio : (5 / 4 : Real) <= |g0| * ‖((3 / 40 : Real) : Complex) + Complex.I * ((3 / 20 : Real) : Complex)‖ := by
    have lower := Complex.im_le_norm ((3 / 40 : Complex) + Complex.I * (3 / 20 : Complex))
    have weighted := mul_le_mul_of_nonneg_left lower (abs_nonneg g0)
    have scaleBound := core.2.1.1
    change 1 / (1 + (3 / 5 : Real)) <= |(3 / 40 : Real) * g0| at scaleBound
    rw [abs_mul, abs_of_pos (by norm_num : (0 : Real) < 3 / 40)] at scaleBound
    norm_num at weighted scaleBound ⊢
    nlinarith
  have loopBound (n : Nat) : (5 / 4 : Real) ^ (n + 1) * ‖leading‖ <=
      ‖(Finset.range (n + 1)).sum (fun j =>
        -(g0 : Complex) * (-(g0 : Complex) *
          (((3 / 40 : Real) : Complex) + Complex.I * ((3 / 20 : Real) : Complex))) ^ j) - leading‖ := by
    rw [(core.2.2.2.2.2.2 n).1]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num : (0 : Real) <= 5 / 4) ratio (n + 1))
      (norm_nonneg leading)
  have result := And.intro core.2.2.2.2.1
    (And.intro (core.2.2.2.2.2.1 (by norm_num)) loopBound)
  have massNonzero := ne_of_gt positiveMass
  have normalizedLeading : g0 = (-(3 / 40 : Real) + a⁻¹)⁻¹ := by
    dsimp [g0, flow]
    generalize (-(3 / 40 : Real) + a⁻¹)⁻¹ = d
    field_simp [massNonzero, Real.pi_ne_zero]
  have normalizedDerivative : g2 = (r0 / 2) * (-(3 / 40 : Real) + a⁻¹)⁻¹ ^ 2 := by
    dsimp [g2, flow]
    generalize (-(3 / 40 : Real) + a⁻¹)⁻¹ = d
    field_simp [massNonzero, Real.pi_ne_zero]
    <;> ring
  change flow.mass / (4 * Real.pi) * flow.c0 (3 / 40) = _ at normalizedLeading
  change flow.mass / (4 * Real.pi) * flow.c2 (3 / 40) = _ at normalizedDerivative
  simpa only [leading, correction, g0, g2, normalizedLeading, normalizedDerivative, one_mul,
    show (3 / 20 : Real) / (7 / 10) = 3 / 14 by norm_num] using result

-- The complete threshold-to-amplitude argument at mu=p, in the same units
-- and quoted parameter boxes. The contact coefficients and amplitudes are
-- arbitrary inputs constrained by the two threshold limits and the imported
-- PDS equations; no equation-(11) running solution is separately supplied.
-- This retains the original physical-model and omitted-remainder boundaries.
example (a r0 g0 g1 : Real) (phase contact : Real -> Real) (leading correction : Complex)
    (lengthRange : -(23727 / 1000 : Real) <= a ∧ a <= -(23701 / 1000 : Real))
    (rangeRange : (270 / 100 : Real) <= r0 ∧ r0 <= (276 / 100 : Real))
    (observable : Filter.Tendsto (fun q => (phase q - (-a⁻¹)) / q ^ 2)
      PhysicsLogic.Framework.EffectiveRangeExpansion.approach (nhds (r0 / 2)))
    (couplings : Filter.Tendsto (fun q => (contact q - g0) / q ^ 2)
      PhysicsLogic.Framework.EffectiveRangeExpansion.approach (nhds g1))
    (inverseAmplitude : Filter.Eventually
      (fun q => (phase q + (3 / 20 : Real)) * contact q = -1)
      PhysicsLogic.Framework.EffectiveRangeExpansion.approach)
    (localEquations :
      leading + (g0 : Complex) * (((3 / 20 : Real) : Complex) + Complex.I * ((3 / 20 : Real) : Complex)) *
        leading = -(g0 : Complex) ∧
      correction + (g0 : Complex) * (((3 / 20 : Real) : Complex) + Complex.I * ((3 / 20 : Real) : Complex)) *
        correction = -(g1 : Complex) * ((3 / 20 : Real) : Complex) ^ 2 *
          (1 + (((3 / 20 : Real) : Complex) + Complex.I * ((3 / 20 : Real) : Complex)) * leading)) :
    leading = (-((a⁻¹ : Real) : Complex) - Complex.I * ((3 / 20 : Real) : Complex))⁻¹ ∧
      correction = -((r0 / 2 * (3 / 20 : Real) ^ 2 : Real) : Complex) * leading ^ 2 ∧
      ‖correction‖ <= (3 / 14 : Real) * ‖leading‖ ∧
      ‖correction‖ < ‖leading‖ ∧
      ∀ n : Nat, ‖leading‖ <=
        ‖(Finset.range (n + 1)).sum (fun j =>
          -(g0 : Complex) * (-(g0 : Complex) *
            (((3 / 20 : Real) : Complex) + Complex.I * ((3 / 20 : Real) : Complex))) ^ j) - leading‖ := by
  have negativeLength : a < 0 := by linarith [lengthRange.2]
  have window : |a⁻¹| <= (3 / 10 : Real) * (3 / 20) := by
    rw [abs_inv, ← one_div]
    apply (div_le_iff₀ (abs_pos.mpr (ne_of_lt negativeLength))).2
    rw [abs_of_neg negativeLength]
    linarith [lengthRange.2]
  have naturalRange : |(7 / 10 : Real) * (r0 / 2)| <= 1 := by
    rw [abs_of_nonneg (by nlinarith [rangeRange.1] : 0 <= (7 / 10 : Real) * (r0 / 2))]
    linarith [rangeRange.2]
  have core := ContactChains.observable_matching_separates_loop_and_derivative_expansions
    phase contact g0 g1 (r0 / 2) (3 / 20) (7 / 10) a⁻¹ (3 / 10) 1
    leading correction (by norm_num) (by norm_num) window (by norm_num)
    observable couplings inverseAmplitude naturalRange localEquations
  rcases core with ⟨errors, leadingValue, correctionValue, relative, smaller, _, _⟩
  have normSquare : ‖(1 : Complex) + Complex.I‖ ^ 2 = 2 := by
    norm_num [Complex.sq_norm, Complex.normSq_apply]
  have deepWindow : 1 + (3 / 10 : Real) <= ‖(1 : Complex) + Complex.I‖ := by
    nlinarith [norm_nonneg ((1 : Complex) + Complex.I)]
  refine ⟨leadingValue, correctionValue, ?_, smaller (by norm_num), fun n => (errors n).2 deepWindow⟩
  simpa only [one_mul, show (3 / 20 : Real) / (7 / 10) = 3 / 14 by norm_num] using relative
