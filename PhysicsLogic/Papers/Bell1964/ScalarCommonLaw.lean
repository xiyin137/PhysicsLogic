import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The Scalar Specification of Bell's Exact Common-Law Contradiction

Original equations (1)-(3), (12)-(15), pp. 196-198, with the three-direction
geometry on p. 199. The local no-go selects five real spin readouts, all
averaged with the same positive measure. The final theorem starts with two
response functions accepting both settings and derives distant-setting
dependence. Range, measurability and normalization are explicit; there are no
project-defined physical predicates or data records here. The original unit
directions and binary-outcome interpretation are checked separately in
CommonProbabilityLaw.
This is neither the EPR inference nor the angular-averaged robustness route.
-/

set_option autoImplicit false
noncomputable section

namespace PhysicsLogic.Papers.Bell1964.ScalarCommonLaw

open MeasureTheory

universe u v
variable {H : Type u} [MeasurableSpace H]
variable {S : Type v}

theorem integrable_product (μ : Measure H) (normalized : μ Set.univ = 1)
    (f g : H → Real) (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (rf : ∀ h, f h = 1 ∨ f h = -1) (rg : ∀ h, g h = 1 ∨ g h = -1) :
    Integrable (fun h => f h * g h) μ := by
  letI : IsProbabilityMeasure μ := ⟨normalized⟩
  apply (integrable_const (1 : Real)).mono' (hf.mul hg)
  filter_upwards [] with h
  change ‖f h * g h‖ ≤ (1 : Real)
  rcases rf h with hf | hf <;> rcases rg h with hg | hg <;> rw [hf, hg] <;> norm_num

set_option backward.isDefEq.respectTransparency false in
/-- A binary joint law also depends on both single-wing means, not just their product mean. -/
theorem binary_joint_probability_eq_moments
    (μ : Measure H) (normalized : μ Set.univ = 1) (f g : H → Real)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (rf : ∀ h, f h = 1 ∨ f h = -1) (rg : ∀ h, g h = 1 ∨ g h = -1)
    (r s : Real) (rr : r = 1 ∨ r = -1) (rs : s = 1 ∨ s = -1) :
    μ.real {h | f h = r ∧ g h = s} =
      (1 + r * (∫ h, f h ∂μ) + s * (∫ h, g h ∂μ) +
        r * s * (∫ h, f h * g h ∂μ)) / 4 := by
  letI : IsProbabilityMeasure μ := ⟨normalized⟩
  have fi : Integrable f μ := by
    simpa only [mul_one] using
      integrable_product μ normalized f (fun _ => 1) hf aestronglyMeasurable_const rf
        (fun _ => Or.inl rfl)
  have gi : Integrable g μ := by
    simpa only [mul_one] using
      integrable_product μ normalized g (fun _ => 1) hg aestronglyMeasurable_const rg
        (fun _ => Or.inl rfl)
  have fgi := integrable_product μ normalized f g hf hg rf rg
  have event : NullMeasurableSet {h | f h = r ∧ g h = s} μ :=
    (hf.nullMeasurableSet_eq_fun aestronglyMeasurable_const).inter
      (hg.nullMeasurableSet_eq_fun aestronglyMeasurable_const)
  have indicator : ({h | f h = r ∧ g h = s}.indicator (fun _ => (1 : Real))) =
      fun h => (1 + r * f h + s * g h + r * s * (f h * g h)) / 4 := by
    funext h
    rcases rr with hr | hr <;> rcases rs with hs | hs <;>
      rcases rf h with hfh | hfh <;> rcases rg h with hgh | hgh <;>
        norm_num [Set.indicator, hr, hs, hfh, hgh]
  calc
    μ.real {h | f h = r ∧ g h = s} =
        ∫ h, {h | f h = r ∧ g h = s}.indicator (fun _ => (1 : Real)) h ∂μ := by
      rw [integral_indicator₀ event, setIntegral_const]
      simp
    _ = _ := by
      rw [indicator, integral_div,
        integral_add (f := fun h => 1 + r * f h + s * g h)
          (g := fun h => r * s * (f h * g h))
          (((integrable_const (1 : Real)).add (fi.const_mul r)).add (gi.const_mul s))
          (fgi.const_mul (r * s)),
        integral_add (f := fun h => 1 + r * f h) (g := fun h => s * g h)
          ((integrable_const (1 : Real)).add (fi.const_mul r)) (gi.const_mul s),
        integral_add (f := fun _ => (1 : Real)) (g := fun h => r * f h)
          (integrable_const (1 : Real)) (fi.const_mul r),
        integral_const_mul, integral_const_mul, integral_const_mul]
      simp

/-- For binary readouts, the unbiased joint law is equivalent to two zero
marginals together with the specified correlation. This is a representation
identity, not the claim that correlation agreement supplies the marginals. -/
theorem unbiased_binary_joint_law_iff_marginals_and_correlation
    (μ : Measure H) (normalized : μ Set.univ = 1) (f g : H → Real)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (rf : ∀ h, f h = 1 ∨ f h = -1) (rg : ∀ h, g h = 1 ∨ g h = -1)
    (target : Real) :
    (∀ r s : Real, (r = 1 ∨ r = -1) → (s = 1 ∨ s = -1) →
      μ.real {h | f h = r ∧ g h = s} = (1 + r * s * target) / 4) ↔
    (∫ h, f h ∂μ) = 0 ∧ (∫ h, g h ∂μ) = 0 ∧ (∫ h, f h * g h ∂μ) = target := by
  constructor
  · intro joint
    have pp := joint 1 1 (Or.inl rfl) (Or.inl rfl)
    have pm := joint 1 (-1) (Or.inl rfl) (Or.inr rfl)
    have mp := joint (-1) 1 (Or.inr rfl) (Or.inl rfl)
    rw [binary_joint_probability_eq_moments μ normalized f g hf hg rf rg 1 1
      (Or.inl rfl) (Or.inl rfl)] at pp
    rw [binary_joint_probability_eq_moments μ normalized f g hf hg rf rg 1 (-1)
      (Or.inl rfl) (Or.inr rfl)] at pm
    rw [binary_joint_probability_eq_moments μ normalized f g hf hg rf rg (-1) 1
      (Or.inr rfl) (Or.inl rfl)] at mp
    norm_num at pp pm mp
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨leftMean, rightMean, correlation⟩ r s rr rs
    rw [binary_joint_probability_eq_moments μ normalized f g hf hg rf rg r s rr rs,
      leftMean, rightMean, correlation]
    ring

/-- The extremal equal-setting correlation fixes the two selected readouts almost everywhere. -/
theorem anticorrelation_iff_opposition (μ : Measure H) (normalized : μ Set.univ = 1)
    (f g : H → Real) (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (rf : ∀ h, f h = 1 ∨ f h = -1) (rg : ∀ h, g h = 1 ∨ g h = -1) :
    (∫ h, f h * g h ∂μ) = -1 ↔ ∀ᵐ h ∂μ, f h = -g h := by
  letI : IsProbabilityMeasure μ := ⟨normalized⟩
  have hi := integrable_product μ normalized f g hf hg rf rg
  have nonnegative : ∀ h, 0 ≤ f h * g h + 1 := by
    intro h
    rcases rf h with hf | hf <;> rcases rg h with hg | hg <;> rw [hf, hg] <;> norm_num
  have zero := integral_eq_zero_iff_of_nonneg nonnegative (hi.add (integrable_const (1 : Real)))
  have identity : (∫ h, f h * g h + 1 ∂μ) = (∫ h, f h * g h ∂μ) + 1 := by
    rw [integral_add hi (integrable_const (1 : Real))]
    simp
  rw [identity] at zero
  have pointwise : (fun h => f h * g h + 1) =ᵐ[μ] 0 ↔ ∀ᵐ h ∂μ, f h = -g h := by
    apply Filter.eventually_congr
    filter_upwards [] with h
    change (f h * g h + 1 = (0 : Real)) ↔ f h = -g h
    rcases rf h with hf | hf <;> rcases rg h with hg | hg <;> rw [hf, hg] <;> norm_num
  rw [pointwise] at zero
  exact (show (∫ h, f h * g h ∂μ) = -1 ↔ (∫ h, f h * g h ∂μ) + 1 = 0 by
    constructor <;> intro h <;> linarith).trans zero

/-- Bell's exact three-setting bound on the same five scalar readouts. -/
theorem three_setting_bound (μ : Measure H) (normalized : μ Set.univ = 1)
    (a b c rightB rightC : H → Real)
    (measurable : AEStronglyMeasurable a μ ∧ AEStronglyMeasurable b μ ∧ AEStronglyMeasurable c μ)
    (dichotomic : ∀ h, (a h = 1 ∨ a h = -1) ∧ (b h = 1 ∨ b h = -1) ∧
      (c h = 1 ∨ c h = -1))
    (oppositeB : ∀ᵐ h ∂μ, b h = -rightB h) (oppositeC : ∀ᵐ h ∂μ, c h = -rightC h) :
    |(∫ h, a h * rightB h ∂μ) - (∫ h, a h * rightC h ∂μ)| ≤
      1 + (∫ h, b h * rightC h ∂μ) := by
  letI : IsProbabilityMeasure μ := ⟨normalized⟩
  rcases measurable with ⟨ha, hb, hc⟩
  have hab := integrable_product μ normalized a b ha hb (fun h => (dichotomic h).1)
    (fun h => (dichotomic h).2.1)
  have hac := integrable_product μ normalized a c ha hc (fun h => (dichotomic h).1)
    (fun h => (dichotomic h).2.2)
  have hbc := integrable_product μ normalized b c hb hc (fun h => (dichotomic h).2.1)
    (fun h => (dichotomic h).2.2)
  have rewriteB : (∫ h, a h * rightB h ∂μ) = -(∫ h, a h * b h ∂μ) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [oppositeB] with h heq
    rw [heq]
    ring
  have rewriteC (f : H → Real) : (∫ h, f h * rightC h ∂μ) = -(∫ h, f h * c h ∂μ) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [oppositeC] with h heq
    rw [heq]
    ring
  rw [rewriteB, rewriteC a, rewriteC b, neg_sub_neg, ← integral_sub hac hab]
  calc
    |∫ h, a h * c h - a h * b h ∂μ| ≤ ∫ h, |a h * c h - a h * b h| ∂μ :=
      abs_integral_le_integral_abs
    _ = ∫ h, 1 - b h * c h ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with h
      rcases (dichotomic h).1 with ha | ha <;>
        rcases (dichotomic h).2.1 with hb | hb <;>
          rcases (dichotomic h).2.2 with hc | hc <;> rw [ha, hb, hc] <;> norm_num
    _ = 1 + -(∫ h, b h * c h ∂μ) := by
      rw [integral_sub (integrable_const (1 : Real)) hbc]
      simp [sub_eq_add_neg]

/-- The complete exact contradiction, expressed without project-specific semantic wrappers. -/
theorem no_common_dichotomic_law_matches_five_correlations
    (μ : Measure H) (a b c rightB rightC : H → Real)
    (normalized : μ Set.univ = 1)
    (measurable : AEStronglyMeasurable a μ ∧ AEStronglyMeasurable b μ ∧
      AEStronglyMeasurable c μ ∧ AEStronglyMeasurable rightB μ ∧ AEStronglyMeasurable rightC μ)
    (dichotomic : ∀ h, (a h = 1 ∨ a h = -1) ∧ (b h = 1 ∨ b h = -1) ∧
      (c h = 1 ∨ c h = -1) ∧ (rightB h = 1 ∨ rightB h = -1) ∧ (rightC h = 1 ∨ rightC h = -1)) :
    ¬((∫ h, b h * rightB h ∂μ) = -1 ∧ (∫ h, c h * rightC h ∂μ) = -1 ∧
      (∫ h, a h * rightB h ∂μ) = -(Real.sqrt 2 / 2) ∧
      (∫ h, a h * rightC h ∂μ) = 0 ∧
      (∫ h, b h * rightC h ∂μ) = -(Real.sqrt 2 / 2)) := by
  rintro ⟨hbb, hcc, hab, hac, hbc⟩
  have oppositeB := (anticorrelation_iff_opposition μ normalized b rightB measurable.2.1
    measurable.2.2.2.1 (fun h => (dichotomic h).2.1) (fun h => (dichotomic h).2.2.2.1)).mp hbb
  have oppositeC := (anticorrelation_iff_opposition μ normalized c rightC measurable.2.2.1
    measurable.2.2.2.2 (fun h => (dichotomic h).2.2.1) (fun h => (dichotomic h).2.2.2.2)).mp hcc
  have bound := three_setting_bound μ normalized a b c rightB rightC
    ⟨measurable.1, measurable.2.1, measurable.2.2.1⟩
    (fun h => ⟨(dichotomic h).1, (dichotomic h).2.1, (dichotomic h).2.2.1⟩) oppositeB oppositeC
  rw [hab, hac, hbc, sub_zero, abs_neg, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (by norm_num))] at bound
  have square := Real.sq_sqrt (show (0 : Real) ≤ 2 by norm_num)
  nlinarith [Real.sqrt_nonneg (2 : Real)]

-- The same exact argument before locality is imposed: the selected five
-- correlations force dependence of one binary readout on the other setting.
-- This is fixed-hidden-state dependence, not operational communication,
-- causal speed or Lorentz symmetry.
theorem five_correlations_require_distant_setting_dependence
    (μ : Measure H) (left right : S → S → H → Real) (a b c : S)
    (normalized : μ Set.univ = 1)
    (measurable : AEStronglyMeasurable (left a b) μ ∧ AEStronglyMeasurable (left b b) μ ∧
      AEStronglyMeasurable (left c c) μ ∧ AEStronglyMeasurable (right b b) μ ∧
      AEStronglyMeasurable (right c c) μ)
    (dichotomic : ∀ firstSetting secondSetting h,
      (left firstSetting secondSetting h = 1 ∨ left firstSetting secondSetting h = -1) ∧
      (right firstSetting secondSetting h = 1 ∨ right firstSetting secondSetting h = -1))
    (agreement : (∫ h, left b b h * right b b h ∂μ) = -1 ∧
      (∫ h, left c c h * right c c h ∂μ) = -1 ∧
      (∫ h, left a b h * right a b h ∂μ) = -(Real.sqrt 2 / 2) ∧
      (∫ h, left a c h * right a c h ∂μ) = 0 ∧
      (∫ h, left b c h * right b c h ∂μ) = -(Real.sqrt 2 / 2)) :
    (∃ own firstRemote secondRemote h, left own firstRemote h ≠ left own secondRemote h) ∨
    (∃ firstRemote secondRemote own h, right firstRemote own h ≠ right secondRemote own h) := by
  classical
  by_contra noDependence
  push_neg at noDependence
  have ab : (∫ h, left a b h * right b b h ∂μ) = ∫ h, left a b h * right a b h ∂μ := by
    apply integral_congr_ae
    filter_upwards [] with h
    rw [noDependence.2 b a b h]
  have ac : (∫ h, left a b h * right c c h ∂μ) = ∫ h, left a c h * right a c h ∂μ := by
    apply integral_congr_ae
    filter_upwards [] with h
    rw [noDependence.1 a b c h, noDependence.2 c a c h]
  have bc : (∫ h, left b b h * right c c h ∂μ) = ∫ h, left b c h * right b c h ∂μ := by
    apply integral_congr_ae
    filter_upwards [] with h
    rw [noDependence.1 b b c h, noDependence.2 c b c h]
  exact no_common_dichotomic_law_matches_five_correlations μ
    (left a b) (left b b) (left c c) (right b b) (right c c) normalized measurable
    (fun h => ⟨(dichotomic a b h).1, (dichotomic b b h).1, (dichotomic c c h).1,
      (dichotomic b b h).2, (dichotomic c c h).2⟩)
    ⟨agreement.1, agreement.2.1, ab.trans agreement.2.2.1,
      ac.trans agreement.2.2.2.1, bc.trans agreement.2.2.2.2⟩

end PhysicsLogic.Papers.Bell1964.ScalarCommonLaw
