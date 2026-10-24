import PhysicsLogic.Papers.Bell1964.ScalarCommonLaw

set_option autoImplicit false
noncomputable section
open MeasureTheory

universe u
variable {H : Type u} [MeasurableSpace H]

example (μ : Measure H) (normalized : μ Set.univ = 1) (f g : H → Real)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (rf : ∀ h, f h = 1 ∨ f h = -1) (rg : ∀ h, g h = 1 ∨ g h = -1)
    (r s : Real) (rr : r = 1 ∨ r = -1) (rs : s = 1 ∨ s = -1) :
    μ.real {h | f h = r ∧ g h = s} =
      (1 + r * (∫ h, f h ∂μ) + s * (∫ h, g h ∂μ) +
        r * s * (∫ h, f h * g h ∂μ)) / 4 :=
  PhysicsLogic.Papers.Bell1964.ScalarCommonLaw.binary_joint_probability_eq_moments
    μ normalized f g hf hg rf rg r s rr rs

example (μ : Measure H) (normalized : μ Set.univ = 1) (f g : H → Real)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (rf : ∀ h, f h = 1 ∨ f h = -1) (rg : ∀ h, g h = 1 ∨ g h = -1)
    (target : Real) :
    (∀ r s : Real, (r = 1 ∨ r = -1) → (s = 1 ∨ s = -1) →
      μ.real {h | f h = r ∧ g h = s} = (1 + r * s * target) / 4) ↔
    (∫ h, f h ∂μ) = 0 ∧ (∫ h, g h ∂μ) = 0 ∧ (∫ h, f h * g h ∂μ) = target :=
  PhysicsLogic.Papers.Bell1964.ScalarCommonLaw.unbiased_binary_joint_law_iff_marginals_and_correlation
    μ normalized f g hf hg rf rg target

-- The complete physical specification uses only ordinary real functions and one measure.
example : ∀ (μ : Measure H) (a b c rightB rightC : H → Real),
    μ Set.univ = 1 →
    (AEStronglyMeasurable a μ ∧ AEStronglyMeasurable b μ ∧ AEStronglyMeasurable c μ ∧
      AEStronglyMeasurable rightB μ ∧ AEStronglyMeasurable rightC μ) →
    (∀ h, (a h = 1 ∨ a h = -1) ∧ (b h = 1 ∨ b h = -1) ∧ (c h = 1 ∨ c h = -1) ∧
      (rightB h = 1 ∨ rightB h = -1) ∧ (rightC h = 1 ∨ rightC h = -1)) →
    ¬((∫ h, b h * rightB h ∂μ) = -1 ∧ (∫ h, c h * rightC h ∂μ) = -1 ∧
      (∫ h, a h * rightB h ∂μ) = -(Real.sqrt 2 / 2) ∧
      (∫ h, a h * rightC h ∂μ) = 0 ∧
      (∫ h, b h * rightC h ∂μ) = -(Real.sqrt 2 / 2)) :=
  PhysicsLogic.Papers.Bell1964.ScalarCommonLaw.no_common_dichotomic_law_matches_five_correlations

#print axioms PhysicsLogic.Papers.Bell1964.ScalarCommonLaw.no_common_dichotomic_law_matches_five_correlations
#print axioms PhysicsLogic.Papers.Bell1964.ScalarCommonLaw.binary_joint_probability_eq_moments
#print axioms PhysicsLogic.Papers.Bell1964.ScalarCommonLaw.unbiased_binary_joint_law_iff_marginals_and_correlation
