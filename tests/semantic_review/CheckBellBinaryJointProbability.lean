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
