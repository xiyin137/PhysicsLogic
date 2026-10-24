import PhysicsLogic.Papers.Bell1964.ScalarCommonLaw

set_option autoImplicit false
noncomputable section
open MeasureTheory

universe u v
variable {H : Type u} [MeasurableSpace H] {S : Type v}

-- A complete physical reading with no project-defined data or predicates.
example : ∀ (μ : Measure H) (left right : S → S → H → Real) (a b c : S),
    μ Set.univ = 1 →
    (AEStronglyMeasurable (left a b) μ ∧ AEStronglyMeasurable (left b b) μ ∧
      AEStronglyMeasurable (left c c) μ ∧ AEStronglyMeasurable (right b b) μ ∧
      AEStronglyMeasurable (right c c) μ) →
    (∀ own remote h, (left own remote h = 1 ∨ left own remote h = -1) ∧
      (right own remote h = 1 ∨ right own remote h = -1)) →
    ((∫ h, left b b h * right b b h ∂μ) = -1 ∧
      (∫ h, left c c h * right c c h ∂μ) = -1 ∧
      (∫ h, left a b h * right a b h ∂μ) = -(Real.sqrt 2 / 2) ∧
      (∫ h, left a c h * right a c h ∂μ) = 0 ∧
      (∫ h, left b c h * right b c h ∂μ) = -(Real.sqrt 2 / 2)) →
    (∃ own firstRemote secondRemote h, left own firstRemote h ≠ left own secondRemote h) ∨
    (∃ firstRemote secondRemote own h, right firstRemote own h ≠ right secondRemote own h) :=
  PhysicsLogic.Papers.Bell1964.ScalarCommonLaw.five_correlations_require_distant_setting_dependence

#print axioms PhysicsLogic.Papers.Bell1964.ScalarCommonLaw.five_correlations_require_distant_setting_dependence
