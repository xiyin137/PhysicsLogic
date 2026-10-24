import PhysicsLogic.Papers.Bell1964.CommonProbabilityLaw

set_option autoImplicit false
noncomputable section
open MeasureTheory PhysicsLogic.Papers.Bell1964
open PhysicsLogic.Papers.Bell1964.BellFramework
open PhysicsLogic.Papers.Bell1964.CommonProbabilityLaw

universe u
variable {H : Type u} [MeasurableSpace H]

-- Independent complete statement: both wings initially accept both settings.
example : ∀ (μ : Measure H) (responses : BipartiteResponses UnitSetting H),
    let a : UnitSetting := ⟨bellDirectionA, bell_directions_are_unit.1⟩
    let b : UnitSetting := ⟨bellDirectionB, bell_directions_are_unit.2.1⟩
    let c : UnitSetting := ⟨bellDirectionC, bell_directions_are_unit.2.2⟩
    μ Set.univ = 1 →
    AEStronglyMeasurable (fun h => singleSpinOutcomeValue (responses.left a b h)) μ →
    AEStronglyMeasurable (fun h => singleSpinOutcomeValue (responses.left b b h)) μ →
    AEStronglyMeasurable (fun h => singleSpinOutcomeValue (responses.left c c h)) μ →
    AEStronglyMeasurable (fun h => singleSpinOutcomeValue (responses.right b b h)) μ →
    AEStronglyMeasurable (fun h => singleSpinOutcomeValue (responses.right c c h)) μ →
    ((∫ h, singleSpinOutcomeValue (responses.left b b h) *
        singleSpinOutcomeValue (responses.right b b h) ∂μ) = -1 ∧
      (∫ h, singleSpinOutcomeValue (responses.left c c h) *
        singleSpinOutcomeValue (responses.right c c h) ∂μ) = -1 ∧
      (∫ h, singleSpinOutcomeValue (responses.left a b h) *
        singleSpinOutcomeValue (responses.right a b h) ∂μ) = -(a.val.dot b.val) ∧
      (∫ h, singleSpinOutcomeValue (responses.left a c h) *
        singleSpinOutcomeValue (responses.right a c h) ∂μ) = -(a.val.dot c.val) ∧
      (∫ h, singleSpinOutcomeValue (responses.left b c h) *
        singleSpinOutcomeValue (responses.right b c h) ∂μ) = -(b.val.dot c.val)) →
    (∃ own firstRemote secondRemote h,
      responses.left own firstRemote h ≠ responses.left own secondRemote h) ∨
    (∃ firstRemote secondRemote own h,
      responses.right firstRemote own h ≠ responses.right secondRemote own h) :=
  five_singlet_correlations_require_distant_setting_dependence

#print axioms five_singlet_correlations_require_distant_setting_dependence
