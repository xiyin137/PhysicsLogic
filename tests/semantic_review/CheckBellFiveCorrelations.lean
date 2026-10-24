import PhysicsLogic.Papers.Bell1964.CommonProbabilityLaw

set_option autoImplicit false
noncomputable section
open MeasureTheory PhysicsLogic.Papers.Bell1964
open PhysicsLogic.Papers.Bell1964.BellFramework
open PhysicsLogic.Papers.Bell1964.CommonProbabilityLaw

universe u

example {H : Type u} [MeasurableSpace H] (readout : H → Real) :
    (∃! outcomes : H → Outcome, (fun h => singleSpinOutcomeValue (outcomes h)) = readout) ↔
      ∀ h, readout h = 1 ∨ readout h = -1 :=
  scalar_readout_is_uniquely_outcome_encoded_iff_dichotomic readout

example {H : Type u} [MeasurableSpace H] : ∀ (data : CommonProbabilityLaw UnitSetting H),
    let a : UnitSetting := ⟨bellDirectionA, bell_directions_are_unit.1⟩
    let b : UnitSetting := ⟨bellDirectionB, bell_directions_are_unit.2.1⟩
    let c : UnitSetting := ⟨bellDirectionC, bell_directions_are_unit.2.2⟩
    (data.correlation b b = -1 ∧ data.correlation c c = -1 ∧
      data.correlation a b = -(a.val.dot b.val) ∧ data.correlation a c = -(a.val.dot c.val) ∧
      data.correlation b c = -(b.val.dot c.val)) ↔
    ((∫ h, singleSpinOutcomeValue (data.responses.left b h) *
        singleSpinOutcomeValue (data.responses.right b h) ∂data.distribution) = -1 ∧
      (∫ h, singleSpinOutcomeValue (data.responses.left c h) *
        singleSpinOutcomeValue (data.responses.right c h) ∂data.distribution) = -1 ∧
      (∫ h, singleSpinOutcomeValue (data.responses.left a h) *
        singleSpinOutcomeValue (data.responses.right b h) ∂data.distribution) = -(Real.sqrt 2 / 2) ∧
      (∫ h, singleSpinOutcomeValue (data.responses.left a h) *
        singleSpinOutcomeValue (data.responses.right c h) ∂data.distribution) = 0 ∧
      (∫ h, singleSpinOutcomeValue (data.responses.left b h) *
        singleSpinOutcomeValue (data.responses.right c h) ∂data.distribution) = -(Real.sqrt 2 / 2)) :=
  five_source_correlations_iff_scalar_readouts

-- Independent integral-level statement: no compound agreement or opposition predicate.
example {H : Type u} [MeasurableSpace H] (distribution : Measure H)
    (responses : LocalResponses UnitSetting H) :
    let a : UnitSetting := ⟨bellDirectionA, bell_directions_are_unit.1⟩
    let b : UnitSetting := ⟨bellDirectionB, bell_directions_are_unit.2.1⟩
    let c : UnitSetting := ⟨bellDirectionC, bell_directions_are_unit.2.2⟩
    distribution Set.univ = 1 →
    AEStronglyMeasurable (fun h => singleSpinOutcomeValue (responses.left a h)) distribution →
    AEStronglyMeasurable (fun h => singleSpinOutcomeValue (responses.left b h)) distribution →
    AEStronglyMeasurable (fun h => singleSpinOutcomeValue (responses.left c h)) distribution →
    AEStronglyMeasurable (fun h => singleSpinOutcomeValue (responses.right b h)) distribution →
    AEStronglyMeasurable (fun h => singleSpinOutcomeValue (responses.right c h)) distribution →
    ¬((∫ h, singleSpinOutcomeValue (responses.left b h) *
        singleSpinOutcomeValue (responses.right b h) ∂distribution) = -1 ∧
      (∫ h, singleSpinOutcomeValue (responses.left c h) *
        singleSpinOutcomeValue (responses.right c h) ∂distribution) = -1 ∧
      (∫ h, singleSpinOutcomeValue (responses.left a h) *
        singleSpinOutcomeValue (responses.right b h) ∂distribution) = -(a.val.dot b.val) ∧
      (∫ h, singleSpinOutcomeValue (responses.left a h) *
        singleSpinOutcomeValue (responses.right c h) ∂distribution) = -(a.val.dot c.val) ∧
      (∫ h, singleSpinOutcomeValue (responses.left b h) *
        singleSpinOutcomeValue (responses.right c h) ∂distribution) = -(b.val.dot c.val)) :=
  ({ distribution := distribution, responses := responses } : CommonProbabilityLaw UnitSetting H).no_common_probability_law_matches_five_singlet_correlations

example : bellDirectionA.x = Real.sqrt 2 / 2 ∧ bellDirectionA.y = Real.sqrt 2 / 2 ∧
    bellDirectionA.z = 0 ∧ bellDirectionB.x = 1 ∧ bellDirectionB.y = 0 ∧ bellDirectionB.z = 0 ∧
    bellDirectionC.x = Real.sqrt 2 / 2 ∧ bellDirectionC.y = -(Real.sqrt 2 / 2) ∧
    bellDirectionC.z = 0 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms CommonProbabilityLaw.no_common_probability_law_matches_five_singlet_correlations
