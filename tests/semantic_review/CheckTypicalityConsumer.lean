import PhysicsLogicConsumer.StatMech

open MeasureTheory
open scoped ENNReal
open PhysicsLogicConsumer.StatMech

example : ∀ (size : Nat) [NeZero size] (state : Fin size),
    SimultaneousTypicality.law size {state} = 1 / (size : ENNReal) :=
  SimultaneousTypicality.each_configuration_has_the_computed_canonical_weight

example : ∀ (size : Nat) [NeZero size] (tests selected : Fin size → Prop),
    (SimultaneousTypicality.context size tests selected).TypicalPropertyBridge ↔
      ∀ state, selected state → ¬tests state :=
  SimultaneousTypicality.the_selection_bridge_iff_no_selected_state_is_excluded

example : ∀ (size : Nat) [NeZero size] (tests selected : Fin size → Prop),
    (SimultaneousTypicality.context size tests selected).TypicalPropertyBridge →
      (SimultaneousTypicality.context size tests selected).TypicalStateScopeInhabitedFor
        (SimultaneousTypicality.law size) →
          ∃ state, selected state ∧ ¬tests state :=
  SimultaneousTypicality.sound_nonempty_selection_requires_a_state_outside_the_test_family

example : (∀ excluded : Fin 100, SimultaneousTypicality.law 100 {state | state ≠ excluded} = 99 / 100) ∧
    ¬(∃ state : Fin 100, ∀ excluded : Fin 100, state ≠ excluded) :=
  SimultaneousTypicality.individually_likely_tests_need_not_have_a_common_passing_state

example : (∀ excluded : Fin 100,
    (SimultaneousTypicality.context 100 (fun _ => True) (fun state => state = 0)).NonvacuousTypicalPropertyFor
      (SimultaneousTypicality.law 100) excluded) ∧
    ¬(SimultaneousTypicality.context 100 (fun _ => True) (fun state => state = 0)).TypicalPropertyBridge :=
  SimultaneousTypicality.individual_nonvacuity_does_not_supply_a_sound_joint_selection

example : (SimultaneousTypicality.context 100 (fun p => p ≠ 0) (fun s => s = 0)).TypicalPropertyBridge ∧
    (SimultaneousTypicality.context 100 (fun p => p ≠ 0) (fun s => s = 0)).TypicalStateScopeInhabitedFor
      (SimultaneousTypicality.law 100) ∧
    {s : Fin 100 | ∀ p : Fin 100, p ≠ 0 → s ≠ p} = {0} ∧
    SimultaneousTypicality.law 100 {s | ∀ p : Fin 100, p ≠ 0 → s ≠ p} = 1 / 100 :=
  SimultaneousTypicality.a_restricted_family_has_a_sound_but_rare_common_passing_set

example : TypicalityReuse.context.NonvacuousTypicalPropertyFor TypicalityReuse.sampleLaw () ∧
    TypicalityReuse.sampleLaw {TypicalityReuse.doubleExcitation} = 1 / 16 ∧
    ¬TypicalityReuse.context.hasProperty TypicalityReuse.doubleExcitation () ∧
    ¬TypicalityReuse.context.UniversalProperty () :=
  TypicalityReuse.high_gibbs_measure_does_not_force_every_actual_sample_to_agree

example : TypicalityReuse.context.hasProperty TypicalityReuse.mixedSample () ∧
    TypicalityReuse.frequency TypicalityReuse.mixedSample = 1 / 2 ∧
    TypicalityReuse.referenceExcitation = 1 / 4 ∧
    TypicalityReuse.frequency TypicalityReuse.mixedSample ≠ TypicalityReuse.referenceExcitation :=
  TypicalityReuse.typical_agreement_does_not_identify_a_finite_frequency_with_the_ensemble_mean

#print axioms SimultaneousTypicality.the_selection_bridge_iff_no_selected_state_is_excluded
#print axioms SimultaneousTypicality.a_restricted_family_has_a_sound_but_rare_common_passing_set
