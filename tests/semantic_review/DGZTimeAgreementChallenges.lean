import PhysicsLogic.Papers.DurrGoldsteinZanghi1992

/- Independent controls of the paper's finite-time inference. These finite
cell tests are not a Bohmian flow or a statement about the actual universe. -/
namespace DGZTimeAgreementChallenges

open MeasureTheory PhysicsLogic.Papers.DurrGoldsteinZanghi1992
open TimeAgreementControls EmpiricalAgreementControls.FiniteTests
open scoped BigOperators ENNReal

noncomputable section

def twoTimes : TimeAgreementData (Fin 3) Unit (Fin 3) :=
  { collection with timeCount := 2, timeAt := Fin.castSucc }

theorem two_time_failures_are_the_first_two_cells (index : Fin 2) :
    twoTimes.disagreementAt index = {index.castSucc} :=
  a_time_fails_exactly_on_its_selected_cell index.castSucc

theorem two_times_retain_the_same_initial_probability_law : twoTimes.Domain := by
  refine ⟨by norm_num [twoTimes], show IsProbabilityMeasure law from inferInstance, ?_, ?_⟩
  · intro index
    rfl
  · intro index
    rw [two_time_failures_are_the_first_two_cells]
    exact measurableSet_singleton _

theorem two_times_retain_the_per_time_empirical_inputs : twoTimes.PerTimeInputs := by
  intro index
  exact the_per_time_empirical_inputs_are_realized index.castSucc

theorem the_restricted_collection_realizes_the_same_source_route :
    twoTimes.SourceResultAt law (fun _ _ => law) :=
  twoTimes.common_born_measure_controls_joint_and_most_time_agreement law (fun _ _ => law)
    ⟨two_times_retain_the_same_initial_probability_law, rfl, fun _ _ _ => rfl⟩
    two_times_retain_the_per_time_empirical_inputs

theorem the_two_time_summed_budget_is_two_thirds : twoTimes.summedBudget = 2 / 3 := by
  norm_num [TimeAgreementData.summedBudget, twoTimes, collection, atTime, data,
    Fin.sum_univ_two, ENNReal.ofReal_div_of_pos, ENNReal.mul_inv_cancel, div_eq_mul_inv]

theorem the_same_initial_configuration_passes_both_times_iff_it_is_the_third_cell
    (configuration : Fin 3) :
    (∀ index, configuration ∉ twoTimes.disagreementAt index) ↔ configuration = 2 := by
  simp_rw [two_time_failures_are_the_first_two_cells]
  change (∀ index : Fin 2, configuration ∉ ({index.castSucc} : Set (Fin 3))) ↔ configuration = 2
  fin_cases configuration <;> norm_num [Fin.forall_fin_two] <;> decide

theorem a_strict_joint_budget_exhibits_passers_without_certifying_every_configuration :
    twoTimes.SourceResultAt law (fun _ _ => law) ∧ twoTimes.summedBudget = 2 / 3 ∧
      (∃ configuration, ∀ index, configuration ∉ twoTimes.disagreementAt index) ∧
      (0 : Fin 3) ∈ twoTimes.anyDisagreement := by
  have route := the_restricted_collection_realizes_the_same_source_route
  refine ⟨route, the_two_time_summed_budget_is_two_thirds,
    twoTimes.a_strict_joint_budget_exhibits_one_configuration_passing_every_selected_time
      route.1.1 route.2.2.1 ?_, ?_⟩
  · rw [the_two_time_summed_budget_is_two_thirds]
    rw [ENNReal.div_lt_iff (by norm_num) (by norm_num)]
    norm_num
  · refine ⟨(0 : Fin 2), ?_⟩
    rw [two_time_failures_are_the_first_two_cells]
    rfl

theorem the_bad_time_tail_includes_its_exact_threshold :
    collection.initialLaw {configuration | (1 : ENNReal) / 3 ≤ collection.disagreementFraction configuration} = 1 ∧
      collection.initialLaw {configuration | (1 : ENNReal) / 3 < collection.disagreementFraction configuration} = 0 := by
  simp_rw [the_actual_bad_time_fraction_is_one_third]
  simp only [le_refl, lt_self_iff_false, Set.setOf_true, Set.setOf_false, measure_empty, and_true]
  exact measure_univ (μ := law)

end
end DGZTimeAgreementChallenges
