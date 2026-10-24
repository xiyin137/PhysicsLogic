import DGZTimeAgreementChallenges

open MeasureTheory PhysicsLogic.Papers.DurrGoldsteinZanghi1992 DGZTimeAgreementChallenges
open TimeAgreementControls EmpiricalAgreementControls.FiniteTests
open scoped ENNReal

example : twoTimes.SourceResultAt law (fun _ _ => law) :=
  the_restricted_collection_realizes_the_same_source_route

example : ∀ q : Fin 3, (∀ i, q ∉ twoTimes.disagreementAt i) ↔ q = 2 :=
  the_same_initial_configuration_passes_both_times_iff_it_is_the_third_cell

example : twoTimes.SourceResultAt law (fun _ _ => law) ∧ twoTimes.summedBudget = 2 / 3 ∧
    (∃ q, ∀ i, q ∉ twoTimes.disagreementAt i) ∧ (0 : Fin 3) ∈ twoTimes.anyDisagreement :=
  a_strict_joint_budget_exhibits_passers_without_certifying_every_configuration

example : collection.initialLaw {q | (1 : ENNReal) / 3 ≤ collection.disagreementFraction q} = 1 ∧
    collection.initialLaw {q | (1 : ENNReal) / 3 < collection.disagreementFraction q} = 0 :=
  the_bad_time_tail_includes_its_exact_threshold

#print axioms a_strict_joint_budget_exhibits_passers_without_certifying_every_configuration
#print axioms the_bad_time_tail_includes_its_exact_threshold
