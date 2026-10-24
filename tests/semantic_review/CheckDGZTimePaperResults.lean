import PhysicsLogic.Papers.DurrGoldsteinZanghi1992

open MeasureTheory PhysicsLogic.Papers.DurrGoldsteinZanghi1992
open scoped ENNReal
variable {C E T : Type} [MeasurableSpace C] [MeasurableSpace E]

example : ∀ (d : TimeAgreementData C E T) (initial : Measure C) (reference : T → E → Measure C),
    d.SourceDomainAt initial reference → d.PerTimeInputs → d.SourceResultAt initial reference :=
  TimeAgreementData.common_born_measure_controls_joint_and_most_time_agreement

example : ∀ (d : TimeAgreementData C E T), d.Domain → d.JointFailureBound → d.summedBudget < 1 →
    ∃ q, ∀ i, q ∉ d.disagreementAt i :=
  TimeAgreementData.a_strict_joint_budget_exhibits_one_configuration_passing_every_selected_time

example : ∀ {T : QuantumEquilibriumTypes} (f : QuantumEquilibriumFramework T),
    f.TimeCollectionSetup → f.PerTimeTypicalityInputs → f.TimeCollectionResult :=
  QuantumEquilibriumFramework.one_initial_born_measure_controls_joint_and_most_selected_times

open TimeAgreementControls

example : collection.summedBudget = 1 ∧ collection.averageBudget = 1 / 3 :=
  the_joint_budget_and_average_budget_are_different

example : collection.Domain ∧ collection.TimewiseFailureBounds ∧ collection.MostTimesFailureBounds ∧
    (∀ q, collection.disagreementFraction q < 1 / 2) ∧
      ¬(∃ q, ∀ i, q ∉ collection.disagreementAt i) :=
  most_times_agreement_does_not_supply_all_times_agreement

example : (∀ t, IsProbabilityMeasure (movingLaw t)) ∧
    (∀ t, movingLaw t (collection.disagreementAt t) = 0) ∧
    collection.initialLaw collection.anyDisagreement = 1 ∧
    ¬(∀ t, movingLaw t = collection.initialLaw) :=
  time_dependent_zero_failures_do_not_give_a_common_zero_failure

example : IsProbabilityMeasure emptyCollection.initialLaw ∧ emptyCollection.CommonInitialLaw ∧
    emptyCollection.disagreementFraction 0 = 0 ∧ ¬emptyCollection.Domain :=
  empty_time_selection_does_not_realize_the_empirical_domain

open EmpiricalAgreementControls.RareEnvironment in
example : data.ProbabilityDomain ∧ data.AgreementDisintegration ∧
    data.unconditionalFailure = 1 / 100 ∧ law {true} = 1 / 100 ∧
    data.admissibleEnvironment true ∧ data.conditionalFailure true = 1 ∧ ¬data.JointFailureBounds :=
  small_averaged_failure_does_not_control_every_admissible_environment

#print axioms TimeAgreementData.common_born_measure_controls_joint_and_most_time_agreement
#print axioms QuantumEquilibriumFramework.one_initial_born_measure_controls_joint_and_most_selected_times
