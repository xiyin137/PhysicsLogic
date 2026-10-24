import PhysicsLogicConsumer.RejectedMoves

open PhysicsLogicConsumer.RejectedMoves
open PhysicsLogic.Framework
open FiniteTransitionKernel Filter
open scoped BigOperators Topology

example : acceptance false false = 1 ∧ acceptance false true = 1 / 2 ∧
    acceptance true false = 1 ∧ acceptance true true = 1 := the_actual_boltzmann_acceptance_values

example : (∀ state, (FiniteCanonicalData.mk 1 energy).probability state = target state) ∧
    NormalizedWeightsAt target ∧ NormalizedWeightsAt prepared := the_target_is_the_computed_canonical_distribution

example : ∀ q : Real, (∀ before after, proposal q before after = proposal q after before) ∧
    acceptanceRate q false = 1 - q / 2 ∧ acceptanceRate q true = 1 :=
  the_symmetric_proposal_and_actual_acceptance_rates

example : ∀ q : Real, (attempts q).transition false false = 1 - q / 2 ∧
    (attempts q).transition false true = q / 2 ∧ (attempts q).transition true false = q ∧
    (attempts q).transition true true = 1 - q ∧
    (attempts q).transition false false = acceptedMass q false false + q / 2 :=
  the_attempt_kernel_retains_rejected_mass

example : ∀ q : Real, (0 < q ∧ q ≤ 1) →
    (∀ before after, 0 ≤ acceptedMass q before after) ∧
    ∀ state, 0 < acceptanceRate q state ∧ acceptanceRate q state ≤ 1 :=
  every_physical_proposal_has_positive_acceptance_rate

example : ∀ q : Real, (0 < q ∧ q ≤ 1) →
    (attempts q).DetailedBalanceAt target ∧ (attempts q).NonvacuousFiniteStationaryUpdateAt target :=
  actual_attempts_preserve_the_canonical_law

example : ∀ q : Real, (0 < q ∧ q ≤ 1) → ∀ before after : Bool,
    Tendsto (firstAcceptedBy q before after) atTop (𝓝 ((retained q).transition before after)) :=
  waiting_through_rejections_gives_the_retained_transition

example : ∀ q : Real, (0 < q ∧ q ≤ 1) → ∀ (before : Bool) (count : Nat),
    (∀ after, 0 ≤ firstAcceptedBy q before after count) ∧
    0 ≤ (1 - acceptanceRate q before) ^ count ∧
    (∑ after, firstAcceptedBy q before after count) + (1 - acceptanceRate q before) ^ count = 1 :=
  first_acceptance_and_survival_have_total_probability_one

example : ∀ q : Real, (0 < q ∧ q ≤ 1) → ∀ state : Bool,
    0 < (∑ before, target before * acceptanceRate q before) ∧
    (∑ before, target before * acceptedMass q before state) /
      (∑ before, target before * acceptanceRate q before) = retainedLaw q state :=
  retained_events_have_the_acceptance_weighted_canonical_law

example : ∀ q : Real, retainedLaw q false = (2 - q) / (3 - q) ∧ retainedLaw q true = 1 / (3 - q) :=
  the_retained_law_has_computed_state_weights

example : ∀ q : Real, (0 < q ∧ q ≤ 1) →
    (retained q).DetailedBalanceAt (retainedLaw q) ∧
    (retained q).NonvacuousFiniteStationaryUpdateAt (retainedLaw q) := the_retained_chain_is_stochastic_and_balanced

example : ∀ q : Real, (0 < q ∧ q ≤ 1) →
    retainedLaw q true - target true = q / (3 * (3 - q)) ∧ target true < retainedLaw q true :=
  deleting_rejections_biases_the_high_energy_population

example : ∀ q : Real, (0 < q ∧ q ≤ 1) → ∀ state : Bool, reweightedLaw q state = target state :=
  inverse_acceptance_weighting_recovers_the_stationary_canonical_law

example : acceptance false false = 1 ∧ proposal (1 / 2) false false = 1 / 2 ∧
    acceptedMass (1 / 2) false false = 1 / 2 ∧ acceptanceRate (1 / 2) false = 3 / 4 ∧
    (attempts (1 / 2)).transition false false = 3 / 4 ∧ (retained (1 / 2)).transition false false = 2 / 3 :=
  accepted_self_proposals_are_not_rejected_moves

example : attempts (1 / 2) = refresh target (3 / 4) ∧
    retained (1 / 2) = refresh (retainedLaw (1 / 2)) (5 / 6) := both_concrete_chains_are_computed_refreshes

example : (∀ state, Tendsto (fun steps => (attempts (1 / 2)).evolveSteps steps prepared state)
    atTop (𝓝 (target state))) ∧
    (∀ state, Tendsto (fun steps => (retained (1 / 2)).evolveSteps steps prepared state)
      atTop (𝓝 (retainedLaw (1 / 2) state))) ∧
    target true = 1 / 3 ∧ retainedLaw (1 / 2) true = 2 / 5 :=
  deleting_rejections_changes_the_limit_even_when_both_chains_converge

#print axioms waiting_through_rejections_gives_the_retained_transition
#print axioms inverse_acceptance_weighting_recovers_the_stationary_canonical_law
#print axioms deleting_rejections_changes_the_limit_even_when_both_chains_converge
