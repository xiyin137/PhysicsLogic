import PhysicsLogic.Framework.EquilibriumSampling
import PhysicsLogic.Framework.CanonicalGibbsNormalization
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
An independent finite test of the original Metropolis report p. 8 warning
about deleting forbidden attempts. The two energies are 0 and log 2 in
units with beta=1. Fresh proposals are symmetric, with switching probability
q. A self-proposal is accepted; rejection instead repeats the old state.

The accepted-event law is derived from the actual probability masses, not
assigned as a new target. At q=1/2 both the full and accepted-only chains
converge, but to different distributions. This is not the rigid-disk run,
physical-time dynamics, or a finite-sample confidence claim. Inverse-rate
reweighting below is an identity for the stationary retained-event law;
no random estimator's finite-run accuracy is asserted.
-/

set_option autoImplicit false

namespace PhysicsLogicConsumer.RejectedMoves

open PhysicsLogic.Framework
open FiniteTransitionKernel Filter
open scoped BigOperators Topology

noncomputable section

def energy (state : Bool) : Real := if state then Real.log 2 else 0

def target (state : Bool) : Real := if state then 1 / 3 else 2 / 3

def proposal (q : Real) (before after : Bool) : Real := if after = before then 1 - q else q

def acceptance (before after : Bool) : Real := min 1 (Real.exp (energy before - energy after))

def acceptedMass (q : Real) (before after : Bool) : Real := proposal q before after * acceptance before after

def acceptanceRate (q : Real) (before : Bool) : Real := ∑ after, acceptedMass q before after

def attempts (q : Real) : FiniteTransitionKernel Bool where
  transition before after := acceptedMass q before after +
    if after = before then 1 - acceptanceRate q before else 0

def retained (q : Real) : FiniteTransitionKernel Bool where
  transition before after := acceptedMass q before after / acceptanceRate q before

def retainedLaw (q : Real) (state : Bool) : Real :=
  target state * acceptanceRate q state / ∑ state, target state * acceptanceRate q state

def firstAcceptedBy (q : Real) (before after : Bool) (count : Nat) : Real :=
  ∑ rejected ∈ Finset.range count,
    (1 - acceptanceRate q before) ^ rejected * acceptedMass q before after

def reweightedLaw (q : Real) (state : Bool) : Real :=
  (retainedLaw q state / acceptanceRate q state) /
    ∑ state, retainedLaw q state / acceptanceRate q state

def prepared (state : Bool) : Real := if state then 0 else 1

theorem the_actual_boltzmann_acceptance_values :
    acceptance false false = 1 ∧ acceptance false true = 1 / 2 ∧
      acceptance true false = 1 ∧ acceptance true true = 1 := by
  norm_num [acceptance, energy, Real.exp_neg, Real.exp_log (by norm_num : (0 : Real) < 2)]

theorem the_target_is_the_computed_canonical_distribution :
    (∀ state, (FiniteCanonicalData.mk 1 energy).probability state = target state) ∧
      NormalizedWeightsAt target ∧ NormalizedWeightsAt prepared := by
  refine ⟨?_, ?_, ?_⟩
  · intro state
    have weights (state : Bool) : (FiniteCanonicalData.mk 1 energy).boltzmannWeight state =
        if state then 1 / 2 else 1 := by
      cases state
      · change Real.exp (-(1 : Real) * 0) = 1
        simp only [mul_zero, Real.exp_zero]
      · norm_num [FiniteCanonicalData.boltzmannWeight, energy,
          Real.exp_neg, Real.exp_log (by norm_num : (0 : Real) < 2)]
    simp only [FiniteCanonicalData.probability, FiniteCanonicalData.partition, Fintype.sum_bool, weights]
    cases state <;> norm_num [target]
  · constructor
    · intro state; cases state <;> norm_num [target]
    · norm_num [target, Fintype.sum_bool]
      rfl
  · constructor
    · intro state; cases state <;> norm_num [prepared]
    · norm_num [prepared, Fintype.sum_bool]

theorem the_symmetric_proposal_and_actual_acceptance_rates (q : Real) :
    (∀ before after, proposal q before after = proposal q after before) ∧
      acceptanceRate q false = 1 - q / 2 ∧ acceptanceRate q true = 1 := by
  obtain ⟨ff, ft, tf, tt⟩ := the_actual_boltzmann_acceptance_values
  refine ⟨?_, ?_, ?_⟩
  · intro before after; cases before <;> cases after <;> rfl
  · simp [acceptanceRate, acceptedMass, proposal, ff, ft]; ring
  · simp [acceptanceRate, acceptedMass, proposal, tf, tt]

theorem the_attempt_kernel_retains_rejected_mass (q : Real) :
    (attempts q).transition false false = 1 - q / 2 ∧
      (attempts q).transition false true = q / 2 ∧
      (attempts q).transition true false = q ∧ (attempts q).transition true true = 1 - q ∧
      (attempts q).transition false false = acceptedMass q false false + q / 2 := by
  obtain ⟨ff, ft, tf, tt⟩ := the_actual_boltzmann_acceptance_values
  have rates := the_symmetric_proposal_and_actual_acceptance_rates q
  simp [attempts, acceptedMass, proposal, ff, ft, tf, tt, rates.2.1, rates.2.2]
  constructor <;> ring

theorem every_physical_proposal_has_positive_acceptance_rate
    (q : Real) (domain : 0 < q ∧ q ≤ 1) :
    (∀ before after, 0 ≤ acceptedMass q before after) ∧
      ∀ state, 0 < acceptanceRate q state ∧ acceptanceRate q state ≤ 1 := by
  obtain ⟨ff, ft, tf, tt⟩ := the_actual_boltzmann_acceptance_values
  have rates := the_symmetric_proposal_and_actual_acceptance_rates q
  constructor
  · intro before after
    cases before <;> cases after <;> simp [acceptedMass, proposal, ff, ft, tf, tt] <;> linarith
  · intro state
    cases state <;> simp [rates.2.1, rates.2.2]
    constructor <;> linarith

theorem actual_attempts_preserve_the_canonical_law (q : Real) (domain : 0 < q ∧ q ≤ 1) :
    (attempts q).DetailedBalanceAt target ∧ (attempts q).NonvacuousFiniteStationaryUpdateAt target := by
  obtain ⟨ff, ft, tf, tt, _⟩ := the_attempt_kernel_retains_rejected_mass q
  have balance : (attempts q).DetailedBalanceAt target := by
    intro before after
    cases before <;> cases after <;> simp [target, ff, ft, tf, tt] <;> ring
  refine ⟨balance, (attempts q).detailed_balance_realizes_nonvacuous_stationary_update ?_
    the_target_is_the_computed_canonical_distribution.2.1 balance⟩
  constructor
  · intro before after
    cases before <;> cases after <;> simp [ff, ft, tf, tt] <;> linarith
  · intro before
    cases before <;> simp [ff, ft, tf, tt]

theorem waiting_through_rejections_gives_the_retained_transition
    (q : Real) (domain : 0 < q ∧ q ≤ 1) (before after : Bool) :
    Tendsto (firstAcceptedBy q before after) atTop (𝓝 ((retained q).transition before after)) := by
  have rate := (every_physical_proposal_has_positive_acceptance_rate q domain).2 before
  have decay : |1 - acceptanceRate q before| < 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have limit := ((hasSum_geometric_of_abs_lt_one decay).mul_right (acceptedMass q before after)).tendsto_sum_nat
  simpa [firstAcceptedBy, retained, div_eq_mul_inv, mul_comm] using limit

theorem first_acceptance_and_survival_have_total_probability_one
    (q : Real) (domain : 0 < q ∧ q ≤ 1) (before : Bool) (count : Nat) :
    (∀ after, 0 ≤ firstAcceptedBy q before after count) ∧
      0 ≤ (1 - acceptanceRate q before) ^ count ∧
      (∑ after, firstAcceptedBy q before after count) + (1 - acceptanceRate q before) ^ count = 1 := by
  have physical := every_physical_proposal_has_positive_acceptance_rate q domain
  have survives : 0 ≤ 1 - acceptanceRate q before := sub_nonneg.mpr (physical.2 before).2
  refine ⟨?_, pow_nonneg survives count, ?_⟩
  · intro after
    exact Finset.sum_nonneg (fun rejected _ => mul_nonneg (pow_nonneg survives rejected) (physical.1 before after))
  · have step (after : Bool) (n : Nat) : firstAcceptedBy q before after (n + 1) =
        firstAcceptedBy q before after n + (1 - acceptanceRate q before) ^ n * acceptedMass q before after := by
      simp only [firstAcceptedBy, Finset.sum_range_succ]
    induction count with
    | zero => simp [firstAcceptedBy]
    | succ count previous =>
        simp_rw [step]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, pow_succ]
        change ((∑ after, firstAcceptedBy q before after count) +
          (1 - acceptanceRate q before) ^ count * acceptanceRate q before) +
            (1 - acceptanceRate q before) ^ count * (1 - acceptanceRate q before) = 1
        nlinarith [previous]

theorem retained_events_have_the_acceptance_weighted_canonical_law
    (q : Real) (domain : 0 < q ∧ q ≤ 1) (state : Bool) :
    0 < (∑ before, target before * acceptanceRate q before) ∧
      (∑ before, target before * acceptedMass q before state) /
        (∑ before, target before * acceptanceRate q before) = retainedLaw q state := by
  constructor
  · have rates := the_symmetric_proposal_and_actual_acceptance_rates q
    norm_num [target, rates.2.1, rates.2.2]
    linarith
  ·
    have weightedBalance (before after : Bool) : target before * acceptedMass q before after =
        target after * acceptedMass q after before := by
      obtain ⟨ff, ft, tf, tt⟩ := the_actual_boltzmann_acceptance_values
      cases before <;> cases after <;> simp [acceptedMass, proposal, target, ff, ft, tf, tt] <;> ring
    simp_rw [weightedBalance, ← Finset.mul_sum]
    rfl

theorem the_retained_law_has_computed_state_weights (q : Real) :
    retainedLaw q false = (2 - q) / (3 - q) ∧ retainedLaw q true = 1 / (3 - q) := by
  have rates := the_symmetric_proposal_and_actual_acceptance_rates q
  simp only [retainedLaw, Fintype.sum_bool, target, Bool.false_eq_true, if_false, if_true,
    rates.2.1, rates.2.2, mul_one]
  have total : (1 / 3 : Real) + (2 / 3) * (1 - q / 2) = (3 - q) / 3 := by ring
  have lower : (2 / 3 : Real) * (1 - q / 2) = (2 - q) / 3 := by ring
  simp only [total]
  constructor
  · rw [lower]
    exact div_div_div_cancel_right₀ (by norm_num : (3 : Real) ≠ 0) _ _
  · exact div_div_div_cancel_right₀ (by norm_num : (3 : Real) ≠ 0) _ _

theorem the_retained_chain_is_stochastic_and_balanced
    (q : Real) (domain : 0 < q ∧ q ≤ 1) :
    (retained q).DetailedBalanceAt (retainedLaw q) ∧
      (retained q).NonvacuousFiniteStationaryUpdateAt (retainedLaw q) := by
  have mass := every_physical_proposal_has_positive_acceptance_rate q domain
  have rateF := (the_symmetric_proposal_and_actual_acceptance_rates q).2.1
  have rateT := (the_symmetric_proposal_and_actual_acceptance_rates q).2.2
  obtain ⟨ff, ft, tf, tt⟩ := the_actual_boltzmann_acceptance_values
  have weight := the_retained_law_has_computed_state_weights q
  have denominator : 0 < 3 - q := by linarith
  have lowRate : 0 < 1 - q / 2 := by linarith
  have difference : 2 - q ≠ 0 := ne_of_gt (by linarith : 0 < 2 - q)
  have stochastic : (retained q).StochasticAt := by
    constructor
    · intro before after
      exact div_nonneg (mass.1 before after) (mass.2 before).1.le
    · intro before
      simp only [retained, ← Finset.sum_div]
      change acceptanceRate q before / acceptanceRate q before = 1
      exact div_self (ne_of_gt (mass.2 before).1)
  have normalized : NormalizedWeightsAt (retainedLaw q) := by
    constructor
    · intro state
      cases state <;> simp only [weight.1, weight.2]
      · exact div_nonneg (by linarith) denominator.le
      · positivity
    · rw [Fintype.sum_bool, weight.1, weight.2, ← add_div]
      have numerator : 1 + (2 - q) = 3 - q := by ring
      rw [numerator, div_self (ne_of_gt denominator)]
  have balance : (retained q).DetailedBalanceAt (retainedLaw q) := by
    intro before after
    cases before <;> cases after <;>
      simp [retained, acceptedMass, proposal, ff, ft, tf, tt, rateF, rateT, weight.1, weight.2]
    all_goals field_simp [difference, ne_of_gt lowRate, ne_of_gt denominator]
  exact ⟨balance, (retained q).detailed_balance_realizes_nonvacuous_stationary_update stochastic normalized balance⟩

theorem deleting_rejections_biases_the_high_energy_population
    (q : Real) (domain : 0 < q ∧ q ≤ 1) :
    retainedLaw q true - target true = q / (3 * (3 - q)) ∧ target true < retainedLaw q true := by
  have denominator : 0 < 3 - q := by linarith
  have difference : retainedLaw q true - target true = q / (3 * (3 - q)) := by
    rw [(the_retained_law_has_computed_state_weights q).2]
    dsimp [target]
    field_simp
    ring
  refine ⟨difference, ?_⟩
  have positive : 0 < q / (3 * (3 - q)) := div_pos domain.1 (by positivity)
  linarith

theorem inverse_acceptance_weighting_recovers_the_stationary_canonical_law
    (q : Real) (domain : 0 < q ∧ q ≤ 1) (state : Bool) : reweightedLaw q state = target state := by
  have rates := the_symmetric_proposal_and_actual_acceptance_rates q
  have weight := the_retained_law_has_computed_state_weights q
  have lowRate : 1 - q / 2 ≠ 0 := ne_of_gt (by linarith : 0 < 1 - q / 2)
  have denominator : 3 - q ≠ 0 := ne_of_gt (by linarith : 0 < 3 - q)
  have difference : 2 - q ≠ 0 := ne_of_gt (by linarith : 0 < 2 - q)
  have ratios (state : Bool) : retainedLaw q state / acceptanceRate q state =
      (if state then 1 else 2) / (3 - q) := by
    cases state <;> simp [weight.1, weight.2, rates.2.1, rates.2.2]
    field_simp [denominator, difference, lowRate]
  have total : (1 : Real) / (3 - q) + 2 / (3 - q) = 3 / (3 - q) := by rw [← add_div]; norm_num
  simp only [reweightedLaw, Fintype.sum_bool, ratios]
  cases state <;> simp only [target, Bool.false_eq_true, if_false, if_true, total]
  all_goals exact div_div_div_cancel_right₀ denominator _ _

theorem accepted_self_proposals_are_not_rejected_moves :
    acceptance false false = 1 ∧ proposal (1 / 2) false false = 1 / 2 ∧
      acceptedMass (1 / 2) false false = 1 / 2 ∧ acceptanceRate (1 / 2) false = 3 / 4 ∧
      (attempts (1 / 2)).transition false false = 3 / 4 ∧
      (retained (1 / 2)).transition false false = 2 / 3 := by
  have ff := the_actual_boltzmann_acceptance_values.1
  have rate := (the_symmetric_proposal_and_actual_acceptance_rates (1 / 2)).2.1
  norm_num [proposal, acceptedMass, attempts, retained, ff, rate]

theorem both_concrete_chains_are_computed_refreshes :
    attempts (1 / 2) = refresh target (3 / 4) ∧
      retained (1 / 2) = refresh (retainedLaw (1 / 2)) (5 / 6) := by
  obtain ⟨ff, ft, tf, tt⟩ := the_actual_boltzmann_acceptance_values
  have rates := the_symmetric_proposal_and_actual_acceptance_rates (1 / 2)
  have weight := the_retained_law_has_computed_state_weights (1 / 2)
  constructor
  all_goals
    apply congrArg FiniteTransitionKernel.mk
    funext before after
    cases before <;> cases after <;>
      norm_num [attempts, retained, refresh, acceptedMass, proposal, target,
        ff, ft, tf, tt, rates.2.1, rates.2.2, weight.1, weight.2]

theorem deleting_rejections_changes_the_limit_even_when_both_chains_converge :
    (∀ state, Tendsto (fun steps => (attempts (1 / 2)).evolveSteps steps prepared state)
      atTop (𝓝 (target state))) ∧
    (∀ state, Tendsto (fun steps => (retained (1 / 2)).evolveSteps steps prepared state)
      atTop (𝓝 (retainedLaw (1 / 2) state))) ∧
      target true = 1 / 3 ∧ retainedLaw (1 / 2) true = 2 / 5 := by
  have canonical := the_target_is_the_computed_canonical_distribution
  have selected := (the_retained_chain_is_stochastic_and_balanced (1 / 2) (by norm_num)).2.2.1
  obtain ⟨attemptRefresh, retainedRefresh⟩ := both_concrete_chains_are_computed_refreshes
  refine ⟨?_, ?_, by norm_num [target], ?_⟩
  · intro state
    rw [attemptRefresh]
    exact positive_refresh_probability_gives_actual_distribution_convergence _ _ _ (by norm_num)
      canonical.2.1 canonical.2.2 state
  · intro state
    rw [retainedRefresh]
    exact positive_refresh_probability_gives_actual_distribution_convergence _ _ _ (by norm_num)
      selected canonical.2.2 state
  · norm_num [(the_retained_law_has_computed_state_weights (1 / 2)).2]

end
end PhysicsLogicConsumer.RejectedMoves
