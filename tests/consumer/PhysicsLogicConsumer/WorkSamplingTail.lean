import PhysicsLogic.Framework.NonequilibriumWorkIdentity
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-!
An independent two-state sudden quench tests the practical warning following
Jarzynski 1997's Gaussian discussion. Energies and work are measured in units
of k_B T, so beta = 1. The initial excited-state probability is one millionth;
lowering that level by 20 gives small work variance but a dominant exponential
weight. This is a diagnostic, not an example or sufficiency claim in the paper.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace PhysicsLogicConsumer.WorkSamplingTail

open MeasureTheory ProbabilityTheory PhysicsLogic.Framework
open scoped BigOperators ENNReal

local instance : MeasurableSpace Bool := ⊤

def initial : FiniteCanonicalData Bool :=
  ⟨1, fun excited => if excited then Real.log 999999 else 0⟩

def finalState : FiniteCanonicalData Bool :=
  ⟨1, fun excited => initial.energy excited - if excited then 20 else 0⟩

def work (state : Bool) : Real := finalState.energy state - initial.energy state

def law : Measure Bool := initial.law

instance : IsProbabilityMeasure law := initial.finite_canonical_probability_law_is_normalized

def freeEnergy : Real := finalState.freeEnergy - initial.freeEnergy

def referenceMean : Real := ∫ state, Real.exp (-work state) ∂law

def sampleMean {count : Nat} (sample : Fin count -> Bool) : Real :=
  (∑ index, Real.exp (-work (sample index))) / count

def sampleFreeEnergy {count : Nat} (sample : Fin count -> Bool) : Real :=
  -Real.log (sampleMean sample)

def sampleLaw (count : Nat) : Measure (Fin count -> Bool) :=
  Measure.pi (fun _ : Fin count => law)

def failureEvent (count : Nat) : Set (Fin count -> Bool) :=
  {sample | referenceMean / 4 < |sampleMean sample - referenceMean|}

theorem actual_controlled_work : work false = 0 ∧ work true = -20 := by
  norm_num [work, finalState, initial]

theorem actual_canonical_probabilities :
    initial.probability false = 999999 / 1000000 ∧
      initial.probability true = 1 / 1000000 := by
  norm_num [FiniteCanonicalData.probability, FiniteCanonicalData.partition,
    FiniteCanonicalData.boltzmannWeight, initial, Real.exp_neg,
    Real.exp_log (by norm_num : (0 : Real) < 999999)]

theorem actual_probability_masses :
    law {false} = 999999 / 1000000 ∧ law {true} = 1 / 1000000 := by
  constructor
  · rw [law, FiniteCanonicalData.law, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    change ENNReal.ofReal (initial.probability false) = _
    rw [actual_canonical_probabilities.1]
    norm_num [ENNReal.ofReal_div_of_pos]
  · rw [law, FiniteCanonicalData.law, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    change ENNReal.ofReal (initial.probability true) = _
    rw [actual_canonical_probabilities.2]
    norm_num [ENNReal.ofReal_div_of_pos]

theorem the_library_computes_each_observable_mean (observable : Bool -> Real) :
    (∫ state, observable state ∂law) =
      999999 / 1000000 * observable false + 1 / 1000000 * observable true := by
  rw [law, initial.finite_canonical_mean_is_the_actual_weighted_state_sum]
  simp [actual_canonical_probabilities, add_comm]

theorem every_observable_has_a_finite_second_moment (observable : Bool -> Real) :
    MemLp observable 2 law := by
  apply MemLp.of_bound (measurable_of_finite observable).aestronglyMeasurable
    (|observable false| + |observable true|)
  apply Filter.Eventually.of_forall
  intro state
  cases state <;> simp only [Real.norm_eq_abs] <;>
    linarith [abs_nonneg (observable false), abs_nonneg (observable true)]

theorem the_ordinary_work_variance_is_small :
    variance work law = 999999 / 2500000000 ∧
      0 < variance work law ∧ variance work law < 1 / 1000 := by
  have value : variance work law = 999999 / 2500000000 := by
    rw [variance_eq_sub (every_observable_has_a_finite_second_moment work)]
    rw [the_library_computes_each_observable_mean, the_library_computes_each_observable_mean]
    norm_num [actual_controlled_work]
  rw [value]
  norm_num

theorem the_exponential_mean_uses_the_same_work_law :
    referenceMean = (999999 + Real.exp 20) / 1000000 := by
  rw [referenceMean, the_library_computes_each_observable_mean]
  norm_num [actual_controlled_work]
  ring

theorem the_library_derives_the_exact_work_identity : referenceMean = Real.exp (-freeEnergy) := by
  rw [referenceMean, law, initial.finite_canonical_mean_is_the_actual_weighted_state_sum]
  have reweight (state : Bool) :
      initial.probability state * Real.exp (-work state) =
        (finalState.partition / initial.partition) * finalState.probability state := by
    simpa only [work, show initial.beta = (1 : Real) from rfl, neg_mul, one_mul] using
      initial.actual_energy_change_reweights_the_canonical_probability finalState rfl state
  simp_rw [reweight]
  rw [← Finset.mul_sum, finalState.finite_canonical_probabilities_sum_to_one, mul_one]
  simpa only [freeEnergy, show initial.beta = (1 : Real) from rfl, neg_mul, one_mul] using
    initial.finite_partition_ratio_is_exponential_free_energy_difference finalState rfl (by norm_num [initial])

theorem the_negative_work_has_large_exponential_weight : (1048576 : Real) ≤ Real.exp 20 := by
  have base : (2 : Real) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : Real)]
  have power := pow_le_pow_left₀ (by norm_num : (0 : Real) ≤ 2) base 20
  rw [← Real.exp_nat_mul] at power
  norm_num at power ⊢
  exact power

theorem a_millionth_of_the_initial_mass_supplies_more_than_half_the_exponential_mean :
    law {true} = 1 / 1000000 ∧
      referenceMean / 2 < ∫ state in ({true} : Set Bool), Real.exp (-work state) ∂law := by
  refine ⟨actual_probability_masses.2, ?_⟩
  rw [the_exponential_mean_uses_the_same_work_law, integral_singleton]
  norm_num [measureReal_def, actual_probability_masses, actual_controlled_work]
  nlinarith [the_negative_work_has_large_exponential_weight]

theorem the_true_free_energy_is_below_minus_log_two : freeEnergy < -Real.log 2 := by
  have above : (2 : Real) < referenceMean := by
    rw [the_exponential_mean_uses_the_same_work_law]
    nlinarith [the_negative_work_has_large_exponential_weight]
  have logarithm := Real.log_lt_log (by norm_num : (0 : Real) < 2) above
  rw [the_library_derives_the_exact_work_identity, Real.log_exp] at logarithm
  linarith

theorem every_repetition_law_is_normalized (count : Nat) : IsProbabilityMeasure (sampleLaw count) := by
  unfold sampleLaw
  infer_instance

theorem missing_the_rare_state_returns_unit_weight {count : Nat} (positive : 0 < count)
    (sample : Fin count -> Bool) (missed : ∀ index, sample index = false) : sampleMean sample = 1 := by
  simp [sampleMean, missed, actual_controlled_work, Nat.ne_of_gt positive]

theorem missing_the_rare_state_fails_relative_accuracy {count : Nat} (positive : 0 < count)
    (sample : Fin count -> Bool) (missed : ∀ index, sample index = false) : sample ∈ failureEvent count := by
  change referenceMean / 4 < |sampleMean sample - referenceMean|
  rw [missing_the_rare_state_returns_unit_weight positive sample missed,
    the_exponential_mean_uses_the_same_work_law]
  have lower := neg_le_abs (1 - (999999 + Real.exp 20) / 1000000)
  nlinarith [the_negative_work_has_large_exponential_weight]

theorem missing_the_rare_state_misidentifies_free_energy {count : Nat} (positive : 0 < count)
    (sample : Fin count -> Bool) (missed : ∀ index, sample index = false) :
    sampleFreeEnergy sample = 0 ∧ Real.log 2 < |sampleFreeEnergy sample - freeEnergy| := by
  have value : sampleFreeEnergy sample = 0 := by
    rw [sampleFreeEnergy, missing_the_rare_state_returns_unit_weight positive sample missed,
      Real.log_one, neg_zero]
  refine ⟨value, ?_⟩
  rw [value]
  linarith [le_abs_self (0 - freeEnergy), the_true_free_energy_is_below_minus_log_two]

theorem independent_repetition_computes_the_missed_event (count : Nat) :
    sampleLaw count {sample | ∀ index, sample index = false} =
      (999999 / 1000000 : ℝ≥0∞) ^ count := by
  have event : {sample : Fin count -> Bool | ∀ index, sample index = false} =
      Set.pi Set.univ (fun _ : Fin count => ({false} : Set Bool)) := by ext sample; simp
  rw [sampleLaw, event, Measure.pi_pi]
  simp [actual_probability_masses]

theorem affordable_counts_miss_the_rare_state_with_high_probability
    (count : Nat) (affordable : count ≤ 1000) :
    (999 / 1000 : ℝ≥0∞) ≤ sampleLaw count {sample | ∀ index, sample index = false} := by
  rw [independent_repetition_computes_the_missed_event]
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  norm_num only [ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_ofNat]
  have bound := one_add_mul_le_pow (by norm_num : (-2 : Real) ≤ -(1 / 1000000)) count
  have castBound : (count : Real) ≤ 1000 := by exact_mod_cast affordable
  norm_num only [show (1 : Real) + -(1 / 1000000) = 999999 / 1000000 by norm_num] at bound
  linarith

theorem every_affordable_positive_count_has_large_failure_probability
    (count : Nat) (positive : 0 < count) (affordable : count ≤ 1000) :
    (999 / 1000 : ℝ≥0∞) ≤
      sampleLaw count {sample | sample ∈ failureEvent count ∧
        Real.log 2 < |sampleFreeEnergy sample - freeEnergy|} :=
  le_trans (affordable_counts_miss_the_rare_state_with_high_probability count affordable)
    (measure_mono (fun sample selected =>
      ⟨missing_the_rare_state_fails_relative_accuracy positive sample selected,
        (missing_the_rare_state_misidentifies_free_energy positive sample selected).2⟩))

theorem small_work_variance_and_the_exact_identity_do_not_supply_affordable_accuracy :
    0 < variance work law ∧ variance work law < 1 / 1000 ∧
      referenceMean = Real.exp (-freeEnergy) ∧
        ∀ count : Nat, 0 < count -> count ≤ 1000 ->
          (999 / 1000 : ℝ≥0∞) ≤ sampleLaw count {sample | sample ∈ failureEvent count ∧
            Real.log 2 < |sampleFreeEnergy sample - freeEnergy|} :=
  ⟨the_ordinary_work_variance_is_small.2.1, the_ordinary_work_variance_is_small.2.2,
    the_library_derives_the_exact_work_identity, every_affordable_positive_count_has_large_failure_probability⟩

end PhysicsLogicConsumer.WorkSamplingTail
