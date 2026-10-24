import PhysicsLogicConsumer.WorkSamplingTail

open PhysicsLogicConsumer.WorkSamplingTail MeasureTheory ProbabilityTheory
open scoped ENNReal
local instance : MeasurableSpace Bool := ⊤

example : variance work law = 999999 / 2500000000 ∧
    0 < variance work law ∧ variance work law < 1 / 1000 :=
  the_ordinary_work_variance_is_small
example : initial.probability false = 999999 / 1000000 ∧ initial.probability true = 1 / 1000000 :=
  actual_canonical_probabilities
example : referenceMean = Real.exp (-freeEnergy) := the_library_derives_the_exact_work_identity
example : law {true} = 1 / 1000000 ∧
    referenceMean / 2 < ∫ s in ({true} : Set Bool), Real.exp (-work s) ∂law :=
  a_millionth_of_the_initial_mass_supplies_more_than_half_the_exponential_mean
example : ∀ n : Nat, sampleLaw n {s | ∀ i, s i = false} = (999999 / 1000000 : ℝ≥0∞) ^ n :=
  independent_repetition_computes_the_missed_event
example : ∀ n : Nat, IsProbabilityMeasure (sampleLaw n) := every_repetition_law_is_normalized
example : ∀ {n : Nat}, 0 < n → ∀ s : Fin n → Bool, (∀ i, s i = false) →
    sampleFreeEnergy s = 0 ∧ Real.log 2 < |sampleFreeEnergy s - freeEnergy| :=
  missing_the_rare_state_misidentifies_free_energy
example : 0 < variance work law ∧ variance work law < 1 / 1000 ∧
    referenceMean = Real.exp (-freeEnergy) ∧
      ∀ n : Nat, 0 < n → n ≤ 1000 →
        (999 / 1000 : ℝ≥0∞) ≤ sampleLaw n {s | s ∈ failureEvent n ∧
          Real.log 2 < |sampleFreeEnergy s - freeEnergy|} :=
  small_work_variance_and_the_exact_identity_do_not_supply_affordable_accuracy

#print axioms small_work_variance_and_the_exact_identity_do_not_supply_affordable_accuracy
