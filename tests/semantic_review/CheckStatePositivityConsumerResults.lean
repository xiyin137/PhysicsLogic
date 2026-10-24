import PhysicsLogicConsumer.StatePositivity

open PhysicsLogicConsumer.StatePositivity

example : (distorted.expectation 1 = 1 ∧ ∀ a : Algebra,
    0 ≤ (distorted.expectation (star a * a)).re) ∧
    IsStarProjection yes ∧ yes ≠ 0 ∧ yes ≠ 1 ∧
    distorted.expectation yes = 1 / 2 + Complex.I ∧
    ¬distorted.NormalizedPositiveAt ∧ mixture.NormalizedPositiveAt ∧
    mixture.expectation yes = 1 / 2 :=
  a_normalized_real_part_is_not_a_probability_state

example : ∀ p : Algebra, IsStarProjection p →
    (mixture.expectation p).im = 0 ∧ 0 ≤ (mixture.expectation p).re ∧ (mixture.expectation p).re ≤ 1 :=
  the_library_bounds_every_projection_probability

example : distorted.expectation 1 = 1 ∧ ∀ a : Algebra,
    0 ≤ (distorted.expectation (star a * a)).re :=
  the_distorted_functional_passes_the_old_definition

example : distorted.expectation yes = 1 / 2 + Complex.I ∧
    (distorted.expectation yes).im = 1 := the_distorted_yes_probability_is_not_real

example : ¬distorted.NormalizedPositiveAt := the_repaired_definition_rejects_the_distorted_functional
example : mixture.NormalizedPositiveAt := the_mixture_is_normalized_positive

#print axioms a_normalized_real_part_is_not_a_probability_state
