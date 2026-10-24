import PhysicsLogic.Framework.SpectralGapClustering

open PhysicsLogic.Framework.QuantumGroundSector
open scoped ComplexOrder

variable {A : Type*} [CStarAlgebra A]

example : ∀ s : ProjectedCorrelationFunctional A,
    s.NormalizedPositiveAt ↔ (s.expectation 1 = 1 ∧ ∀ a : A,
      (s.expectation (star a * a)).im = 0 ∧ 0 ≤ (s.expectation (star a * a)).re) :=
  ProjectedCorrelationFunctional.normalized_positive_iff_real_nonnegative

example : ∀ (s : ProjectedCorrelationFunctional A), s.NormalizedPositiveAt →
    ∀ p : A, IsStarProjection p →
      (s.expectation p).im = 0 ∧ 0 ≤ (s.expectation p).re ∧ (s.expectation p).re ≤ 1 :=
  ProjectedCorrelationFunctional.projection_expectation_is_real_probability

example {I : Type*} (s : ProjectedCorrelationFunctional A)
    (finite : I -> ProjectedCorrelationFunctional A) (limit : Filter I) [limit.NeBot] :
    s.WeakStarLimitAt finite limit → (∀ i, (finite i).NormalizedPositiveAt) → s.NormalizedPositiveAt :=
  s.weak_star_limit_preserves_normalized_positivity finite limit

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace Complex H] [CompleteSpace H]
    (v : H) (a : H →L[Complex] H) : 0 ≤ vectorState v (star a * a) :=
  vector_state_nonnegative v a

example {B : Type*} [Fintype B] (rank : Nat) (p a : Matrix B B Complex) :
    IsStarProjection p → a.PosSemidef → 0 ≤ normalizedGroundAverage rank p a :=
  normalized_ground_average_nonnegative rank p a

#print axioms ProjectedCorrelationFunctional.weak_star_limit_preserves_normalized_positivity
#print axioms ProjectedCorrelationFunctional.projection_expectation_is_real_probability
