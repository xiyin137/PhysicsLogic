import PhysicsLogic.Framework.LargeScatteringLengthResummation

open PhysicsLogic.Framework.ElasticSWave

example : ∀ (p : Real) (f : Complex), 0 < p → (ElasticUnitaryAt p f ↔ OpticalTheoremAt p f) :=
  elastic_unitarity_iff_optical_theorem
example : ∀ (k p : Real), 0 < p → ‖reducedAmplitude k p‖ ≤ p⁻¹ :=
  positive_momentum_bounds_reduced_amplitude
example : ∀ (k v p : Real), 0 < p →
    ‖inverseRangeCorrection v (reducedAmplitude k p)‖ ≤ (|v| / p) * ‖reducedAmplitude k p‖ :=
  real_inverse_range_insertion_has_relative_bound
example : ∀ (k v p : Real), 0 < p →
    ‖reducedAmplitude (k + v) p - (reducedAmplitude k p + inverseRangeCorrection v (reducedAmplitude k p))‖ ≤
      (|v| / p)^2 * ‖reducedAmplitude k p‖ :=
  real_inverse_range_shift_has_relative_quadratic_error
