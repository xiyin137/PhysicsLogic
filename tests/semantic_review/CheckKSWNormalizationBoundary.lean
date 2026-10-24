import PhysicsLogicConsumer.NuclearScattering

example :
    let mass : Real := 4 * Real.pi
    let amplitude : Complex := (-1 + Complex.I) / 2
    0 < mass ∧
      (1 + (mass : Complex) * Complex.I / (4 * Real.pi : Real) ≠ 0) ∧
      Complex.I * amplitude = -Complex.I /
        (1 + (mass : Complex) * Complex.I / (4 * Real.pi : Real)) ∧
      Complex.normSq (1 + Complex.I * (mass / (2 * Real.pi) : Real) * amplitude) = 1 ∧
      Complex.normSq (1 + Complex.I * (mass / (4 * Real.pi) : Real) * amplitude) = 1 / 2 :=
  PhysicsLogicConsumer.NuclearScattering.the_bubble_amplitude_needs_the_source_s_matrix_normalization

#print axioms PhysicsLogicConsumer.NuclearScattering.the_bubble_amplitude_needs_the_source_s_matrix_normalization
