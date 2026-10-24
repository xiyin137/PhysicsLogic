import PhysicsLogicConsumer.NuclearScattering

open PhysicsLogic.Framework.ElasticSWave PhysicsLogicConsumer.NuclearScattering

example : ∀ (k p : Real) (f : Complex), 0 < p →
    f = ((k : Complex) - Complex.I * (p : Complex))⁻¹ →
    Complex.normSq (1 + 2 * Complex.I * (p : Complex) * f) = 1 ∧
      f.im = p * Complex.normSq f :=
  the_real_phase_formula_supplies_both_unitarity_readouts

example : ∀ (scale p : Real), 0 < p → contactAmplitude 0 scale p = 0 ∧
    ElasticUnitaryAt p 0 ∧ OpticalTheoremAt p 0 ∧
      ¬∃ k : Real, NonvacuousElasticSWaveAt k p 0 :=
  zero_contact_is_unitary_but_outside_the_finite_inverse_range_chart

#print axioms the_real_phase_formula_supplies_both_unitarity_readouts
#print axioms zero_contact_is_unitary_but_outside_the_finite_inverse_range_chart
