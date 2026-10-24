import PhysicsLogic.Framework.LargeScatteringLengthResummation

open PhysicsLogic.Framework.ElasticSWave

example : ∀ (k p : Real) (f : Complex), NonvacuousElasticSWaveAt k p f ↔
    0 < p ∧ f = ((k : Complex) - Complex.I * (p : Complex))⁻¹ :=
  nonvacuous_elastic_s_wave_iff_explicit_amplitude

example : ∀ (k p : Real) (f : Complex), NonvacuousElasticSWaveAt k p f ↔
    0 < p ∧ f = reducedAmplitude k p ∧ ElasticUnitaryAt p f :=
  nonvacuous_elastic_s_wave_iff_amplitude_and_unitarity

example : ∀ (k p : Real) (f : Complex), NonvacuousElasticSWaveAt k p f →
    ElasticUnitaryAt p f ∧ OpticalTheoremAt p f :=
  nonvacuous_elastic_s_wave_has_unitarity_and_optical_theorem

#print axioms nonvacuous_elastic_s_wave_iff_explicit_amplitude
#print axioms nonvacuous_elastic_s_wave_iff_amplitude_and_unitarity
#print axioms nonvacuous_elastic_s_wave_has_unitarity_and_optical_theorem
