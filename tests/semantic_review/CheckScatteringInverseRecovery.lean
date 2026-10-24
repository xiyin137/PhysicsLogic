import PhysicsLogicConsumer.NuclearScattering

open PhysicsLogic.Framework.ElasticSWave PhysicsLogicConsumer.NuclearScattering.ReadoutStability

example : ∀ large momentum : Real, 0 < large → 0 < momentum →
    ‖reducedAmplitude large momentum - reducedAmplitude (2 * large) momentum‖ ≤ 1 / (2 * large) :=
  large_phase_values_have_small_amplitude_separation

example : ∀ tolerance : Real, 0 < tolerance → ∃ large : Real, 1 ≤ large ∧
    (∀ momentum, 0 < momentum →
      NonvacuousElasticSWaveAt large momentum (reducedAmplitude large momentum) ∧
        NonvacuousElasticSWaveAt (2 * large) momentum (reducedAmplitude (2 * large) momentum)) ∧
    amplitudeApproximationContext.ControlledApproximation (fun _ => large) (fun _ => 2 * large)
      (Set.Icc 1 2) (fun _ => True) tolerance ∧
    ¬phaseApproximationContext.ControlledApproximation (fun _ => large) (fun _ => 2 * large)
      (Set.Icc 1 2) (fun _ => True) (1 / 2) :=
  exact_unitarity_and_a_positive_momentum_floor_do_not_control_inverse_recovery

example : ∀ (left right : Real → Real) (error : Real),
    amplitudeApproximationContext.ControlledApproximation left right (Set.Icc 1 2) (fun _ => True) error →
    (∀ momentum ∈ Set.Icc (1 : Real) 2, |left momentum| ≤ 1 ∧ |right momentum| ≤ 1) →
    phaseApproximationContext.ControlledApproximation left right (Set.Icc 1 2) (fun _ => True) (9 * error) :=
  bounded_phase_values_on_a_fixed_band_allow_stable_inverse_recovery

#print axioms large_phase_values_have_small_amplitude_separation
#print axioms exact_unitarity_and_a_positive_momentum_floor_do_not_control_inverse_recovery
#print axioms bounded_phase_values_on_a_fixed_band_allow_stable_inverse_recovery
