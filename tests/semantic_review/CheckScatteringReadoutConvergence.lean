import PhysicsLogicConsumer.NuclearScattering

open PhysicsLogic.Framework.ElasticSWave PhysicsLogicConsumer.NuclearScattering.ReadoutStability

example : ∀ (shift error : Real),
    phaseApproximationContext.ControlledApproximation (fun _ => shift) (fun _ => 0)
      (Set.Ioc 0 1) (fun _ => True) error ↔ |shift| ≤ error :=
  a_constant_inverse_amplitude_shift_has_exact_uniform_phase_error
example : ∀ tolerance : Real, 0 < tolerance →
    ∃ cutoff : Real, 0 < cutoff ∧ ∀ shift : Real, 0 < shift → shift < cutoff →
      phaseApproximationContext.ControlledApproximation (fun _ => shift) (fun _ => 0)
        (Set.Ioc 0 1) (fun _ => True) tolerance :=
  inverse_amplitude_functions_converge_uniformly_on_the_positive_band
example : ∀ shift : Real, 0 < shift →
    (reducedAmplitude 0 shift - reducedAmplitude shift shift).im = 1 / (2 * shift) ∧
      1 / (2 * shift) ≤ ‖reducedAmplitude shift shift - reducedAmplitude 0 shift‖ :=
  the_moving_momentum_exposes_the_amplitude_error
example : ∀ shift : Real, 0 < shift → shift ≤ 1 →
    phaseApproximationContext.ControlledApproximation (fun _ => shift) (fun _ => 0)
        (Set.Ioc 0 1) (fun _ => True) shift ∧
      (∀ momentum, 0 < momentum →
        NonvacuousElasticSWaveAt shift momentum (reducedAmplitude shift momentum) ∧
          NonvacuousElasticSWaveAt 0 momentum (reducedAmplitude 0 momentum)) ∧
      ¬amplitudeApproximationContext.ControlledApproximation (fun _ => shift) (fun _ => 0)
        (Set.Ioc 0 1) (fun _ => True) (1 / 4) :=
  uniform_phase_control_and_unitarity_do_not_give_uniform_amplitude_control
example : ∀ floor : Real, 0 < floor → floor ≤ 1 →
    ∀ tolerance : Real, 0 < tolerance →
      ∃ cutoff : Real, 0 < cutoff ∧ ∀ shift : Real, 0 < shift → shift < cutoff →
        amplitudeApproximationContext.ControlledApproximation (fun _ => shift) (fun _ => 0)
          (Set.Icc floor 1) (fun _ => True) tolerance :=
  a_positive_momentum_floor_restores_uniform_amplitude_convergence
example : ∀ momentum : Real, 0 < momentum →
    ∀ tolerance : Real, 0 < tolerance →
      ∃ cutoff : Real, 0 < cutoff ∧ ∀ shift : Real, 0 < shift → shift < cutoff →
        ‖reducedAmplitude shift momentum - reducedAmplitude 0 momentum‖ < tolerance :=
  every_fixed_positive_momentum_has_amplitude_convergence

#print axioms a_constant_inverse_amplitude_shift_has_exact_uniform_phase_error
#print axioms inverse_amplitude_functions_converge_uniformly_on_the_positive_band
#print axioms the_moving_momentum_exposes_the_amplitude_error
#print axioms uniform_phase_control_and_unitarity_do_not_give_uniform_amplitude_control
#print axioms a_positive_momentum_floor_restores_uniform_amplitude_convergence
#print axioms every_fixed_positive_momentum_has_amplitude_convergence
