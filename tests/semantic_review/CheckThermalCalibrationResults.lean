import PhysicsLogicConsumer.ThermalProbeCompleteness

open PhysicsLogicConsumer.ThermalProbeCompleteness
open PhysicsLogicConsumer.ThermalProbeCompleteness.Calibration
open scoped ComplexOrder

noncomputable section

example : ∀ (c : Configuration) (e : Fin 3), (detector c e).IsHermitian ∧ (drive c e).IsHermitian :=
  real_gains_preserve_hermitian_probes

example (c : Configuration) (e : Fin 3) (t : Real) : records c e t =
    ((c.detectorGain e : Complex)^2 * (fullProbeAccess.recordAt () c.state e t).1,
      ((c.detectorGain e * c.driveGain e : Real) : Complex) * (fullProbeAccess.recordAt () c.state e t).2) :=
  actual_trace_records_scale_quadratically_and_bilinearly c e t

example (c : Configuration) (e : Fin 3) :
    (records c e 0).1 = (c.detectorGain e : Complex)^2 *
      (c.state (lower e) (lower e) + c.state (upper e) (upper e)) ∧
    (records c e (Real.pi / (2 * Real.log 2))).2 =
      ((c.detectorGain e * c.driveGain e : Real) : Complex) *
        (2 * (c.state (upper e) (upper e) - c.state (lower e) (lower e))) :=
  the_two_readings_retain_the_relative_gain c e

example (c : Configuration) (e : Fin 3) (nonzero : c.detectorGain e ≠ 0)
    (matched : c.driveGain e = c.detectorGain e) :
    (records c e (Real.pi / (2 * Real.log 2))).2 = -(2 / 3 : Complex) * (records c e 0).1 ↔
    c.state (upper e) (upper e) = (1 / 2 : Complex) * c.state (lower e) (lower e) :=
  matched_nonzero_gain_cancels_exactly_in_the_balance_test c e nonzero matched

example : ∀ (c : Configuration) (positive : c.state.PosSemidef) (normalized : Matrix.trace c.state = 1)
    (commutes : c.state * hamiltonian = hamiltonian * c.state)
    (nonzero : ∀ e, c.detectorGain e ≠ 0) (matched : ∀ e, c.driveGain e = c.detectorGain e),
    (∀ e, (records c e (Real.pi / (2 * Real.log 2))).2 = -(2 / 3 : Complex) * (records c e 0).1) ↔
      c.state = density ensemble.density :=
  normalized_commuting_states_are_identified_without_absolute_gain_calibration

example : access.admissible reference ∧ access.admissible miscalibrated :=
  reference_and_alternative_are_stationary_positive_normalized_with_positive_gains

example (c : Configuration) (e : Fin 3) (t : Real) : records c e t =
    ((c.detectorGain e : Complex)^2 *
      (c.state (lower e) (lower e) + c.state (upper e) (upper e)) *
        ((Complex.exp (Complex.I * (Real.log 2 * t : Real)) +
          Complex.exp (-Complex.I * (Real.log 2 * t : Real))) / 2),
      if t < 0 then 0 else Complex.I *
        (((c.detectorGain e * c.driveGain e : Real) : Complex) *
          (c.state (lower e) (lower e) - c.state (upper e) (upper e))) *
            (Complex.exp (Complex.I * (Real.log 2 * t : Real)) -
              Complex.exp (-Complex.I * (Real.log 2 * t : Real)))) :=
  all_time_records_depend_on_two_gain_weighted_population_combinations c e t

example : records reference = records miscalibrated :=
  all_three_complete_records_agree_despite_relative_miscalibration

example : ∀ (e : Fin 3), (records reference e 0).1 ≠ 0 ∧
    (records reference e (Real.pi / (2 * Real.log 2))).2 ≠ 0 :=
  every_reference_channel_has_nonzero_noise_and_response

example : miscalibrated.state ≠ density ensemble.density :=
  the_alternative_state_is_not_gibbs_at_the_declared_temperature

example : ¬∃ state, access.RecordDeterminesValueAt () (records reference) state :=
  the_library_cannot_recover_the_state_with_uncertain_relative_gains

example : ¬access.RecordConstrainsValueAt () (records reference) (fun state => state = density ensemble.density) :=
  the_library_cannot_certify_gibbs_with_uncertain_relative_gains

end
