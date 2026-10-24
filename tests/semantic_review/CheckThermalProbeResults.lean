import PhysicsLogicConsumer.ThermalProbeCompleteness

open PhysicsLogicConsumer.ThermalProbeCompleteness
open PhysicsLogic.Framework.ThermalTransitionSpectrum
open scoped ComplexOrder

noncomputable section

example : ∀ p, Admissible p → (density p).PosSemidef ∧ Matrix.trace (density p) = 1 :=
  admissible_populations_give_positive_unit_trace_states
example : ∀ p t, evolved (density p) t = density p := every_diagonal_state_is_stationary
example : ∀ t, (propagator t).conjTranspose * propagator t = 1 ∧
    propagator t * (propagator t).conjTranspose = 1 := the_propagator_is_unitary
example : ∀ e, (probe e).IsHermitian := each_probe_is_hermitian
example : ∀ beta, alternative ≠
    ({ ensemble with inverseTemperature := beta } : CanonicalEnsemble).density :=
  the_alternative_is_not_gibbs_at_any_temperature
example : recordAccess.recordAt () gibbs = recordAccess.recordAt () alternative :=
  the_same_probe_has_identical_noise_and_response
example : ¬∃ p, recordAccess.RecordDeterminesValueAt () (recordAccess.recordAt () gibbs) p :=
  the_library_excludes_exact_state_recovery_from_this_probe
example : ¬recordAccess.RecordConstrainsValueAt () (recordAccess.recordAt () gibbs)
    (fun p => p = ensemble.density) := the_library_excludes_thermal_certification_from_this_probe
example : noise gibbs 1 0 ≠ noise alternative 1 0 :=
  the_next_probe_distinguishes_the_actual_correlations
example : Balanced alternative 0 ∧ ¬Balanced alternative 1 ∧ ¬Balanced alternative 2 ∧
    alternative ≠ ensemble.density := selected_transition_balance_does_not_establish_the_thermal_state
example : ∀ p, (∑ i, p i) = 1 → (∀ e, Balanced p e) → p = ensemble.density :=
  all_resolved_adjacent_balances_and_normalization_determine_gibbs
example : (((forwardLine alternative 0 + backwardLine alternative 0) / 2 : Real) : Complex) =
    (oscillatorEnergy 1 (Real.log 2) : Complex) *
    (((forwardLine alternative 0 - backwardLine alternative 0) / Real.log 2 : Real) : Complex) :=
  the_nonthermal_probe_obeys_the_same_spectral_fdt

end
