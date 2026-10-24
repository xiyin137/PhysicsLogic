import PhysicsLogicConsumer.ThermalProbeCompleteness

open PhysicsLogicConsumer.ThermalProbeCompleteness
open PhysicsLogic.Framework.ThermalTransitionSpectrum
open scoped ComplexOrder

noncomputable section

example : ∀ s e t,
    stateOrdered s e t =
      s (lower e) (lower e) * Complex.exp (Complex.I * (Real.log 2 * t : Real)) +
      s (upper e) (upper e) * Complex.exp (-Complex.I * (Real.log 2 * t : Real)) ∧
    stateReverseOrdered s e t =
      s (lower e) (lower e) * Complex.exp (-Complex.I * (Real.log 2 * t : Real)) +
      s (upper e) (upper e) * Complex.exp (Complex.I * (Real.log 2 * t : Real)) :=
  every_state_has_the_same_two_line_diagonal_formula
example : ∀ i, coherent i i = (gibbs i : Complex) :=
  the_coherent_state_has_the_same_energy_populations
example : coherent.PosSemidef ∧ Matrix.trace coherent = 1 :=
  the_coherent_state_is_positive_and_normalized
example : coherent ≠ density ensemble.density := the_coherent_state_is_not_the_gibbs_matrix
example : ∀ e t, stateOrdered coherent e t = ordered gibbs e t ∧
    stateReverseOrdered coherent e t = reverseOrdered gibbs e t :=
  all_resolved_autocorrelations_miss_the_coherence
example : fullProbeAccess.recordAt () coherent = fullProbeAccess.recordAt () (density gibbs) :=
  all_resolved_noise_and_response_records_miss_the_coherence
example : ¬fullProbeAccess.RecordConstrainsValueAt () (fullProbeAccess.recordAt () (density gibbs))
    (fun s => s = density ensemble.density) :=
  the_library_excludes_thermal_certification_without_the_diagonal_restriction
example : Matrix.trace (coherent * probe 0 * probe 1) = (1 / 30 : Complex) ∧
    Matrix.trace (density gibbs * probe 0 * probe 1) = 0 := a_cross_correlation_detects_the_coherence
example : ∀ s, s * hamiltonian = hamiltonian * s → ∀ i j, i ≠ j → s i j = 0 :=
  commuting_with_this_hamiltonian_eliminates_every_off_diagonal_entry
example : coherent * hamiltonian ≠ hamiltonian * coherent :=
  the_coherent_state_does_not_commute_with_the_hamiltonian
example : ∀ s, s.PosSemidef → s * hamiltonian = hamiltonian * s →
    s = density (fun i => (s i i).re) := a_positive_commuting_state_is_its_real_diagonal
example : ∀ s, s.PosSemidef → Matrix.trace s = 1 → s * hamiltonian = hamiltonian * s →
    (∀ e, Balanced (fun i => (s i i).re) e) → s = density ensemble.density :=
  a_commuting_density_with_all_resolved_balances_is_gibbs
example : ∀ s, s.PosSemidef → s * hamiltonian = hamiltonian * s → ∀ t,
    propagator t * s * propagator (-t) = s := a_positive_commuting_state_is_fixed_by_free_evolution
example : 0 < Real.pi / (2 * Real.log 2) ∧
    propagator (Real.pi / (2 * Real.log 2)) * coherent *
      propagator (-(Real.pi / (2 * Real.log 2))) ≠ coherent :=
  the_coherent_state_changes_at_a_positive_time

#print axioms the_library_excludes_thermal_certification_without_the_diagonal_restriction
#print axioms a_commuting_density_with_all_resolved_balances_is_gibbs
#print axioms the_coherent_state_changes_at_a_positive_time

end
