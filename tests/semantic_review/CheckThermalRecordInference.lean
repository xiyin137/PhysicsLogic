import PhysicsLogicConsumer.ThermalProbeCompleteness

open PhysicsLogicConsumer.ThermalProbeCompleteness
open PhysicsLogic.Framework.ThermalTransitionSpectrum
open scoped ComplexOrder

noncomputable section

example : ∀ s e, 0 < Real.pi / (2 * Real.log 2) ∧
    (fullProbeAccess.recordAt () s e 0).1 = s (lower e) (lower e) + s (upper e) (upper e) ∧
    (fullProbeAccess.recordAt () s e (Real.pi / (2 * Real.log 2))).2 =
      2 * (s (upper e) (upper e) - s (lower e) (lower e)) :=
  the_selected_record_times_measure_population_sum_and_difference

example : ∀ s e,
    s (lower e) (lower e) = (fullProbeAccess.recordAt () s e 0).1 / 2 -
      (fullProbeAccess.recordAt () s e (Real.pi / (2 * Real.log 2))).2 / 4 ∧
    s (upper e) (upper e) = (fullProbeAccess.recordAt () s e 0).1 / 2 +
      (fullProbeAccess.recordAt () s e (Real.pi / (2 * Real.log 2))).2 / 4 :=
  each_population_pair_is_decoded_from_the_actual_records

example : ∀ s t,
    (∀ e : Fin 3, e = 0 ∨ e = 2 →
      (fullProbeAccess.recordAt () s e 0).1 = (fullProbeAccess.recordAt () t e 0).1 ∧
      (fullProbeAccess.recordAt () s e (Real.pi / (2 * Real.log 2))).2 =
        (fullProbeAccess.recordAt () t e (Real.pi / (2 * Real.log 2))).2) ↔
    ∀ i, s i i = t i i := two_disjoint_probes_at_two_times_determine_exactly_the_diagonal

example : ∀ s t, fullProbeAccess.recordAt () s = fullProbeAccess.recordAt () t ↔
    ∀ i, s i i = t i i := complete_probe_records_agree_exactly_when_the_diagonals_agree

example : ∀ s t, s * hamiltonian = hamiltonian * s → t * hamiltonian = hamiltonian * t →
    (∀ i, s i i = t i i) → s = t := commuting_states_with_the_same_diagonal_are_equal

example : ∀ s, s * hamiltonian = hamiltonian * s →
    ((∀ e : Fin 3, e = 0 ∨ e = 2 →
      (fullProbeAccess.recordAt () s e 0).1 =
        (fullProbeAccess.recordAt () (density ensemble.density) e 0).1 ∧
      (fullProbeAccess.recordAt () s e (Real.pi / (2 * Real.log 2))).2 =
        (fullProbeAccess.recordAt () (density ensemble.density) e (Real.pi / (2 * Real.log 2))).2) ↔
    s = density ensemble.density) := a_commuting_state_is_gibbs_exactly_when_the_four_readings_match

example : ∀ s, s.PosSemidef → Matrix.trace s = 1 →
    fullProbeAccess.RecordConstrainsValueAt () (fullProbeAccess.recordAt () s)
      (fun t => ∀ i, t i i = s i i) := the_library_certifies_exactly_the_observed_energy_populations

example : fullProbeAccess.RecordConstrainsValueAt ()
    (fullProbeAccess.recordAt () (density ensemble.density))
    (fun s => s * hamiltonian = hamiltonian * s → s = density ensemble.density) :=
  the_library_certifies_gibbs_conditionally_on_commutation

example : let s := density (![1 / 2, 3 / 10, 1 / 10, 1 / 10] : Population)
    s.PosSemidef ∧ Matrix.trace s = 1 ∧ s * hamiltonian = hamiltonian * s ∧
    (∀ e, fullProbeAccess.recordAt () s e 0 = fullProbeAccess.recordAt () (density gibbs) e 0) ∧
    (fullProbeAccess.recordAt () s 0 (Real.pi / (2 * Real.log 2))).2 ≠
      (fullProbeAccess.recordAt () (density gibbs) 0 (Real.pi / (2 * Real.log 2))).2 ∧
    s ≠ density ensemble.density := equal_time_records_do_not_determine_even_stationary_populations

example : ¬fullProbeAccess.RecordConstrainsValueAt ()
    (fullProbeAccess.recordAt () (density ensemble.density))
    (fun s => s * hamiltonian = hamiltonian * s) :=
  the_library_cannot_certify_commutation_from_gibbs_records

#print axioms the_library_cannot_certify_commutation_from_gibbs_records
#print axioms a_commuting_state_is_gibbs_exactly_when_the_four_readings_match
#print axioms the_library_certifies_gibbs_conditionally_on_commutation
#print axioms equal_time_records_do_not_determine_even_stationary_populations

end
