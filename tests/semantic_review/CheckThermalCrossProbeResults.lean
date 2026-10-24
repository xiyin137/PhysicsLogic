import PhysicsLogicConsumer.ThermalProbeCompleteness

open PhysicsLogicConsumer.ThermalProbeCompleteness
open CrossProbeScope
open scoped ComplexOrder

example : ∀ (first second : Operator), records first = records second ↔
    ∀ initial final : Fin 4, initial.val % 2 = final.val % 2 → first initial final = second initial final :=
  complete_cross_records_agree_exactly_on_even_separation_entries

example : fullProbeAccess.recordAt () coherent = fullProbeAccess.recordAt () (density gibbs) ∧
    records coherent ≠ records (density gibbs) := cross_records_retain_more_information_than_all_autocorrelations

example : ∀ (actual : Operator), actual.PosSemidef → Matrix.trace actual = 1 →
    access.RecordConstrainsValueAt () (records actual)
      (fun state => ∀ initial final : Fin 4, initial.val % 2 = final.val % 2 →
        state initial final = actual initial final) := the_library_certifies_the_actual_even_separation_entries

example : ∀ (first second : Operator),
    (∀ initial final : Fin 4, initial.val % 2 ≠ final.val % 2 → first initial final = 0) →
    (∀ initial final : Fin 4, initial.val % 2 ≠ final.val % 2 → second initial final = 0) →
    (records first = records second ↔ first = second) := absence_of_cross_parity_coherence_makes_the_record_complete

example : coherent.PosSemidef ∧ Matrix.trace coherent = 1 ∧
    propagator (Real.pi / (2 * Real.log 2)) * coherent *
      propagator (-(Real.pi / (2 * Real.log 2))) ≠ coherent ∧
    access.RecordConstrainsValueAt () (records coherent)
      (fun state => (∀ initial final : Fin 4, initial.val % 2 ≠ final.val % 2 →
        state initial final = 0) → state = coherent) := the_conditional_recovery_includes_an_actual_nonstationary_state

example : CrossProbeScope.hidden.PosSemidef ∧ Matrix.trace CrossProbeScope.hidden = 1 :=
  the_hidden_coherence_is_positive_and_normalized

example : records CrossProbeScope.hidden = records (density gibbs) ∧ CrossProbeScope.hidden ≠ density ensemble.density :=
  all_cross_records_still_miss_a_positive_nongibbs_coherence

example : outerProbe.IsHermitian ∧ Matrix.trace (CrossProbeScope.hidden * outerProbe) = (1 / 30 : Complex) ∧
    Matrix.trace (density gibbs * outerProbe) = 0 ∧
    ∀ edge time, Matrix.trace (CrossProbeScope.hidden * evolved (probe edge) time) = 0 ∧
      Matrix.trace (density gibbs * evolved (probe edge) time) = 0 :=
  the_missing_coherence_has_an_independent_hermitian_readout

example : ¬∃ state, access.RecordDeterminesValueAt () (records (density gibbs)) state :=
  the_library_rejects_full_state_recovery_from_all_cross_records

#print axioms complete_cross_records_agree_exactly_on_even_separation_entries
#print axioms the_conditional_recovery_includes_an_actual_nonstationary_state
#print axioms the_library_rejects_full_state_recovery_from_all_cross_records
