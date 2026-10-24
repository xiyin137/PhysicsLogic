import PhysicsLogicConsumer.FrequencyReference

open PhysicsLogicConsumer.FrequencyReference

example : ∀ f r s : Real, 0 < f → 0 < r → 0 < s → s ≠ 1 →
    frequencyRecords.admissible (f, r) ∧ frequencyRecords.admissible (s * f, s * r) ∧
      frequencyRecords.recordAt false (f, r) = frequencyRecords.recordAt false (s * f, s * r) ∧
        frequencyRecords.valueAt (f, r) ≠ frequencyRecords.valueAt (s * f, s * r) :=
  a_common_scale_change_is_invisible_to_the_ratio

example : ∀ q : Real, 0 < q →
    ¬∃ v, frequencyRecords.RecordDeterminesValueAt false (q, 0) v :=
  the_library_rejects_frequency_determination_from_a_ratio

example : ∀ actual : Real × Real, frequencyRecords.admissible actual →
    frequencyRecords.RecordDeterminesValueAt true
      (frequencyRecords.recordAt true actual) actual.1 :=
  the_library_recovers_frequency_with_independent_reference_access

example : ∀ bound : Real, ∃ actual,
    frequencyRecords.admissible actual ∧ frequencyRecords.recordAt false actual = (1, 0) ∧
      bound < frequencyRecords.valueAt actual := an_exact_null_ratio_does_not_bound_the_signal

example : ∀ e d : Real, 0 ≤ d → ∀ actual : Real × Real,
    (boundedReferenceRecords e).admissible actual → |actual.1 / actual.2 - 1| ≤ d →
      (boundedReferenceRecords e).RecordConstrainsValueAt false
        ((boundedReferenceRecords e).recordAt false actual)
        (fun f => |f - 1| ≤ d + e + d * e) :=
  finite_reference_control_bounds_every_compatible_frequency

example : (boundedReferenceRecords (1 / 10)).admissible (231 / 200, 11 / 10) ∧
    frequencyRecords.recordAt false (231 / 200, 11 / 10) = (21 / 20, 0) ∧
      |(231 / 200 : Real) - 1| = 1 / 20 + 1 / 10 + (1 / 20) * (1 / 10) ∧
        (231 / 200 : Real) ≠ 1 := finite_allowances_can_saturate_without_exact_stability
