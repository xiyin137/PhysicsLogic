import PhysicsLogicConsumer.MeasurementRecords

open PhysicsLogicConsumer.MeasurementRecords
open ExactTemperatureInformation

example : ∀ reading temperature : Real,
    (∃ configuration, biasedThermometers.RecordFiberAt false reading configuration ∧
      biasedThermometers.valueAt configuration = temperature) ↔
    max 0 (reading - 1) ≤ temperature ∧ temperature ≤ reading + 1 :=
  compatible_temperature_iff_exact_interval

example : ∀ (reading : Real) (property : Real → Prop),
    biasedThermometers.RecordConstrainsValueAt false reading property ↔
    -1 ≤ reading ∧ ∀ temperature : Real,
      max 0 (reading - 1) ≤ temperature → temperature ≤ reading + 1 → property temperature :=
  record_constraint_iff_exact_interval

example : ∀ reading value : Real,
    biasedThermometers.RecordDeterminesValueAt false reading value ↔
    reading = -1 ∧ value = 0 :=
  exact_temperature_iff_lowest_possible_reading

example : ∀ reading estimate error : Real,
    biasedThermometers.RecordConstrainsValueAt false reading
      (fun temperature => |temperature - estimate| ≤ error) ↔
    -1 ≤ reading ∧ |max 0 (reading - 1) - estimate| ≤ error ∧
      |reading + 1 - estimate| ≤ error :=
  uniform_error_iff_both_exact_endpoints

example : ∀ reading estimate error : Real, 1 ≤ reading →
    (biasedThermometers.RecordConstrainsValueAt false reading
      (fun temperature => |temperature - estimate| ≤ error) ↔
    |estimate - reading| + 1 ≤ error) :=
  uniform_absolute_error_iff_displacement_plus_bias

example : ∀ reading estimate : Real, 1 ≤ reading →
    (biasedThermometers.RecordConstrainsValueAt false reading
      (fun temperature => |temperature - estimate| ≤ 1) ↔ estimate = reading) :=
  the_display_is_the_only_estimate_with_unit_worst_case_error

example : ∀ reading error : Real, 1 ≤ reading → error < 1 →
    ¬∃ estimate, biasedThermometers.RecordConstrainsValueAt false reading
      (fun temperature => |temperature - estimate| ≤ error) :=
  no_estimate_has_a_uniform_error_below_the_bias_bound

#print axioms compatible_temperature_iff_exact_interval
#print axioms record_constraint_iff_exact_interval
#print axioms exact_temperature_iff_lowest_possible_reading
#print axioms uniform_error_iff_both_exact_endpoints
#print axioms uniform_absolute_error_iff_displacement_plus_bias
#print axioms the_display_is_the_only_estimate_with_unit_worst_case_error
#print axioms no_estimate_has_a_uniform_error_below_the_bias_bound
