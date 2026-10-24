import PhysicsLogic.Framework.LinearRelativeStateMeasurement
import PhysicsLogic.Framework.Entanglement
import PhysicsLogic.Philosophy.OperationalValue
import PhysicsLogic.Framework.ControlledSymmetryFalsification

/-!
# Independent Physical Record Tests

A three-outcome complex state tests calibrated quantum recording without
either paper's witnesses. Two classical thermometers with an unknown common
bias distinguish agreement, temperature determination, and reference access.
All statements refer to the specified readout model, not conscious knowledge
or an observer-independent selection of a quantum outcome.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogicConsumer.MeasurementRecords

open PhysicsLogic.Framework.CoherentRecordMeasurement
open PhysicsLogic.Philosophy.Measurement

def threeOutcomeProcess : Process (Fin 3) where
  inputAmplitude := fun outcome =>
    if outcome = 0 then Complex.mk (1 / 3) 0
      else if outcome = 1 then Complex.mk 0 (2 / 3) else Complex.mk (2 / 3) 0
  measurement := recordingMap
  communication := communicationMap

theorem three_outcome_calibration_and_normalization : threeOutcomeProcess.ComparisonInputs := by
  refine ⟨⟨?_, recording_map_is_calibrated⟩, communication_map_is_calibrated⟩
  have thirdNotFirst : (2 : Fin 3) ≠ 0 := by decide
  have thirdNotSecond : (2 : Fin 3) ≠ 1 := by decide
  norm_num [Process.NormalizedInput, threeOutcomeProcess, Fin.sum_univ_three, Complex.normSq_apply,
    thirdNotFirst, thirdNotSecond]
  rfl

theorem the_library_derives_three_outcome_record_agreement :
    threeOutcomeProcess.NonvacuousRecordComparisonAt :=
  threeOutcomeProcess.comparison_inputs_derive_nonvacuous_record_result
    three_outcome_calibration_and_normalization

theorem the_library_preserves_actual_quantum_normalization :
    squaredNorm threeOutcomeProcess.measuredState = 1 ∧
      squaredNorm threeOutcomeProcess.comparedState = 1 :=
  threeOutcomeProcess.calibration_preserves_normalization three_outcome_calibration_and_normalization

theorem the_library_preserves_the_imaginary_coefficient :
    threeOutcomeProcess.comparedState (1, 1, 1) = Complex.mk 0 (2 / 3) :=
  (threeOutcomeProcess.calibration_preserves_the_same_input_coefficients
    three_outcome_calibration_and_normalization.1.2
    three_outcome_calibration_and_normalization.2 1).2

theorem two_distinct_input_amplitudes_are_nonzero :
    threeOutcomeProcess.inputAmplitude 0 ≠ 0 ∧ threeOutcomeProcess.inputAmplitude 2 ≠ 0 := by
  have thirdNotFirst : (2 : Fin 3) ≠ 0 := by decide
  have thirdNotSecond : (2 : Fin 3) ≠ 1 := by decide
  norm_num [threeOutcomeProcess, Complex.ext_iff, thirdNotFirst, thirdNotSecond]

theorem the_library_excludes_a_single_outcome_state_after_communication :
    ¬∃ outcome, threeOutcomeProcess.HasCertainComparedOutcome outcome := by
  rintro ⟨outcome, certain⟩
  exact threeOutcomeProcess.two_supported_alternatives_exclude_certain_compared_outcome
    three_outcome_calibration_and_normalization.1.2
    three_outcome_calibration_and_normalization.2 0 2 (by decide)
    two_distinct_input_amplitudes_are_nonzero.1 two_distinct_input_amplitudes_are_nonzero.2 outcome certain

theorem the_library_recovers_the_value_from_a_pointer_record :
    threeOutcomeProcess.toCorrelationAccessContext.RecordDeterminesValueAt false (Sum.inr 2) 2 :=
  threeOutcomeProcess.pointer_record_determines_the_correlated_value
    three_outcome_calibration_and_normalization.1.2 2 two_distinct_input_amplitudes_are_nonzero.2

theorem the_library_does_not_turn_a_match_record_into_an_outcome :
    ¬∃ value, threeOutcomeProcess.toCorrelationAccessContext.RecordDeterminesValueAt
      true (Sum.inl true) value :=
  threeOutcomeProcess.correlation_record_does_not_determine_the_individual_value
    three_outcome_calibration_and_normalization.1.2 0 2 (by decide)
    two_distinct_input_amplitudes_are_nonzero.1 two_distinct_input_amplitudes_are_nonzero.2

def biasedThermometers : RecordAccessContext (Real × Real) Bool Real Real where
  admissible := fun configuration => 0 ≤ configuration.1 ∧ |configuration.2| ≤ 1
  recordAt := fun _ configuration => configuration.1 + configuration.2
  valueAt := Prod.fst

theorem the_two_thermometers_agree_on_all_admitted_runs :
    biasedThermometers.NonvacuousRecordAgreementAt false true := by
  refine ⟨by decide, ⟨(300, 0), ?_⟩, fun _ _ => rfl⟩
  norm_num [biasedThermometers]

theorem the_library_rejects_temperature_determination_from_common_bias_agreement :
    biasedThermometers.NonvacuousRecordAgreementAt false true ∧
      ¬∃ value, biasedThermometers.RecordDeterminesValueAt false 300 value := by
  refine ⟨the_two_thermometers_agree_on_all_admitted_runs, ?_⟩
  simpa [biasedThermometers] using
    biasedThermometers.ambiguous_record_does_not_determine_a_value false (300, 0) (299, 1)
      (by norm_num [biasedThermometers]) (by norm_num [biasedThermometers])
      (by norm_num [biasedThermometers]) (by norm_num [biasedThermometers])

/-- The second observer additionally has the calibration-reference reading. -/
def biasReferencedRecords : RecordAccessContext (Real × Real) Bool (Real × Real) Real where
  admissible := biasedThermometers.admissible
  recordAt := fun observer configuration =>
    if observer then (configuration.1 + configuration.2, configuration.2)
      else (configuration.1 + configuration.2, 0)
  valueAt := Prod.fst

theorem reference_records_are_finer : biasReferencedRecords.RecordsRefineAt true false := by
  intro first second _ _ equal
  change (first.1 + first.2, first.2) = (second.1 + second.2, second.2) at equal
  change (first.1 + first.2, (0 : Real)) = (second.1 + second.2, 0)
  have firstComponents := congrArg (fun reading : Real × Real => reading.1) equal
  exact Prod.ext firstComponents rfl

theorem the_library_determines_temperature_with_the_reference
    (actual : Real × Real) (realized : biasReferencedRecords.admissible actual) :
    biasReferencedRecords.RecordDeterminesValueAt true
      (biasReferencedRecords.recordAt true actual) actual.1 := by
  exact biasReferencedRecords.calibrated_decoder_determines_record_value true
    (fun reading => reading.1 - reading.2)
    (fun configuration _ => by dsimp [biasReferencedRecords]; ring) actual realized

def displayedValueContext : RecordAccessContext (Real × Real) Bool (Real × Real) Real :=
  { biasReferencedRecords with valueAt := fun configuration => configuration.1 + configuration.2 }

theorem coarse_records_determine_the_displayed_value :
    displayedValueContext.RecordDeterminesValueAt false (300, 0) 300 := by
  have result := displayedValueContext.calibrated_decoder_determines_record_value false Prod.fst
    (fun _ _ => rfl) (300, 0) (by norm_num [displayedValueContext, biasReferencedRecords, biasedThermometers])
  simpa [displayedValueContext, biasReferencedRecords] using result

theorem the_library_preserves_a_display_fact_under_refined_access :
    displayedValueContext.RecordDeterminesValueAt true (300, 0) 300 := by
  have result := displayedValueContext.finer_records_preserve_determined_values true false
    reference_records_are_finer (300, 0)
    (by norm_num [displayedValueContext, biasReferencedRecords, biasedThermometers]) 300
    (by simpa [displayedValueContext, biasReferencedRecords] using
      coarse_records_determine_the_displayed_value)
  simpa [displayedValueContext, biasReferencedRecords] using result

theorem the_library_rejects_two_temperatures_for_the_same_reference_record
    (value : Real) (claimed : biasReferencedRecords.RecordDeterminesValueAt true (300, 0) value) :
    value = 300 := by
  have physical := the_library_determines_temperature_with_the_reference (300, 0)
    (by norm_num [biasReferencedRecords, biasedThermometers])
  exact biasReferencedRecords.determined_record_value_is_unique true (300, 0) value 300 claimed
    (by simpa [biasReferencedRecords] using physical)

theorem an_unrealizable_record_does_not_determine_temperature (value : Real) :
    ¬biasReferencedRecords.RecordDeterminesValueAt false (-10, 0) value := by
  rintro ⟨⟨configuration, admissible, reading⟩, _⟩
  have nonnegative : 0 ≤ configuration.1 := admissible.1
  have biasBound : |configuration.2| ≤ 1 := admissible.2
  have readout := congrArg Prod.fst reading
  change configuration.1 + configuration.2 = -10 at readout
  have lower := (abs_le.mp biasBound).1
  linarith

namespace ExactTemperatureInformation

/-- Every point in the interval has an actual compatible bias. This is an
exact description of the model's information, not a confidence interval. -/
theorem compatible_temperature_iff_exact_interval (reading temperature : Real) :
    (∃ configuration, biasedThermometers.RecordFiberAt false reading configuration ∧
      biasedThermometers.valueAt configuration = temperature) ↔
      max 0 (reading - 1) ≤ temperature ∧ temperature ≤ reading + 1 := by
  constructor
  · rintro ⟨configuration, ⟨admitted, same⟩, value⟩
    change 0 ≤ configuration.1 ∧ |configuration.2| ≤ 1 at admitted
    change configuration.1 + configuration.2 = reading at same
    change configuration.1 = temperature at value
    rcases abs_le.mp admitted.2 with ⟨lower, upper⟩
    refine ⟨max_le ?_ ?_, ?_⟩ <;> linarith [admitted.1]
  · rintro ⟨lower, upper⟩
    have nonnegative := (max_le_iff.mp lower).1
    have lower' := (max_le_iff.mp lower).2
    refine ⟨(temperature, reading - temperature), ⟨⟨nonnegative, ?_⟩, ?_⟩, rfl⟩
    · change |reading - temperature| ≤ 1
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · change temperature + (reading - temperature) = reading
      ring

/-- The record must be realizable, and the claimed property must hold on
the whole interval. Physical nonnegativity clips its lower endpoint. -/
theorem record_constraint_iff_exact_interval (reading : Real) (property : Real → Prop) :
    biasedThermometers.RecordConstrainsValueAt false reading property ↔
      -1 ≤ reading ∧ ∀ temperature : Real,
        max 0 (reading - 1) ≤ temperature → temperature ≤ reading + 1 →
          property temperature := by
  constructor
  · intro constrained
    obtain ⟨actual, compatible⟩ := constrained.1
    have interval := (compatible_temperature_iff_exact_interval reading actual.1).mp
      ⟨actual, compatible, rfl⟩
    refine ⟨by linarith [(max_le_iff.mp interval.1).1], ?_⟩
    intro temperature lower upper
    obtain ⟨configuration, same, value⟩ :=
      (compatible_temperature_iff_exact_interval reading temperature).mpr ⟨lower, upper⟩
    rw [← value]
    exact biasedThermometers.record_constraint_holds_on_compatible_configuration
      false reading property constrained configuration same
  · rintro ⟨realizable, holds⟩
    have upperIn : max 0 (reading - 1) ≤ reading + 1 :=
      max_le (by linarith) (by linarith)
    obtain ⟨actual, same, _⟩ :=
      (compatible_temperature_iff_exact_interval reading (reading + 1)).mpr ⟨upperIn, le_rfl⟩
    refine ⟨⟨actual, same⟩, ?_⟩
    intro configuration compatible
    have interval := (compatible_temperature_iff_exact_interval reading configuration.1).mp
      ⟨configuration, compatible, rfl⟩
    exact holds _ interval.1 interval.2

/-- In this closed model domain only the lowest possible reading has a
singleton fiber of temperatures. This is not a claim that absolute zero can
be prepared or experimentally certified. -/
theorem exact_temperature_iff_lowest_possible_reading (reading value : Real) :
    biasedThermometers.RecordDeterminesValueAt false reading value ↔
      reading = -1 ∧ value = 0 := by
  rw [biasedThermometers.record_determination_iff_equality_constraint,
    record_constraint_iff_exact_interval]
  constructor
  · rintro ⟨realizable, determines⟩
    have lower := determines (max 0 (reading - 1)) le_rfl
      (max_le (by linarith) (by linarith))
    have upper := determines (reading + 1) (max_le (by linarith) (by linarith)) le_rfl
    rcases le_total (reading - 1) 0 with nonpositive | nonnegative
    · rw [max_eq_left nonpositive] at lower
      exact ⟨by linarith, lower.symm⟩
    · rw [max_eq_right nonnegative] at lower
      exfalso
      linarith
  · rintro ⟨rfl, rfl⟩
    norm_num
    intro temperature lower upper
    exact le_antisymm upper lower

/-- Uniform error is fixed by the two attainable endpoints, including the
clipped interval near zero. An impossible record cannot certify any bound. -/
theorem uniform_error_iff_both_exact_endpoints (reading estimate error : Real) :
    biasedThermometers.RecordConstrainsValueAt false reading
        (fun temperature => |temperature - estimate| ≤ error) ↔
      -1 ≤ reading ∧ |max 0 (reading - 1) - estimate| ≤ error ∧
        |reading + 1 - estimate| ≤ error := by
  rw [record_constraint_iff_exact_interval]
  constructor
  · rintro ⟨realizable, bounded⟩
    have endpoints : max 0 (reading - 1) ≤ reading + 1 :=
      max_le (by linarith) (by linarith)
    exact ⟨realizable, bounded _ le_rfl endpoints, bounded _ endpoints le_rfl⟩
  · rintro ⟨realizable, lowerError, upperError⟩
    refine ⟨realizable, ?_⟩
    intro temperature lower upper
    have left := (abs_le.mp lowerError).1
    have right := (abs_le.mp upperError).2
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- For readings at least one unit above zero the exact interval is not
clipped. The worst-case absolute error of any estimate is its displacement
from the display plus one, with no assumed distribution of the bias. -/
theorem uniform_absolute_error_iff_displacement_plus_bias
    (reading estimate error : Real) (awayFromBoundary : 1 ≤ reading) :
    biasedThermometers.RecordConstrainsValueAt false reading
        (fun temperature => |temperature - estimate| ≤ error) ↔
      |estimate - reading| + 1 ≤ error := by
  rw [uniform_error_iff_both_exact_endpoints, max_eq_right (by linarith : 0 ≤ reading - 1)]
  constructor
  · rintro ⟨_, lowerError, upperError⟩
    have lower := abs_le.mp lowerError
    have upper := abs_le.mp upperError
    have displacement : |estimate - reading| ≤ error - 1 :=
      abs_le.mpr ⟨by linarith [upper.2], by linarith [lower.1]⟩
    linarith
  · intro bounded
    have displacement := abs_le.mp (le_refl |estimate - reading|)
    refine ⟨by linarith, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
      linarith [displacement.1, displacement.2]

theorem the_display_is_the_only_estimate_with_unit_worst_case_error
    (reading estimate : Real) (awayFromBoundary : 1 ≤ reading) :
    biasedThermometers.RecordConstrainsValueAt false reading
        (fun temperature => |temperature - estimate| ≤ 1) ↔ estimate = reading := by
  rw [uniform_absolute_error_iff_displacement_plus_bias reading estimate 1 awayFromBoundary]
  constructor
  · intro bound
    have zero : |estimate - reading| = 0 := le_antisymm (by linarith) (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp zero)
  · rintro rfl
    norm_num

theorem no_estimate_has_a_uniform_error_below_the_bias_bound
    (reading error : Real) (awayFromBoundary : 1 ≤ reading) (tooSmall : error < 1) :
    ¬∃ estimate, biasedThermometers.RecordConstrainsValueAt false reading
      (fun temperature => |temperature - estimate| ≤ error) := by
  rintro ⟨estimate, constrained⟩
  have bound := (uniform_absolute_error_iff_displacement_plus_bias
    reading estimate error awayFromBoundary).mp constrained
  linarith [abs_nonneg (estimate - reading)]

end ExactTemperatureInformation

namespace IntervalConstraints

theorem a_biased_record_constrains_an_interval :
    biasedThermometers.RecordConstrainsValueAt false 300
      (fun temperature => 299 <= temperature ∧ temperature <= 301) := by
  rw [ExactTemperatureInformation.record_constraint_iff_exact_interval]
  norm_num
  intro temperature _ lower upper
  exact ⟨lower, upper⟩

theorem the_library_recovers_positive_temperature_without_exact_identification :
    biasedThermometers.RecordConstrainsValueAt false 300 (fun temperature => 0 < temperature) ∧
      ¬∃ value, biasedThermometers.RecordDeterminesValueAt false 300 value := by
  refine ⟨?_, the_library_rejects_temperature_determination_from_common_bias_agreement.2⟩
  apply biasedThermometers.record_constraint_mono false 300
    (fun temperature => 299 <= temperature ∧ temperature <= 301) _
    a_biased_record_constrains_an_interval
  intro temperature bounded
  linarith [bounded.1]

theorem the_library_recombines_lower_and_upper_temperature_constraints :
    biasedThermometers.RecordConstrainsValueAt false 300
      (fun temperature => 299 <= temperature ∧ temperature <= 301) := by
  exact biasedThermometers.record_constraints_combine false 300 _ _
    (biasedThermometers.record_constraint_mono false 300 _ _
      a_biased_record_constrains_an_interval (fun _ bounded => bounded.1))
    (biasedThermometers.record_constraint_mono false 300 _ _
      a_biased_record_constrains_an_interval (fun _ bounded => bounded.2))

theorem the_library_applies_interval_only_to_a_compatible_configuration
    (configuration : Real × Real)
    (compatible : biasedThermometers.RecordFiberAt false 300 configuration) :
    299 <= configuration.1 ∧ configuration.1 <= 301 :=
  biasedThermometers.record_constraint_holds_on_compatible_configuration false 300 _
    a_biased_record_constrains_an_interval configuration compatible

theorem admissibility_without_the_selected_record_does_not_supply_its_interval :
    biasedThermometers.admissible (1000, 0) ∧
      ¬biasedThermometers.RecordFiberAt false 300 (1000, 0) ∧
      ¬((299 : Real) <= 1000 ∧ (1000 : Real) <= 301) := by
  norm_num [biasedThermometers, RecordAccessContext.RecordFiberAt]

theorem an_unrealizable_record_does_not_even_constrain_a_true_property :
    ¬biasedThermometers.RecordConstrainsValueAt false (-10) (fun _ => True) := by
  rintro ⟨⟨configuration, admissible, reading⟩, _⟩
  have nonnegative : 0 <= configuration.1 := admissible.1
  have biasBound : abs configuration.2 <= 1 := admissible.2
  change configuration.1 + configuration.2 = -10 at reading
  have lower := (abs_le.mp biasBound).1
  linarith

theorem coarse_reference_records_retain_the_same_interval :
    biasReferencedRecords.RecordConstrainsValueAt false (300, 0)
      (fun temperature => 299 <= temperature ∧ temperature <= 301) := by
  refine ⟨⟨(300, 0), ?_, ?_⟩, ?_⟩
  · norm_num [biasReferencedRecords, biasedThermometers]
  · norm_num [biasReferencedRecords]
  · intro configuration compatible
    exact a_biased_record_constrains_an_interval.2 configuration
      ⟨compatible.1, congrArg Prod.fst compatible.2⟩

theorem the_library_preserves_interval_after_reference_access :
    biasReferencedRecords.RecordConstrainsValueAt true (300, 0)
      (fun temperature => 299 <= temperature ∧ temperature <= 301) := by
  have constrained := biasReferencedRecords.finer_records_preserve_value_constraints true false
    reference_records_are_finer (300, 0)
    (by norm_num [biasReferencedRecords, biasedThermometers]) _
    (by simpa [biasReferencedRecords] using coarse_reference_records_retain_the_same_interval)
  simpa [biasReferencedRecords] using constrained

theorem the_library_derives_an_interval_from_a_calibrated_value :
    biasReferencedRecords.RecordConstrainsValueAt true (300, 0)
      (fun temperature => 299 <= temperature ∧ temperature <= 301) := by
  have determined := the_library_determines_temperature_with_the_reference (300, 0)
    (by norm_num [biasReferencedRecords, biasedThermometers])
  exact biasReferencedRecords.determined_record_constrains_every_property_of_its_value
    true (300, 0) 300 (by simpa [biasReferencedRecords] using determined) _ (by norm_num)

theorem the_library_identifies_exact_temperature_as_an_equality_constraint :
    biasReferencedRecords.RecordConstrainsValueAt true (300, 0)
      (fun temperature => temperature = 300) := by
  apply (biasReferencedRecords.record_determination_iff_equality_constraint true (300, 0) 300).mp
  simpa [biasReferencedRecords] using the_library_determines_temperature_with_the_reference
    (300, 0) (by norm_num [biasReferencedRecords, biasedThermometers])

end IntervalConstraints

namespace EstimateAssignment

open PhysicsLogic.Philosophy.MathematicsAndNature
open PhysicsLogic.Philosophy.OperationalValue

/-- A thermometer displays temperature plus bounded bias. The represented
candidate is its display; the physical quantity is the actual temperature. -/
def quantityRepresentation :
    QuantityRepresentationContext Bool (Real × Real) Real Bool Bool Real Real Unit where
  physicallyHasValueAt := fun quantity actual system value _ =>
    quantity = true ∧ system = true ∧ value = actual.1
  mathematicalStateAdmissibleAt := fun reading _ => 0 <= reading
  mathematicalQuantityAdmissibleAt := fun functional _ => functional = true
  representsStateAt := fun reading actual system _ =>
    system = true ∧ biasedThermometers.RecordFiberAt false reading actual
  representsQuantityAt := fun functional quantity system _ =>
    functional = true ∧ quantity = true ∧ system = true
  assignsValueAt := fun functional reading value _ => functional = true ∧ value = reading
  representsValueAt := fun candidate value _ _ _ => candidate = value

def measurement :
    OperationalValueContext Bool (Real × Real) Real Bool Bool Real Real Bool Bool Unit Unit where
  quantityRepresentation := quantityRepresentation
  measurementAccess :=
    { procedureMeasures := fun procedure quantity system _ =>
        procedure = true ∧ quantity = true ∧ system = true
      apparatusImplements := fun apparatus procedure _ => apparatus = true ∧ procedure = true
      accessibleTo := fun _ apparatus _ => apparatus = true }
  measurementPerformance :=
    { procedureMeasures := fun procedure quantity system _ =>
        procedure = true ∧ quantity = true ∧ system = true
      procedurePerformedBy := fun _ procedure system _ => procedure = true ∧ system = true }
  procedureRecordsMathematicalStateAt := fun procedure reading system _ =>
    procedure = true ∧ system = true ∧ reading = 300

theorem the_actual_biased_reading_is_a_recorded_estimate :
    measurement.RecordedMeasurementAssignmentAt () 300 (299, 1) true true 300 300 true () := by
  refine ⟨true, true, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [measurement, quantityRepresentation,
      QuantityRepresentationContext.AssignedRepresentedValueAt,
      QuantityRepresentationContext.RepresentationalSetupAt,
      RecordAccessContext.RecordFiberAt, biasedThermometers]

theorem the_library_does_not_identify_the_recorded_center_with_physical_temperature :
    measurement.RecordedMeasurementAssignmentAt () 300 (299, 1) true true 300 300 true () ∧
      measurement.quantityRepresentation.physicallyHasValueAt true (299, 1) true 299 () ∧
      ¬measurement.OperationallyEstablishedValueAt () 300 (299, 1) true true 300 300 true () := by
  refine ⟨the_actual_biased_reading_is_a_recorded_estimate, ?_, ?_⟩
  · norm_num [measurement, quantityRepresentation]
  · intro established
    have represented := operational_value_contains_established_representation
      measurement () 300 (299, 1) true true 300 300 true () established
    have physical := represented.2
    norm_num [measurement, quantityRepresentation] at physical

end EstimateAssignment

namespace ReferenceCorrection

open PhysicsLogic.Philosophy.MathematicsAndNature

/-- A diagnostic representation of temperature by a decoded record. The
physical state is (temperature, bias); the record contains the bias only for
the reference observer. These are exact model relations, not a claim that an
experimental calibration has established them. -/
def representation (reference : Bool) (decode : Real × Real → Real) :
    QuantityRepresentationContext Unit (Real × Real) (Real × Real)
      Unit Unit Real Real Unit where
  physicallyHasValueAt := fun _ actual _ value _ => value = actual.1
  mathematicalStateAdmissibleAt := fun reading _ =>
    ∃ actual, biasReferencedRecords.RecordFiberAt reference reading actual
  mathematicalQuantityAdmissibleAt := fun _ _ => True
  representsStateAt := fun reading actual _ _ =>
    biasReferencedRecords.RecordFiberAt reference reading actual
  representsQuantityAt := fun _ _ _ _ => True
  assignsValueAt := fun _ reading value _ => value = decode reading
  representsValueAt := fun candidate value _ _ _ => candidate = value

/-- Unfolding all representation choices leaves precisely the decoder's
correctness on every admitted temperature/bias pair, not merely at one
calibration point. Nonemptiness follows from the admitted state (300, 0). -/
theorem representation_faithful_iff_decoder_correct
    (reference : Bool) (decode : Real × Real → Real) :
    (representation reference decode).FaithfullyRepresentsAt () () () () ↔
      ∀ temperature bias : Real, 0 ≤ temperature → |bias| ≤ 1 →
        decode (temperature + bias, if reference then bias else 0) = temperature := by
  rw [faithful_representation_iff_nonempty_sound_assignments]
  constructor
  · intro faithful temperature bias nonnegative bounded
    have fiber : biasReferencedRecords.RecordFiberAt reference
        (temperature + bias, if reference then bias else 0) (temperature, bias) := by
      exact ⟨⟨nonnegative, bounded⟩, by cases reference <;> rfl⟩
    exact faithful.2 _ _ _ _ ⟨(temperature, bias), fiber⟩
      True.intro fiber True.intro rfl rfl
  · intro correct
    have fiber : biasReferencedRecords.RecordFiberAt reference (300, 0) (300, 0) := by
      constructor
      · norm_num [biasReferencedRecords, biasedThermometers]
      · cases reference <;> norm_num [biasReferencedRecords]
    refine ⟨⟨(300, 0), (300, 0), decode (300, 0), decode (300, 0),
      ⟨(300, 0), fiber⟩, True.intro, fiber, True.intro, rfl, rfl⟩, ?_⟩
    intro reading actual candidate value _ _ compatible _ assignment valueRepresentation
    have readingEq :
        (actual.1 + actual.2, if reference then actual.2 else 0) = reading := by
      cases reference <;> simpa [biasReferencedRecords] using compatible.2
    change candidate = decode reading at assignment
    change candidate = value at valueRepresentation
    change value = actual.1
    rw [← valueRepresentation, assignment, ← readingEq]
    exact correct actual.1 actual.2 compatible.1.1 compatible.1.2

theorem exact_reference_subtraction_is_faithful_iff_reference_is_available
    (reference : Bool) :
    (representation reference (fun reading => reading.1 - reading.2)).FaithfullyRepresentsAt
      () () () () ↔ reference = true := by
  rw [representation_faithful_iff_decoder_correct]
  cases reference
  · constructor
    · intro correct
      have impossible := correct 299 1 (by norm_num) (by norm_num)
      norm_num at impossible
    · intro impossible
      cases impossible
  · simp

/-- A correct zero-bias reading does not certify the whole representation:
the same admitted instrument can also report 300 at temperature 299. -/
theorem one_correct_assignment_does_not_establish_sound_representation :
    EstimateAssignment.quantityRepresentation.EstablishedRepresentedValueAt
      300 (300, 0) true true 300 300 true () ∧
      ¬EstimateAssignment.quantityRepresentation.FaithfullyRepresentsAt true true true () := by
  constructor
  · norm_num [EstimateAssignment.quantityRepresentation,
      QuantityRepresentationContext.EstablishedRepresentedValueAt,
      QuantityRepresentationContext.AssignedRepresentedValueAt,
      QuantityRepresentationContext.RepresentationalSetupAt,
      RecordAccessContext.RecordFiberAt, biasedThermometers]
  · apply unfaithful_representation_refutes_faithfulness
    refine ⟨300, (299, 1), 300, 300, ?_, ?_⟩ <;>
      norm_num [EstimateAssignment.quantityRepresentation,
        QuantityRepresentationContext.AssignedRepresentedValueAt,
        QuantityRepresentationContext.RepresentationalSetupAt,
        RecordAccessContext.RecordFiberAt, biasedThermometers]

/-- Restrict only the represented states to the zero-bias calibration point.
The physical value relation remains unchanged. -/
def calibrationOnly :=
  { EstimateAssignment.quantityRepresentation with
    representsStateAt := fun reading actual system _ =>
      system = true ∧ reading = 300 ∧ actual = (300, 0) }

theorem faithful_partial_representation_does_not_cover_other_admitted_states :
    calibrationOnly.FaithfullyRepresentsAt true true true () ∧
      biasedThermometers.admissible (299, 1) ∧
      ¬∃ reading, calibrationOnly.representsStateAt reading (299, 1) true () := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · refine ⟨300, (300, 0), 300, 300, ?_⟩
    norm_num [calibrationOnly, EstimateAssignment.quantityRepresentation,
      QuantityRepresentationContext.AssignedRepresentedValueAt,
      QuantityRepresentationContext.RepresentationalSetupAt]
  · rintro reading actual candidate value ⟨setup, assignment, valueRepresentation⟩
    have actualEq : actual = (300, 0) := setup.2.2.1.2.2
    have readingEq : reading = 300 := setup.2.2.1.2.1
    have candidateEq : candidate = reading := assignment.2
    change candidate = value at valueRepresentation
    change true = true ∧ true = true ∧ value = actual.1
    rw [← valueRepresentation, candidateEq, readingEq, actualEq]
    exact ⟨rfl, rfl, rfl⟩
  · norm_num [biasedThermometers]
  · norm_num [calibrationOnly]

/-- The diagnostic knows the actual zero-bias state. Correctness of that one
recorded value is not universal calibration or an inference from the record
alone; the same displayed value is also compatible with (299, 1). -/
theorem one_correct_recorded_value_does_not_certify_global_soundness :
    EstimateAssignment.measurement.OperationallyEstablishedValueAt
      () 300 (300, 0) true true 300 300 true () ∧
      ¬EstimateAssignment.quantityRepresentation.FaithfullyRepresentsAt true true true () := by
  constructor
  · constructor
    · refine ⟨true, true, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        norm_num [EstimateAssignment.measurement, EstimateAssignment.quantityRepresentation,
          QuantityRepresentationContext.AssignedRepresentedValueAt,
          QuantityRepresentationContext.RepresentationalSetupAt,
          RecordAccessContext.RecordFiberAt, biasedThermometers]
    · norm_num [EstimateAssignment.measurement, EstimateAssignment.quantityRepresentation]
  · intro faithful
    have assigned :=
      PhysicsLogic.Philosophy.OperationalValue.recorded_measurement_contains_assigned_representation
        EstimateAssignment.measurement () 300 (299, 1) true true 300 300 true ()
          EstimateAssignment.the_actual_biased_reading_is_a_recorded_estimate
    have physical := faithful.2 300 (299, 1) 300 300 assigned
    norm_num [EstimateAssignment.quantityRepresentation] at physical

end ReferenceCorrection

namespace RecordRefinement

/-- Dropping the reference channel recovers the old display, while a common
display cannot distinguish two different admitted biases. -/
theorem reference_access_recovers_coarse_readout_but_not_conversely :
    (∀ configuration : Real × Real,
      (fun reading : Real × Real => (reading.1, (0 : Real)))
        (biasReferencedRecords.recordAt true configuration) =
          biasReferencedRecords.recordAt false configuration) ∧
    biasReferencedRecords.RecordsRefineAt true false ∧
    ¬biasReferencedRecords.RecordsRefineAt false true := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · apply (biasReferencedRecords.records_refine_iff_coarse_record_decoder true false).mpr
    exact ⟨fun reading => (reading.1, 0), fun _ _ => rfl⟩
  · intro refines
    have equal := refines (300, 0) (299, 1)
      (by norm_num [biasReferencedRecords, biasedThermometers])
      (by norm_num [biasReferencedRecords, biasedThermometers])
      (by norm_num [biasReferencedRecords])
    norm_num [biasReferencedRecords] at equal

/-- All propositions about the displayed sum survive either record. That
does not recover the reference channel or equate the records' information. -/
theorem identical_value_inferences_do_not_make_records_equivalent :
    (∀ actual : Real × Real, displayedValueContext.admissible actual →
      ∀ property : Real → Prop,
        displayedValueContext.RecordConstrainsValueAt false
            (displayedValueContext.recordAt false actual) property ↔
          displayedValueContext.RecordConstrainsValueAt true
            (displayedValueContext.recordAt true actual) property) ∧
    ¬displayedValueContext.RecordsRefineAt false true := by
  constructor
  · intro actual admitted property
    have determines (observer : Bool) :
        displayedValueContext.RecordDeterminesValueAt observer
          (displayedValueContext.recordAt observer actual) (actual.1 + actual.2) :=
      displayedValueContext.calibrated_decoder_determines_record_value observer Prod.fst
        (fun configuration _ => by cases observer <;> rfl) actual admitted
    constructor
    · intro constrained
      exact displayedValueContext.determined_record_constrains_every_property_of_its_value
        true _ _ (determines true) property (constrained.2 actual ⟨admitted, rfl⟩)
    · intro constrained
      exact displayedValueContext.determined_record_constrains_every_property_of_its_value
        false _ _ (determines false) property (constrained.2 actual ⟨admitted, rfl⟩)
  · intro refines
    have equal := refines (300, 0) (299, 1)
      (by norm_num [displayedValueContext, biasReferencedRecords, biasedThermometers])
      (by norm_num [displayedValueContext, biasReferencedRecords, biasedThermometers])
      (by norm_num [displayedValueContext, biasReferencedRecords])
    norm_num [displayedValueContext, biasReferencedRecords] at equal

/-- Inside the already specified coherent description, a pointer record
recovers the match-only record. Two supported outcomes exclude the reverse.
This is not a change of observer perspective or a collapse operation. -/
theorem pointer_access_is_strictly_finer_than_match_only_access :
    threeOutcomeProcess.toCorrelationAccessContext.RecordsRefineAt false true ∧
    ¬threeOutcomeProcess.toCorrelationAccessContext.RecordsRefineAt true false := by
  constructor
  · apply (threeOutcomeProcess.toCorrelationAccessContext.records_refine_iff_coarse_record_decoder
      false true).mpr
    refine ⟨fun _ => Sum.inl true, ?_⟩
    intro configuration admitted
    have supported : threeOutcomeProcess.measuredState configuration ≠ 0 := admitted
    rw [threeOutcomeProcess.calibration_derives_measured_coefficients
      three_outcome_calibration_and_normalization.1.2] at supported
    have matching : configuration.1 = configuration.2 := by
      by_contra different
      exact supported (by simp [diagonalState, different])
    simp [Process.toCorrelationAccessContext, matching]
  · intro refines
    have admitted (outcome : Fin 3) (supported : threeOutcomeProcess.inputAmplitude outcome ≠ 0) :
        threeOutcomeProcess.toCorrelationAccessContext.admissible (outcome, outcome) := by
      change threeOutcomeProcess.measuredState (outcome, outcome) ≠ 0
      rw [threeOutcomeProcess.calibration_derives_measured_coefficients
        three_outcome_calibration_and_normalization.1.2]
      simpa [diagonalState] using supported
    have equal := refines (0, 0) (2, 2)
      (admitted 0 two_distinct_input_amplitudes_are_nonzero.1)
      (admitted 2 two_distinct_input_amplitudes_are_nonzero.2)
      (by simp [Process.toCorrelationAccessContext])
    norm_num [Process.toCorrelationAccessContext] at equal
    exact (by decide : (0 : Fin 3) ≠ 2) equal

end RecordRefinement

namespace MomentStandards

/-- Two positive moment magnitudes measured against one unknown field
standard. The reference observer additionally reads the common scale. -/
structure Sample where
  firstMoment : Real
  secondMoment : Real
  fieldScale : Real

def record (reference : Bool) (sample : Sample) : Real × Real × Real :=
  (sample.fieldScale * sample.firstMoment, sample.fieldScale * sample.secondMoment,
    if reference then sample.fieldScale else 0)

def firstMomentContext : RecordAccessContext Sample Bool (Real × Real × Real) Real where
  admissible := fun sample =>
    0 < sample.firstMoment ∧ 0 < sample.secondMoment ∧ 0 < sample.fieldScale
  recordAt := record
  valueAt := Sample.firstMoment

def ratioContext : RecordAccessContext Sample Bool (Real × Real × Real) Real :=
  { firstMomentContext with valueAt := fun sample => sample.firstMoment / sample.secondMoment }

def selected : Sample := ⟨5, 2, 3⟩
def alternative : Sample := ⟨10, 4, 3 / 2⟩

theorem the_library_decodes_the_ratio_without_the_absolute_standard
    (sample : Sample) (physical : firstMomentContext.admissible sample) :
    ratioContext.RecordDeterminesValueAt false (record false sample)
      (sample.firstMoment / sample.secondMoment) := by
  apply ratioContext.calibrated_decoder_determines_record_value false
    (fun reading => reading.1 / reading.2.1) _ sample physical
  intro actual valid
  change (actual.fieldScale * actual.firstMoment) / (actual.fieldScale * actual.secondMoment) =
    actual.firstMoment / actual.secondMoment
  field_simp [ne_of_gt valid.2.1, ne_of_gt valid.2.2]

theorem the_library_rejects_absolute_moment_identification_from_the_same_records :
    record false selected = (15, 6, 0) ∧
      ¬∃ value, firstMomentContext.RecordDeterminesValueAt false (record false selected) value := by
  refine ⟨by norm_num [record, selected], ?_⟩
  exact firstMomentContext.ambiguous_record_does_not_determine_a_value false selected alternative
    (by norm_num [firstMomentContext, selected])
    (by norm_num [firstMomentContext, alternative])
    (by
      apply Prod.ext
      · change (3 : Real) * 5 = (3 / 2) * 10
        ring
      · apply Prod.ext
        · change (3 : Real) * 2 = (3 / 2) * 4
          ring
        · rfl)
    (by norm_num [firstMomentContext, selected, alternative])

theorem the_library_decodes_an_absolute_moment_when_the_standard_is_available
    (sample : Sample) (physical : firstMomentContext.admissible sample) :
    firstMomentContext.RecordDeterminesValueAt true (record true sample) sample.firstMoment := by
  apply firstMomentContext.calibrated_decoder_determines_record_value true
    (fun reading => reading.1 / reading.2.2) _ sample physical
  intro actual valid
  change actual.fieldScale * actual.firstMoment / actual.fieldScale = actual.firstMoment
  field_simp [ne_of_gt valid.2.2]

end MomentStandards

namespace WeakLineIntensity

/-- Bounded additive readout error in fixed detector units. This is a
diagnostic model, not a statistical noise law or a fit to Ramsey's data. -/
structure Configuration where
  linePresent : Bool
  readoutError : Real

def context (incidentIntensity : Real) : RecordAccessContext Configuration Unit Real Bool where
  admissible := fun configuration => |configuration.readoutError| ≤ 1 / 16
  recordAt := fun _ configuration =>
    (if configuration.linePresent then incidentIntensity / 16 else 0) + configuration.readoutError
  valueAt := Configuration.linePresent

def present : Configuration := ⟨true, -1 / 32⟩
def absent : Configuration := ⟨false, 1 / 32⟩

theorem the_library_rejects_identification_at_insufficient_beam_intensity :
    (context 1).recordAt () present = 1 / 32 ∧
      ¬∃ value, (context 1).RecordDeterminesValueAt () ((context 1).recordAt () present) value := by
  refine ⟨by norm_num [context, present], ?_⟩
  exact (context 1).ambiguous_record_does_not_determine_a_value () present absent
    (by norm_num [context, present]) (by norm_num [context, absent])
    (by norm_num [context, present, absent]) (by simp [context, present, absent])

def decoder (reading : Real) : Bool := decide (1 / 8 < reading)

theorem the_library_recovers_line_presence_when_beam_intensity_exceeds_the_error
    (configuration : Configuration) (realized : (context 4).admissible configuration) :
    (context 4).RecordDeterminesValueAt () ((context 4).recordAt () configuration)
      configuration.linePresent := by
  apply (context 4).calibrated_decoder_determines_record_value () decoder _ configuration realized
  intro actual valid
  have bound := abs_le.mp valid
  cases h : actual.linePresent
  · simp [decoder, context, h]
    linarith [bound.2]
  · have large : (1 / 8 : Real) < 4 / 16 + actual.readoutError := by linarith [bound.1]
    simpa only [decoder, context, h, Bool.true_eq, ↓reduceIte, decide_eq_true_eq] using large

end WeakLineIntensity

namespace TailOnlyLineWidth

set_option backward.isDefEq.respectTransparency false

/-- Independent continuous probability profiles for a completed line.
No claim is made that these piecewise-linear curves fit Ramsey's data. -/
def response (width frequency : Real) : Real := max 0 (width - |frequency|) / (2 * width)

theorem response_is_continuous_and_symmetric (width : Real) :
    Continuous (response width) ∧ ∀ frequency, response width (-frequency) = response width frequency := by
  exact ⟨by unfold response; fun_prop, by intro frequency; simp [response]⟩

def HasActualFullWidth (width : Real) : Prop :=
  0 < width ∧ response width 0 = 1 / 2 ∧ response width (width / 2) = 1 / 4 ∧
    (∀ frequency : Real, |frequency| < width / 2 -> 1 / 4 < response width frequency) ∧
    (∀ frequency : Real, 0 ≤ response width frequency ∧ response width frequency ≤ 1 / 2)

theorem positive_profile_parameter_is_its_actual_full_width (width : Real) (positive : 0 < width) :
    HasActualFullWidth width := by
  have denominator : 0 < 2 * width := by positivity
  have nonzero := ne_of_gt positive
  refine ⟨positive, ?_, ?_, ?_, ?_⟩
  · simp only [response, abs_zero, sub_zero, max_eq_right (le_of_lt positive)]
    field_simp
  · have positiveHalf : 0 < width / 2 := by positivity
    have value : width - |width / 2| = width / 2 := by rw [abs_of_pos positiveHalf]; ring
    rw [response, value, max_eq_right (le_of_lt positiveHalf)]
    field_simp
    norm_num
  · intro frequency inside
    apply (lt_div_iff₀ denominator).2
    have comparison := le_max_right (0 : Real) (width - |frequency|)
    nlinarith
  · intro frequency
    refine ⟨div_nonneg (le_max_left _ _) (le_of_lt denominator), ?_⟩
    apply (div_le_iff₀ denominator).2
    have comparison : max 0 (width - |frequency|) ≤ width :=
      max_le (le_of_lt positive) (sub_le_self _ (abs_nonneg _))
    nlinarith

def context : RecordAccessContext Real Bool Real Real where
  admissible := fun width => 1 ≤ width ∧ width ≤ 2
  recordAt := fun nearProbe width => response width (if nearProbe then 1 / 2 else 2)
  valueAt := id

theorem a_tail_record_vanishes_for_every_admissible_width (width : Real)
    (admissible : context.admissible width) : context.recordAt false width = 0 := by
  have outside : width - |(2 : Real)| ≤ 0 := by norm_num; linarith [admissible.2]
  change max 0 (width - |(2 : Real)|) / (2 * width) = 0
  rw [max_eq_left outside, zero_div]

theorem the_library_rejects_width_identification_from_tail_records :
    HasActualFullWidth 1 ∧ HasActualFullWidth 2 ∧
      ¬∃ width, context.RecordDeterminesValueAt false (context.recordAt false 1) width := by
  refine ⟨positive_profile_parameter_is_its_actual_full_width 1 (by norm_num),
    positive_profile_parameter_is_its_actual_full_width 2 (by norm_num), ?_⟩
  apply context.ambiguous_record_does_not_determine_a_value false 1 2
    (by norm_num [context]) (by norm_num [context])
  · rw [a_tail_record_vanishes_for_every_admissible_width 1 (by norm_num [context]),
      a_tail_record_vanishes_for_every_admissible_width 2 (by norm_num [context])]
  · norm_num [context]

def decoder (reading : Real) : Real := 1 / (2 - 4 * reading)

theorem the_library_determines_width_with_a_calibrated_inner_probe
    (width : Real) (admissible : context.admissible width) :
    context.RecordDeterminesValueAt true (context.recordAt true width) width := by
  apply context.calibrated_decoder_determines_record_value true decoder _ width admissible
  intro actual valid
  have positive : 0 < actual := by linarith [valid.1]
  have inner : 0 ≤ actual - |(1 / 2 : Real)| := by norm_num; linarith [valid.1]
  have denominator : 2 - 4 * ((actual - 1 / 2) / (2 * actual)) = 1 / actual := by
    field_simp [ne_of_gt positive]
    ring
  simp only [context, ↓reduceIte, response, max_eq_right inner, decoder, id_eq]
  norm_num only [abs_of_pos (by norm_num : (0 : Real) < 1 / 2)]
  rw [denominator, one_div_one_div]

end TailOnlyLineWidth

namespace ReversalCalibration

set_option backward.isDefEq.respectTransparency false

open PhysicsLogic.Philosophy.Measurement

noncomputable section

/-!
An independent specialization of the local mean-response inference in
Pound-Rebka 1960, pp. 338-341, and its temperature companion, pp. 274-275.
Shifts use chosen 10^-15 units. The response is explicitly affine and shares
one intrinsic offset and gain. Temperature slope -2 and Doppler input 4 are
constructed test values, not new estimates of the historical experiment.
Exact identification below concerns this mean-response model, not noisy
individual counts or an RMS-to-confidence conversion.
-/

structure MeanResponseState where
  gravity : Real
  intrinsicOffset : Real
  gain : Real
  calibrationCenter : Real
  upwardTemperature : Real
  downwardTemperature : Real

structure Readout where
  upwardContrast : Real
  downwardContrast : Real
  calibrationPositive : Real
  calibrationNegative : Real
  upwardTemperature : Real
  downwardTemperature : Real

def temperatureSlope : Real := -2
def calibrationShift : Real := 4

def records (thermometerAvailable : Bool) (state : MeanResponseState) : Readout where
  upwardContrast := state.gain * (state.intrinsicOffset + state.gravity + temperatureSlope * state.upwardTemperature)
  downwardContrast := state.gain * (state.intrinsicOffset - state.gravity + temperatureSlope * state.downwardTemperature)
  calibrationPositive := state.gain * (state.calibrationCenter + calibrationShift)
  calibrationNegative := state.gain * (state.calibrationCenter - calibrationShift)
  upwardTemperature := if thermometerAvailable then state.upwardTemperature else 0
  downwardTemperature := if thermometerAvailable then state.downwardTemperature else 0

def ValidAt (state : MeanResponseState) : Prop :=
  0 < state.gain ∧ 0 < 300 + state.upwardTemperature ∧ 0 < 300 + state.downwardTemperature

def inferredGain (readout : Readout) : Real :=
  (readout.calibrationPositive - readout.calibrationNegative) / (2 * calibrationShift)

def gravityDecoder (readout : Readout) : Real :=
  ((readout.upwardContrast / inferredGain readout - temperatureSlope * readout.upwardTemperature) -
    (readout.downwardContrast / inferredGain readout - temperatureSlope * readout.downwardTemperature)) / 2

def measurementContext : RecordAccessContext MeanResponseState Bool Readout Real where
  admissible := ValidAt
  recordAt := records
  valueAt := MeanResponseState.gravity

theorem opposite_reference_velocities_calibrate_the_same_mean_response_gain
    (state : MeanResponseState) (thermometerAvailable : Bool) :
    inferredGain (records thermometerAvailable state) = state.gain := by
  dsimp [inferredGain, records, calibrationShift]
  ring

theorem doppler_calibration_and_thermal_subtraction_decode_the_gravity_parameter
    (state : MeanResponseState) (valid : ValidAt state) :
    gravityDecoder (records true state) = state.gravity := by
  unfold gravityDecoder
  rw [opposite_reference_velocities_calibrate_the_same_mean_response_gain]
  dsimp [records]
  field_simp [valid.1.ne']
  ring

theorem the_public_measurement_api_certifies_the_calibrated_gravity_readout
    (state : MeanResponseState) (valid : ValidAt state) :
    measurementContext.RecordDeterminesValueAt true (records true state) state.gravity :=
  measurementContext.calibrated_decoder_determines_record_value true gravityDecoder
    doppler_calibration_and_thermal_subtraction_decode_the_gravity_parameter state valid

def warmerSource : MeanResponseState := ⟨-1, -6, 5, -4, 1 / 2, -1 / 2⟩
def strongerGravity : MeanResponseState := ⟨-2, -6, 5, -4, 0, 0⟩

theorem both_independent_mean_response_models_have_physical_temperature_and_gain :
    ValidAt warmerSource ∧ ValidAt strongerGravity := by
  norm_num [ValidAt, warmerSource, strongerGravity]

theorem the_two_models_have_identical_calibration_and_signal_records_without_thermometry :
    records false warmerSource = records false strongerGravity ∧
      warmerSource.gravity ≠ strongerGravity.gravity := by
  constructor
  · norm_num [records, warmerSource, strongerGravity, temperatureSlope, calibrationShift]
  · norm_num [warmerSource, strongerGravity]

theorem the_public_measurement_api_rejects_gravity_determination_from_uncorrected_records :
    ¬∃ value, measurementContext.RecordDeterminesValueAt false (records false warmerSource) value :=
  measurementContext.ambiguous_record_does_not_determine_a_value false warmerSource strongerGravity
    both_independent_mean_response_models_have_physical_temperature_and_gain.1
    both_independent_mean_response_models_have_physical_temperature_and_gain.2
    the_two_models_have_identical_calibration_and_signal_records_without_thermometry.1
    the_two_models_have_identical_calibration_and_signal_records_without_thermometry.2

def omitTemperature (readout : Readout) : Readout :=
  { readout with upwardTemperature := 0, downwardTemperature := 0 }

theorem temperature_records_refine_the_same_count_and_calibration_records :
    measurementContext.RecordsRefineAt true false := by
  intro first second _ _ equal
  have retained := congrArg omitTemperature equal
  simpa [measurementContext, records, omitTemperature] using retained

theorem the_independent_temperature_records_separate_the_two_gravity_models :
    records true warmerSource ≠ records true strongerGravity := by
  intro equal
  have temperatures := congrArg Readout.upwardTemperature equal
  norm_num [records, warmerSource, strongerGravity] at temperatures

theorem the_calibrated_thermal_decoder_recovers_the_constructed_gravity :
    inferredGain (records true warmerSource) = 5 ∧
      gravityDecoder (records true warmerSource) = -1 ∧
      gravityDecoder (records false warmerSource) = -2 := by
  constructor
  · exact opposite_reference_velocities_calibrate_the_same_mean_response_gain warmerSource true
  constructor
  · exact doppler_calibration_and_thermal_subtraction_decode_the_gravity_parameter warmerSource
      both_independent_mean_response_models_have_physical_temperature_and_gain.1
  · norm_num [gravityDecoder, inferredGain, records, warmerSource, temperatureSlope, calibrationShift]

theorem discarding_thermometry_changes_the_computed_gravity_without_changing_the_signal :
    inferredGain (records true warmerSource) = inferredGain (records false warmerSource) ∧
      (records true warmerSource).upwardContrast = (records false warmerSource).upwardContrast ∧
      (records true warmerSource).downwardContrast = (records false warmerSource).downwardContrast ∧
      gravityDecoder (records true warmerSource) ≠ gravityDecoder (records false warmerSource) := by
  have values := the_calibrated_thermal_decoder_recovers_the_constructed_gravity
  refine ⟨rfl, rfl, rfl, ?_⟩
  rw [values.2.1, values.2.2]
  norm_num

end


end ReversalCalibration

namespace RecordProcessing

/-!
These diagnostics process records of an unchanged physical description.
Everett 1957, p. 458 (10)-(12) and footnote 7, distinguish calibrated record
symbols for different eigenstates. Pound-Rebka's temperature companion,
1960 p. 275, requires temperature correction or control to distinguish the
gravitational shift. The models and numerical inputs remain those specified
above; re-encoding does not implement quantum dynamics or certify noisy data.
Pound-Rebka 1960, pp. 339-340, distinguishes reversal differences from common
shifts. The later diagnostics retain only a selected quantity's information,
not every original record or probability weight.
-/

theorem injective_pointer_relabeling_preserves_every_value_constraint
    (observer : Bool) (record : Bool ⊕ Fin 3) (property : Fin 3 → Prop) :
    let encode : Bool ⊕ Fin 3 → Bool ⊕ Nat := Sum.map id Fin.val
    (threeOutcomeProcess.toCorrelationAccessContext.mapRecords encode).RecordConstrainsValueAt
        observer (encode record) property ↔
      threeOutcomeProcess.toCorrelationAccessContext.RecordConstrainsValueAt observer record property := by
  dsimp only
  apply RecordAccessContext.injective_record_processing_preserves_constraints
  intro first second same
  cases first <;> cases second <;> simp_all [Sum.map, Fin.ext_iff]

theorem the_reencoded_pointer_still_identifies_the_same_outcome :
    (threeOutcomeProcess.toCorrelationAccessContext.mapRecords
      (Sum.map id Fin.val : Bool ⊕ Fin 3 → Bool ⊕ Nat)).RecordDeterminesValueAt false (Sum.inr 2) 2 :=
  (injective_pointer_relabeling_preserves_every_value_constraint false (Sum.inr 2)
    (fun candidate => candidate = 2)).mpr
      the_library_recovers_the_value_from_a_pointer_record

/-- Squaring is not globally injective; at these positive readings the other
preimage lies outside the admitted bounded-bias thermometer domain. -/
theorem squaring_a_positive_display_preserves_its_value_constraints
    (reading : Real) (aboveBoundary : 1 < reading) (property : Real → Prop) :
    (biasedThermometers.mapRecords (fun displayed : Real => displayed ^ 2)).RecordConstrainsValueAt
        false (reading ^ 2) property ↔
      biasedThermometers.RecordConstrainsValueAt false reading property := by
  apply RecordAccessContext.record_constraints_iff_of_record_fiber_reflection
  intro configuration admitted same
  have biasBound := (abs_le.mp admitted.2).1
  have nonnegative := admitted.1
  change (configuration.1 + configuration.2) ^ 2 = reading ^ 2 at same
  rcases (sq_eq_sq_iff_eq_or_eq_neg).mp same with equal | opposite
  · exact equal
  · exfalso
    linarith

theorem processing_a_record_does_not_make_an_impossible_original_reading_real :
    (biasedThermometers.mapRecords (fun _ : Real => (0 : Real))).RecordConstrainsValueAt
        false 0 (fun temperature => 0 ≤ temperature) ∧
      ¬biasedThermometers.RecordConstrainsValueAt false (-2)
        (fun temperature => 0 ≤ temperature) := by
  constructor
  · refine ⟨⟨(0, 0), ?_⟩, ?_⟩
    · norm_num [RecordAccessContext.RecordFiberAt, RecordAccessContext.mapRecords, biasedThermometers]
    · intro configuration compatible
      exact compatible.1.1
  · intro constrained
    have possible := (ExactTemperatureInformation.record_constraint_iff_exact_interval
      (-2) (fun temperature => 0 ≤ temperature)).mp constrained
    norm_num at possible

open ReversalCalibration

theorem discarding_thermometry_destroys_gravity_identification :
    measurementContext.RecordDeterminesValueAt true (records true warmerSource) (-1) ∧
      ¬∃ value, (measurementContext.mapRecords omitTemperature).RecordDeterminesValueAt
        true (omitTemperature (records true warmerSource)) value := by
  constructor
  · exact the_public_measurement_api_certifies_the_calibrated_gravity_readout warmerSource
      both_independent_mean_response_models_have_physical_temperature_and_gain.1
  · apply (measurementContext.mapRecords omitTemperature).ambiguous_record_does_not_determine_a_value
      true warmerSource strongerGravity
      both_independent_mean_response_models_have_physical_temperature_and_gain.1
      both_independent_mean_response_models_have_physical_temperature_and_gain.2
    · simpa [RecordAccessContext.mapRecords, measurementContext, omitTemperature, records] using
        the_two_models_have_identical_calibration_and_signal_records_without_thermometry.1
    · exact the_two_models_have_identical_calibration_and_signal_records_without_thermometry.2

theorem retained_gravity_constraints_were_already_supported_by_the_full_record
    (state : MeanResponseState) (valid : ValidAt state) (property : Real → Prop)
    (retained : (measurementContext.mapRecords omitTemperature).RecordConstrainsValueAt
      true (omitTemperature (records true state)) property) :
    measurementContext.RecordConstrainsValueAt true (records true state) property :=
  measurementContext.record_processing_cannot_strengthen_realized_constraints
    omitTemperature true state valid property retained

/-- This processes an existing calibrated pointer record into the question
"was the outcome 1?". It does not introduce a new measurement interaction,
collapse rule, or probability interpretation. -/
theorem merging_pointer_outcomes_preserves_the_selected_yes_no_question
    (actual : Fin 3 × Fin 3)
    (admitted : threeOutcomeProcess.toCorrelationAccessContext.admissible actual) :
    let context : RecordAccessContext (Fin 3 × Fin 3) Bool (Bool ⊕ Fin 3) Bool :=
      { admissible := threeOutcomeProcess.toCorrelationAccessContext.admissible
        recordAt := threeOutcomeProcess.toCorrelationAccessContext.recordAt
        valueAt := fun configuration => decide (configuration.1 = 1) }
    let encode : Bool ⊕ Fin 3 → Bool := Sum.elim id (fun outcome => decide (outcome = 1))
    ∀ property : Bool → Prop,
      (context.mapRecords encode).RecordConstrainsValueAt false
          (encode (context.recordAt false actual)) property ↔
        context.RecordConstrainsValueAt false (context.recordAt false actual) property := by
  dsimp only
  apply (RecordAccessContext.record_processing_preserves_all_value_constraints_iff
    ({ admissible := threeOutcomeProcess.toCorrelationAccessContext.admissible
       recordAt := threeOutcomeProcess.toCorrelationAccessContext.recordAt
       valueAt := fun configuration => decide (configuration.1 = 1) } :
      RecordAccessContext (Fin 3 × Fin 3) Bool (Bool ⊕ Fin 3) Bool)
    (Sum.elim id (fun outcome => decide (outcome = 1))) false actual admitted).mpr
  intro alternative compatible
  have matching (configuration : Fin 3 × Fin 3)
      (supported : threeOutcomeProcess.toCorrelationAccessContext.admissible configuration) :
      configuration.1 = configuration.2 := by
    change threeOutcomeProcess.measuredState configuration ≠ 0 at supported
    rw [threeOutcomeProcess.calibration_derives_measured_coefficients
      three_outcome_calibration_and_normalization.1.2] at supported
    by_contra different
    exact supported (by simp [diagonalState, different])
  refine ⟨actual, ⟨admitted, rfl⟩, ?_⟩
  change decide (actual.1 = 1) = decide (alternative.1 = 1)
  rw [matching actual admitted, matching alternative compatible.1]
  exact compatible.2.symm

theorem the_same_merged_pointer_record_does_not_identify_the_full_outcome :
    let encode : Bool ⊕ Fin 3 → Bool := Sum.elim id (fun outcome => decide (outcome = 1))
    threeOutcomeProcess.toCorrelationAccessContext.admissible (0, 0) ∧
      threeOutcomeProcess.toCorrelationAccessContext.admissible (2, 2) ∧
      ¬∃ value, (threeOutcomeProcess.toCorrelationAccessContext.mapRecords encode).RecordDeterminesValueAt
        false false value := by
  dsimp only
  have supported (outcome : Fin 3) (nonzero : threeOutcomeProcess.inputAmplitude outcome ≠ 0) :
      threeOutcomeProcess.toCorrelationAccessContext.admissible (outcome, outcome) := by
    change threeOutcomeProcess.measuredState (outcome, outcome) ≠ 0
    rw [threeOutcomeProcess.calibration_derives_measured_coefficients
      three_outcome_calibration_and_normalization.1.2]
    simpa [diagonalState] using nonzero
  have zero := supported 0 two_distinct_input_amplitudes_are_nonzero.1
  have two := supported 2 two_distinct_input_amplitudes_are_nonzero.2
  refine ⟨zero, two, ?_⟩
  exact (threeOutcomeProcess.toCorrelationAccessContext.mapRecords
    (Sum.elim id (fun outcome : Fin 3 => decide (outcome = 1)))).ambiguous_record_does_not_determine_a_value
      false (0, 0) (2, 2) zero two (by decide) (by decide)

/-- Signed signal, calibration, and thermal differences retain gravity in
this exact affine mean-response model. Their sums are not required by that
inference. This is not a statement about noisy count sufficiency. -/
theorem reversal_differences_preserve_every_gravity_value_constraint
    (state : MeanResponseState) (valid : ValidAt state) :
    let encode : Readout → Real × Real × Real := fun readout =>
      (readout.upwardContrast - readout.downwardContrast,
       readout.calibrationPositive - readout.calibrationNegative,
       readout.upwardTemperature - readout.downwardTemperature)
    ∀ property : Real → Prop,
      (measurementContext.mapRecords encode).RecordConstrainsValueAt true
          (encode (records true state)) property ↔
        measurementContext.RecordConstrainsValueAt true (records true state) property := by
  dsimp only
  let encode : Readout → Real × Real × Real := fun readout =>
    (readout.upwardContrast - readout.downwardContrast,
     readout.calibrationPositive - readout.calibrationNegative,
     readout.upwardTemperature - readout.downwardTemperature)
  let decode : Real × Real × Real → Real := fun readout =>
    (readout.1 / (readout.2.1 / (2 * calibrationShift)) - temperatureSlope * readout.2.2) / 2
  have decoded (configuration : MeanResponseState) (physical : ValidAt configuration) :
      decode (encode (records true configuration)) = configuration.gravity := by
    calc
      _ = gravityDecoder (records true configuration) := by
        dsimp [decode, encode, gravityDecoder, inferredGain]
        ring
      _ = _ := doppler_calibration_and_thermal_subtraction_decode_the_gravity_parameter configuration physical
  apply (measurementContext.record_processing_preserves_all_value_constraints_iff
    encode true state valid).mpr
  intro alternative compatible
  refine ⟨state, ⟨valid, rfl⟩, ?_⟩
  have same := congrArg decode compatible.2
  change decode (encode (records true alternative)) = decode (encode (records true state)) at same
  rw [decoded alternative compatible.1, decoded state valid] at same
  exact same.symm

theorem reversal_differences_merge_distinct_physical_records_with_the_same_gravity :
    let alternative := { warmerSource with intrinsicOffset := -5, calibrationCenter := -2 }
    let encode : Readout → Real × Real × Real := fun readout =>
      (readout.upwardContrast - readout.downwardContrast,
       readout.calibrationPositive - readout.calibrationNegative,
       readout.upwardTemperature - readout.downwardTemperature)
    ValidAt warmerSource ∧ ValidAt alternative ∧
      (measurementContext.mapRecords encode).RecordFiberAt true
        (encode (records true warmerSource)) alternative ∧
      ¬measurementContext.RecordFiberAt true (records true warmerSource) alternative ∧
      warmerSource.gravity = alternative.gravity := by
  dsimp only
  refine ⟨both_independent_mean_response_models_have_physical_temperature_and_gain.1,
    ?_, ⟨?_, ?_⟩, ?_, rfl⟩
  · norm_num [ValidAt, warmerSource]
  · norm_num [RecordAccessContext.mapRecords, measurementContext, ValidAt, warmerSource]
  · set_option backward.isDefEq.respectTransparency false in
      norm_num [RecordAccessContext.mapRecords, measurementContext, records, warmerSource, temperatureSlope, calibrationShift]
  · intro fiber
    have different := congrArg Readout.upwardContrast fiber.2
    norm_num [measurementContext, records, warmerSource, temperatureSlope] at different

end RecordProcessing

namespace FiniteRecordReduction

open PhysicsLogic.Framework.FiniteQuantumState

def threeCoordinateRecords : TwoBranchRecordState (Fin 3) where
  amplitude := ![(5 / 13 : Complex), Complex.mk 0 (12 / 13)]
  environmentRecord := ![![(1 / 3 : Complex), 2 / 3, 2 / 3], ![(2 / 3 : Complex), 1 / 3, 2 / 3]]

theorem the_independent_records_are_normalized : threeCoordinateRecords.Normalized := by
  constructor
  · norm_num [TwoBranchRecordState.weight, threeCoordinateRecords, Fin.sum_univ_two,
      Complex.normSq_apply]
    rfl
  · intro branch
    fin_cases branch <;>
      norm_num [threeCoordinateRecords, Fin.sum_univ_three, Complex.normSq_apply,
        Matrix.cons_val_two] <;> rfl

theorem both_independent_branches_have_positive_weight :
    0 < threeCoordinateRecords.weight 0 ∧ 0 < threeCoordinateRecords.weight 1 := by
  norm_num [TwoBranchRecordState.weight, threeCoordinateRecords, Complex.normSq_apply]

theorem the_independent_record_overlap_is_nonzero : threeCoordinateRecords.recordOverlap = 8 / 9 := by
  norm_num [TwoBranchRecordState.recordOverlap, threeCoordinateRecords, Fin.sum_univ_three,
    Matrix.cons_val_two, map_ofNat]

theorem the_library_realizes_the_three_coordinate_record_reduction :
    threeCoordinateRecords.NonvacuousRecordedBranchReductionAt :=
  threeCoordinateRecords.normalized_populated_records_realize_reduction
    the_independent_records_are_normalized both_independent_branches_have_positive_weight

theorem the_library_keeps_global_purity_and_actual_reduced_mixedness :
    IsPure threeCoordinateRecords.globalDensity ∧ IsDensity threeCoordinateRecords.reducedDensity ∧
      TwoBranchRecordState.purity threeCoordinateRecords.reducedDensity < 1 ∧
      ¬IsPure threeCoordinateRecords.reducedDensity := by
  refine ⟨threeCoordinateRecords.actual_global_state_is_pure the_independent_records_are_normalized, ?_⟩
  apply threeCoordinateRecords.distinguished_records_give_actual_mixedness
    the_independent_records_are_normalized both_independent_branches_have_positive_weight
  rw [the_independent_record_overlap_is_nonzero]
  norm_num

theorem the_library_retains_a_nonzero_imaginary_coherence :
    (threeCoordinateRecords.reducedDensity 0 1).im = -160 / 507 := by
  rw [threeCoordinateRecords.reduced_off_diagonal, the_independent_record_overlap_is_nonzero]
  norm_num [threeCoordinateRecords]

theorem the_library_computes_the_independent_reduced_purity :
    TwoBranchRecordState.purity threeCoordinateRecords.reducedDensity = 243449 / 257049 := by
  rw [threeCoordinateRecords.actual_reduced_purity the_independent_records_are_normalized,
    the_independent_record_overlap_is_nonzero]
  norm_num [TwoBranchRecordState.weight, threeCoordinateRecords, Complex.normSq_apply]

end FiniteRecordReduction


namespace RateSeparation

set_option backward.isDefEq.respectTransparency false
open PhysicsLogic.Framework.RateRecordInference
open PhysicsLogic.Philosophy.Symmetry

def budget : ErrorBudget := ⟨1 / 2, 1 / 2⟩
def measured : Real × Real := (31 / 5, 137 / 10)
def actual : Configuration := ⟨6, 14, 1 / 5, -3 / 10⟩

def meanRate (coefficient : Real) (direction : Bool) : Real :=
  if direction then 10 * (1 + coefficient) else 10 * (1 - coefficient)

def reflectionTest (coefficient : Real) :
    PhysicalSymmetryContext Unit Unit Bool Unit Real Unit where
  lawInvariantUnder := fun _ _ => coefficient = 0
  stateTransformsTo := fun _ initial final => final = !initial
  observableValue := fun _ direction => meanRate coefficient direction
  physicallyAdmissible := fun _ _ => |coefficient| ≤ 1
  physicalTransformation := fun _ => True

theorem the_independent_positive_rates_realize_the_measured_record :
    (records budget).RecordFiberAt () measured actual ∧
      actual.forwardMean = meanRate (2 / 5) false ∧
      actual.reflectedMean = meanRate (2 / 5) true ∧
      (reflectionTest (2 / 5)).physicallyAdmissible false () := by
  norm_num [RecordAccessContext.RecordFiberAt, records, budget, measured, actual, meanRate, reflectionTest]

theorem the_public_api_certifies_the_separated_record :
    NonvacuousRateSeparationAt budget measured :=
  a_separated_inhabited_record_excludes_equal_mean_rates budget measured
    ⟨actual, the_independent_positive_rates_realize_the_measured_record.1⟩
    (by norm_num [budget, measured])

theorem the_library_bounds_the_physical_contrast_without_exact_calibration :
    (13 / 2 : Real) ≤ actual.contrast ∧ actual.contrast ≤ 17 / 2 := by
  have bounds := a_compatible_record_bounds_the_actual_mean_contrast budget measured actual
    the_independent_positive_rates_realize_the_measured_record.1
  convert bounds using 1 <;> norm_num [measured, budget]

theorem the_public_api_rejects_angular_invariance :
    ¬(reflectionTest (2 / 5)).ObservableInvariant () () :=
  a_separated_record_refutes_the_selected_observable_invariance
    (reflectionTest (2 / 5)) id () () false true budget measured actual
    the_public_api_certifies_the_separated_record
    the_independent_positive_rates_realize_the_measured_record.1
    the_independent_positive_rates_realize_the_measured_record.2.1
    the_independent_positive_rates_realize_the_measured_record.2.2.1 rfl

theorem the_independent_zero_odd_coefficient_predicts_equal_reflected_rates
    (coefficient : Real) (invariant : (reflectionTest coefficient).lawInvariantUnder () ()) :
    (reflectionTest coefficient).ObservableInvariant () () := by
  change coefficient = 0 at invariant
  subst coefficient
  intro initial final _transforms
  cases initial <;> cases final <;> norm_num [reflectionTest, meanRate]

theorem the_record_and_the_physical_prediction_refute_law_invariance :
    (reflectionTest (2 / 5)).ExplicitlyBroken () () := by
  refine ⟨trivial, ?_⟩
  intro invariant
  exact the_public_api_rejects_angular_invariance
    (the_independent_zero_odd_coefficient_predicts_equal_reflected_rates _ invariant)

#check (the_independent_positive_rates_realize_the_measured_record :
  (records budget).RecordFiberAt () measured actual ∧
    actual.forwardMean = meanRate (2 / 5) false ∧
    actual.reflectedMean = meanRate (2 / 5) true ∧
    (reflectionTest (2 / 5)).physicallyAdmissible false ())
#check (the_library_bounds_the_physical_contrast_without_exact_calibration :
  (13 / 2 : Real) ≤ actual.contrast ∧ actual.contrast ≤ 17 / 2)
#check (the_record_and_the_physical_prediction_refute_law_invariance :
  (reflectionTest (2 / 5)).ExplicitlyBroken () ())


structure AnalyzerConfiguration where
  coefficient : Real
  forwardError : Real
  reflectedError : Real

def AnalyzerConfiguration.rates (configuration : AnalyzerConfiguration) : Configuration :=
  ⟨meanRate configuration.coefficient false, meanRate configuration.coefficient true,
    configuration.forwardError, configuration.reflectedError⟩

def analyzerRecords : RecordAccessContext AnalyzerConfiguration Unit (Real × Real) Real where
  admissible := fun configuration =>
    |configuration.coefficient| ≤ 1 ∧ (records budget).admissible configuration.rates
  recordAt := fun _ configuration => (records budget).recordAt () configuration.rates
  valueAt := AnalyzerConfiguration.coefficient

def firstAnalyzer : AnalyzerConfiguration := ⟨2 / 5, 1 / 5, -3 / 10⟩
def secondAnalyzer : AnalyzerConfiguration := ⟨9 / 25, -1 / 5, 1 / 10⟩

theorem two_independent_analyzers_realize_the_same_record :
    analyzerRecords.RecordFiberAt () measured firstAnalyzer ∧
      analyzerRecords.RecordFiberAt () measured secondAnalyzer := by
  norm_num [RecordAccessContext.RecordFiberAt, analyzerRecords, AnalyzerConfiguration.rates,
    records, budget, measured, firstAnalyzer, secondAnalyzer, meanRate]

theorem the_library_refutes_every_compatible_reflection_symmetric_model
    (configuration : AnalyzerConfiguration)
    (compatible : analyzerRecords.RecordFiberAt () measured configuration) :
    (reflectionTest configuration.coefficient).ExplicitlyBroken () () := by
  have rateRecord : (records budget).RecordFiberAt () measured configuration.rates :=
    ⟨compatible.1.2, compatible.2⟩
  have different := a_separated_record_distinguishes_the_bound_physical_rates
    id (meanRate configuration.coefficient false) (meanRate configuration.coefficient true)
    budget measured configuration.rates the_public_api_certifies_the_separated_record rateRecord rfl rfl
  refine ⟨trivial, ?_⟩
  intro invariant
  have predicted := the_independent_zero_odd_coefficient_predicts_equal_reflected_rates
    configuration.coefficient invariant
  exact different (predicted false true rfl)

theorem both_compatible_coefficients_break_reflection_symmetry :
    (reflectionTest firstAnalyzer.coefficient).ExplicitlyBroken () () ∧
      (reflectionTest secondAnalyzer.coefficient).ExplicitlyBroken () () :=
  ⟨the_library_refutes_every_compatible_reflection_symmetric_model firstAnalyzer
      two_independent_analyzers_realize_the_same_record.1,
    the_library_refutes_every_compatible_reflection_symmetric_model secondAnalyzer
      two_independent_analyzers_realize_the_same_record.2⟩

theorem excluding_symmetry_does_not_identify_the_exact_odd_coefficient :
    ¬∃ coefficient, analyzerRecords.RecordDeterminesValueAt () measured coefficient := by
  have first := two_independent_analyzers_realize_the_same_record.1
  have second := two_independent_analyzers_realize_the_same_record.2
  have ambiguity := analyzerRecords.ambiguous_record_does_not_determine_a_value
    () firstAnalyzer secondAnalyzer first.1 second.1 (first.2.trans second.2.symm) (by
      norm_num [analyzerRecords, firstAnalyzer, secondAnalyzer])
  rw [first.2] at ambiguity
  exact ambiguity

#check (two_independent_analyzers_realize_the_same_record :
  analyzerRecords.RecordFiberAt () measured firstAnalyzer ∧
    analyzerRecords.RecordFiberAt () measured secondAnalyzer)
#check (the_library_refutes_every_compatible_reflection_symmetric_model :
  ∀ configuration : AnalyzerConfiguration,
    analyzerRecords.RecordFiberAt () measured configuration →
      (reflectionTest configuration.coefficient).ExplicitlyBroken () ())
#check (excluding_symmetry_does_not_identify_the_exact_odd_coefficient :
  ¬∃ coefficient, analyzerRecords.RecordDeterminesValueAt () measured coefficient)


end RateSeparation


end PhysicsLogicConsumer.MeasurementRecords
