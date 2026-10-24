import PhysicsLogicConsumer.MeasurementRecords

open PhysicsLogicConsumer.MeasurementRecords

example (observer : Bool) (record : Bool ⊕ Fin 3) (property : Fin 3 → Prop) :
    let encode : Bool ⊕ Fin 3 → Bool ⊕ Nat := Sum.map id Fin.val
    (threeOutcomeProcess.toCorrelationAccessContext.mapRecords encode).RecordConstrainsValueAt
        observer (encode record) property ↔
      threeOutcomeProcess.toCorrelationAccessContext.RecordConstrainsValueAt observer record property :=
  RecordProcessing.injective_pointer_relabeling_preserves_every_value_constraint observer record property

example : (threeOutcomeProcess.toCorrelationAccessContext.mapRecords
    (Sum.map id Fin.val : Bool ⊕ Fin 3 → Bool ⊕ Nat)).RecordDeterminesValueAt false (Sum.inr 2) 2 :=
  RecordProcessing.the_reencoded_pointer_still_identifies_the_same_outcome

example : ∀ (reading : Real), 1 < reading → ∀ property : Real → Prop,
    (biasedThermometers.mapRecords (fun displayed : Real => displayed ^ 2)).RecordConstrainsValueAt
        false (reading ^ 2) property ↔
      biasedThermometers.RecordConstrainsValueAt false reading property :=
  RecordProcessing.squaring_a_positive_display_preserves_its_value_constraints

example : (biasedThermometers.mapRecords (fun _ : Real => (0 : Real))).RecordConstrainsValueAt
    false 0 (fun temperature => 0 ≤ temperature) ∧
      ¬biasedThermometers.RecordConstrainsValueAt false (-2) (fun temperature => 0 ≤ temperature) :=
  RecordProcessing.processing_a_record_does_not_make_an_impossible_original_reading_real

open ReversalCalibration

example : measurementContext.RecordDeterminesValueAt true (records true warmerSource) (-1) ∧
    ¬∃ value, (measurementContext.mapRecords omitTemperature).RecordDeterminesValueAt
      true (omitTemperature (records true warmerSource)) value :=
  RecordProcessing.discarding_thermometry_destroys_gravity_identification

example : ∀ (state : MeanResponseState), ValidAt state → ∀ property : Real → Prop,
    (measurementContext.mapRecords omitTemperature).RecordConstrainsValueAt
      true (omitTemperature (records true state)) property →
    measurementContext.RecordConstrainsValueAt true (records true state) property :=
  RecordProcessing.retained_gravity_constraints_were_already_supported_by_the_full_record

#print axioms RecordProcessing.discarding_thermometry_destroys_gravity_identification
#print axioms RecordProcessing.the_reencoded_pointer_still_identifies_the_same_outcome

example : ∀ (actual : Fin 3 × Fin 3),
    threeOutcomeProcess.toCorrelationAccessContext.admissible actual →
    let context : PhysicsLogic.Philosophy.Measurement.RecordAccessContext
        (Fin 3 × Fin 3) Bool (Bool ⊕ Fin 3) Bool :=
      { admissible := threeOutcomeProcess.toCorrelationAccessContext.admissible
        recordAt := threeOutcomeProcess.toCorrelationAccessContext.recordAt
        valueAt := fun configuration => decide (configuration.1 = 1) }
    let encode : Bool ⊕ Fin 3 → Bool := Sum.elim id (fun outcome => decide (outcome = 1))
    ∀ property : Bool → Prop,
      (context.mapRecords encode).RecordConstrainsValueAt false
          (encode (context.recordAt false actual)) property ↔
        context.RecordConstrainsValueAt false (context.recordAt false actual) property :=
  RecordProcessing.merging_pointer_outcomes_preserves_the_selected_yes_no_question

example :
    let encode : Bool ⊕ Fin 3 → Bool := Sum.elim id (fun outcome => decide (outcome = 1))
    threeOutcomeProcess.toCorrelationAccessContext.admissible (0, 0) ∧
      threeOutcomeProcess.toCorrelationAccessContext.admissible (2, 2) ∧
      ¬∃ value, (threeOutcomeProcess.toCorrelationAccessContext.mapRecords encode).RecordDeterminesValueAt
        false false value :=
  RecordProcessing.the_same_merged_pointer_record_does_not_identify_the_full_outcome

example : ∀ (state : MeanResponseState), ValidAt state →
    let encode : Readout → Real × Real × Real := fun readout =>
      (readout.upwardContrast - readout.downwardContrast,
       readout.calibrationPositive - readout.calibrationNegative,
       readout.upwardTemperature - readout.downwardTemperature)
    ∀ property : Real → Prop,
      (measurementContext.mapRecords encode).RecordConstrainsValueAt true
          (encode (records true state)) property ↔
        measurementContext.RecordConstrainsValueAt true (records true state) property :=
  RecordProcessing.reversal_differences_preserve_every_gravity_value_constraint

example :
    let alternative := { warmerSource with intrinsicOffset := -5, calibrationCenter := -2 }
    let encode : Readout → Real × Real × Real := fun readout =>
      (readout.upwardContrast - readout.downwardContrast,
       readout.calibrationPositive - readout.calibrationNegative,
       readout.upwardTemperature - readout.downwardTemperature)
    ValidAt warmerSource ∧ ValidAt alternative ∧
      (measurementContext.mapRecords encode).RecordFiberAt true
        (encode (records true warmerSource)) alternative ∧
      ¬measurementContext.RecordFiberAt true (records true warmerSource) alternative ∧
      warmerSource.gravity = alternative.gravity :=
  RecordProcessing.reversal_differences_merge_distinct_physical_records_with_the_same_gravity

#print axioms RecordProcessing.merging_pointer_outcomes_preserves_the_selected_yes_no_question
#print axioms RecordProcessing.the_same_merged_pointer_record_does_not_identify_the_full_outcome
#print axioms RecordProcessing.reversal_differences_preserve_every_gravity_value_constraint
#print axioms RecordProcessing.reversal_differences_merge_distinct_physical_records_with_the_same_gravity
