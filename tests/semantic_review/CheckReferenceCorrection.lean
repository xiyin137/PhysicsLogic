import PhysicsLogicConsumer.MeasurementRecords

open PhysicsLogicConsumer.MeasurementRecords

example : ∀ (reference : Bool) (decode : Real × Real → Real),
    (ReferenceCorrection.representation reference decode).FaithfullyRepresentsAt () () () () ↔
    ∀ temperature bias : Real, 0 ≤ temperature → |bias| ≤ 1 →
      decode (temperature + bias, if reference then bias else 0) = temperature :=
  ReferenceCorrection.representation_faithful_iff_decoder_correct
example : ∀ reference : Bool,
    (ReferenceCorrection.representation reference (fun r => r.1 - r.2)).FaithfullyRepresentsAt
      () () () () ↔ reference = true :=
  ReferenceCorrection.exact_reference_subtraction_is_faithful_iff_reference_is_available
example : EstimateAssignment.quantityRepresentation.EstablishedRepresentedValueAt
    300 (300, 0) true true 300 300 true () ∧
    ¬EstimateAssignment.quantityRepresentation.FaithfullyRepresentsAt true true true () :=
  ReferenceCorrection.one_correct_assignment_does_not_establish_sound_representation
example : EstimateAssignment.measurement.OperationallyEstablishedValueAt
    () 300 (300, 0) true true 300 300 true () ∧
    ¬EstimateAssignment.quantityRepresentation.FaithfullyRepresentsAt true true true () :=
  ReferenceCorrection.one_correct_recorded_value_does_not_certify_global_soundness
example : ReferenceCorrection.calibrationOnly.FaithfullyRepresentsAt true true true () ∧
    biasedThermometers.admissible (299, 1) ∧
    ¬∃ reading, ReferenceCorrection.calibrationOnly.representsStateAt reading (299, 1) true () :=
  ReferenceCorrection.faithful_partial_representation_does_not_cover_other_admitted_states
example : EstimateAssignment.measurement.RecordedMeasurementAssignmentAt
    () 300 (299, 1) true true 300 300 true () ∧
    EstimateAssignment.measurement.quantityRepresentation.physicallyHasValueAt
      true (299, 1) true 299 () ∧
    ¬EstimateAssignment.measurement.OperationallyEstablishedValueAt
      () 300 (299, 1) true true 300 300 true () :=
  EstimateAssignment.the_library_does_not_identify_the_recorded_center_with_physical_temperature
example : biasedThermometers.RecordConstrainsValueAt false 300 (fun t => 0 < t) ∧
    ¬∃ value, biasedThermometers.RecordDeterminesValueAt false 300 value :=
  IntervalConstraints.the_library_recovers_positive_temperature_without_exact_identification

#print axioms ReferenceCorrection.representation_faithful_iff_decoder_correct
#print axioms ReferenceCorrection.exact_reference_subtraction_is_faithful_iff_reference_is_available
#print axioms ReferenceCorrection.one_correct_assignment_does_not_establish_sound_representation
#print axioms ReferenceCorrection.faithful_partial_representation_does_not_cover_other_admitted_states

example : (∀ configuration : Real × Real,
    (fun reading : Real × Real => (reading.1, (0 : Real)))
      (biasReferencedRecords.recordAt true configuration) =
        biasReferencedRecords.recordAt false configuration) ∧
    biasReferencedRecords.RecordsRefineAt true false ∧
    ¬biasReferencedRecords.RecordsRefineAt false true :=
  RecordRefinement.reference_access_recovers_coarse_readout_but_not_conversely

example : (∀ actual : Real × Real, displayedValueContext.admissible actual →
    ∀ property : Real → Prop,
      displayedValueContext.RecordConstrainsValueAt false
          (displayedValueContext.recordAt false actual) property ↔
        displayedValueContext.RecordConstrainsValueAt true
          (displayedValueContext.recordAt true actual) property) ∧
    ¬displayedValueContext.RecordsRefineAt false true :=
  RecordRefinement.identical_value_inferences_do_not_make_records_equivalent

example : threeOutcomeProcess.toCorrelationAccessContext.RecordsRefineAt false true ∧
    ¬threeOutcomeProcess.toCorrelationAccessContext.RecordsRefineAt true false :=
  RecordRefinement.pointer_access_is_strictly_finer_than_match_only_access
