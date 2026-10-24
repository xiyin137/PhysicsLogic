import PhysicsLogic.Philosophy.OperationalValue

open PhysicsLogic.Philosophy.OperationalValue
variable {S P M Q F V W D A O R : Type}

example : ∀ (c : OperationalValueContext S P M Q F V W D A O R)
    (o : O) (m : M) (p : P) (f : F) (q : Q) (w : W) (v : V) (s : S) (r : R),
    c.RecordedMeasurementAssignmentAt o m p f q w v s r →
    c.quantityRepresentation.AssignedRepresentedValueAt m p f q w v s r :=
  recorded_measurement_contains_assigned_representation

example : ∀ (c : OperationalValueContext S P M Q F V W D A O R)
    (o : O) (m : M) (p : P) (f : F) (q : Q) (w : W) (v : V) (s : S) (r : R),
    c.OperationallyEstablishedValueAt o m p f q w v s r ↔
    c.RecordedMeasurementAssignmentAt o m p f q w v s r ∧
    c.quantityRepresentation.EstablishedRepresentedValueAt m p f q w v s r :=
  operational_value_iff_recorded_and_established_representation

example : ∀ (c : OperationalValueContext S P M Q F V W D A O R)
    (o : O) (m : M) (p : P) (f : F) (q : Q) (w : W) (v : V) (s : S) (r : R),
    c.OperationallyEstablishedValueAt o m p f q w v s r ↔
    ∃ procedure apparatus,
      c.measurementAccess.procedureMeasures procedure q s r ∧
      c.measurementAccess.apparatusImplements apparatus procedure r ∧
      c.measurementAccess.accessibleTo o apparatus r ∧
      c.measurementPerformance.procedureMeasures procedure q s r ∧
      c.measurementPerformance.procedurePerformedBy o procedure s r ∧
      c.procedureRecordsMathematicalStateAt procedure m s r ∧
      c.quantityRepresentation.mathematicalStateAdmissibleAt m r ∧
      c.quantityRepresentation.mathematicalQuantityAdmissibleAt f r ∧
      c.quantityRepresentation.representsStateAt m p s r ∧
      c.quantityRepresentation.representsQuantityAt f q s r ∧
      c.quantityRepresentation.assignsValueAt f m w r ∧
      c.quantityRepresentation.representsValueAt w v f q r ∧
      c.quantityRepresentation.physicallyHasValueAt q p s v r :=
  operational_value_iff_explicit_record_assignment_and_physical_value
