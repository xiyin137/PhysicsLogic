import PhysicsLogic.Philosophy.OperationalValue

open PhysicsLogic.Philosophy.MathematicsAndNature
open PhysicsLogic.Philosophy.Observability
open PhysicsLogic.Philosophy.OperationalValue
variable {S P M Q F V W D A O R : Type}
  (c : OperationalValueContext S P M Q F V W D A O R)
  (o : O) (m : M) (p : P) (f : F) (q : Q) (w : W) (v : V) (s : S) (r : R)

example (representation : QuantityRepresentationContext S P M Q F V W R)
    (access : OperationalAccessContext S Q D A O R)
    (performance : MeasurementPerformanceContext S Q D O R)
    (record : D → M → S → R → Prop) :
    (⟨representation, access, performance, record⟩ : OperationalValueContext S P M Q F V W D A O R) =
      { quantityRepresentation := representation
        measurementAccess := access
        measurementPerformance := performance
        procedureRecordsMathematicalStateAt := record } := rfl

example (measures : D → Q → S → R → Prop) (implements : A → D → R → Prop)
    (accessible : O → A → R → Prop) :
    (⟨measures, implements, accessible⟩ : OperationalAccessContext S Q D A O R) =
      { procedureMeasures := measures
        apparatusImplements := implements
        accessibleTo := accessible } := rfl

example (measures : D → Q → S → R → Prop) (performed : O → D → S → R → Prop) :
    (⟨measures, performed⟩ : MeasurementPerformanceContext S Q D O R) =
      { procedureMeasures := measures
        procedurePerformedBy := performed } := rfl

example : c.RecordedMeasurementAssignmentAt o m p f q w v s r ↔
    ∃ procedure apparatus,
      c.measurementAccess.procedureMeasures procedure q s r ∧
      c.measurementAccess.apparatusImplements apparatus procedure r ∧
      c.measurementAccess.accessibleTo o apparatus r ∧
      c.measurementPerformance.procedureMeasures procedure q s r ∧
      c.measurementPerformance.procedurePerformedBy o procedure s r ∧
      c.procedureRecordsMathematicalStateAt procedure m s r ∧
      c.quantityRepresentation.AssignedRepresentedValueAt m p f q w v s r := Iff.rfl

example : c.OperationallyEstablishedValueAt o m p f q w v s r ↔
    c.RecordedMeasurementAssignmentAt o m p f q w v s r ∧
    c.quantityRepresentation.physicallyHasValueAt q p s v r := Iff.rfl
