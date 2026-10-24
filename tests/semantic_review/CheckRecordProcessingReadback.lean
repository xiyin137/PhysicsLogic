import PhysicsLogic.Philosophy.Measurement

open PhysicsLogic.Philosophy.Measurement
variable {C O R V E : Type} (c : RecordAccessContext C O R V)
  (encode : R → E) (observer : O) (record : R) (property : V → Prop)

example (actual : C) (admitted : c.admissible actual) :
    (c.mapRecords encode).RecordConstrainsValueAt observer
        (encode (c.recordAt observer actual)) property →
      c.RecordConstrainsValueAt observer (c.recordAt observer actual) property :=
  c.record_processing_cannot_strengthen_realized_constraints encode observer actual admitted property

example (reflects : ∀ configuration, c.admissible configuration →
    encode (c.recordAt observer configuration) = encode record →
      c.recordAt observer configuration = record) (configuration : C) :
    (c.mapRecords encode).RecordFiberAt observer (encode record) configuration ↔
      c.RecordFiberAt observer record configuration :=
  c.mapped_record_fiber_iff_of_reflection encode observer record reflects configuration

example (reflects : ∀ configuration, c.admissible configuration →
    encode (c.recordAt observer configuration) = encode record →
      c.recordAt observer configuration = record) :
    (c.mapRecords encode).RecordConstrainsValueAt observer (encode record) property ↔
      c.RecordConstrainsValueAt observer record property :=
  c.record_constraints_iff_of_record_fiber_reflection encode observer record reflects property

example (injective : Function.Injective encode) :
    (c.mapRecords encode).RecordConstrainsValueAt observer (encode record) property ↔
      c.RecordConstrainsValueAt observer record property :=
  c.injective_record_processing_preserves_constraints encode injective observer record property

example : ∀ (context : RecordAccessContext C O R V) (encode : R → E)
    (observer : O) (actual : C), context.admissible actual →
    ((∀ property : V → Prop,
      (context.mapRecords encode).RecordConstrainsValueAt observer
          (encode (context.recordAt observer actual)) property ↔
        context.RecordConstrainsValueAt observer (context.recordAt observer actual) property) ↔
      ∀ alternative,
        (context.mapRecords encode).RecordFiberAt observer
          (encode (context.recordAt observer actual)) alternative →
        ∃ original, context.RecordFiberAt observer (context.recordAt observer actual) original ∧
          context.valueAt original = context.valueAt alternative) :=
  RecordAccessContext.record_processing_preserves_all_value_constraints_iff
