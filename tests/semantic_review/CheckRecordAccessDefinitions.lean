import PhysicsLogic.Philosophy.Measurement

open PhysicsLogic.Philosophy.Measurement
variable {C O R V : Type} (c : RecordAccessContext C O R V)
  (o fine coarse : O) (r : R) (actual : C) (value : V) (property : V → Prop)

example (admitted : C → Prop) (record : O → C → R) (physicalValue : C → V) :
    (⟨admitted, record, physicalValue⟩ : RecordAccessContext C O R V) =
      { admissible := admitted, recordAt := record, valueAt := physicalValue } := rfl

example : c.RecordFiberAt o r actual ↔ c.admissible actual ∧ c.recordAt o actual = r := Iff.rfl

example : c.RecordConstrainsValueAt o r property ↔
    (∃ configuration, c.RecordFiberAt o r configuration) ∧
    ∀ configuration, c.RecordFiberAt o r configuration → property (c.valueAt configuration) := Iff.rfl

example : c.RecordDeterminesValueAt o r value ↔
    c.RecordConstrainsValueAt o r (fun candidate => candidate = value) := Iff.rfl

example : c.NonvacuousRecordAgreementAt fine coarse ↔
    fine ≠ coarse ∧ (∃ configuration, c.admissible configuration) ∧
    ∀ configuration, c.admissible configuration → c.recordAt fine configuration =
      c.recordAt coarse configuration := Iff.rfl

example : c.RecordsRefineAt fine coarse ↔
    ∀ first second, c.admissible first → c.admissible second →
      c.recordAt fine first = c.recordAt fine second →
      c.recordAt coarse first = c.recordAt coarse second := Iff.rfl

example {Encoded : Type} (encode : R → Encoded) :
    c.mapRecords encode =
      { admissible := c.admissible,
        recordAt := fun observer configuration => encode (c.recordAt observer configuration),
        valueAt := c.valueAt } := rfl

example {Encoded : Type} (encode : R → Encoded) (processed : Encoded) :
    (c.mapRecords encode).RecordFiberAt o processed actual ↔
      c.admissible actual ∧ encode (c.recordAt o actual) = processed := Iff.rfl
