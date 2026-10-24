import PhysicsLogic.Philosophy.Measurement

open PhysicsLogic.Philosophy.Measurement
variable {C O R V : Type}

example : ∀ (c : RecordAccessContext C O R V) (fine coarse : O),
    c.RecordsRefineAt fine coarse ↔
      ∀ actual, c.admissible actual → ∀ alternative,
        c.RecordFiberAt fine (c.recordAt fine actual) alternative →
        c.RecordFiberAt coarse (c.recordAt coarse actual) alternative :=
  RecordAccessContext.records_refine_iff_fiber_inclusion

example : ∀ (c : RecordAccessContext C O R V) (fine coarse : O),
    c.RecordsRefineAt fine coarse ↔
      ∃ decode : R → R, ∀ configuration, c.admissible configuration →
        decode (c.recordAt fine configuration) = c.recordAt coarse configuration :=
  RecordAccessContext.records_refine_iff_coarse_record_decoder

#print axioms RecordAccessContext.records_refine_iff_fiber_inclusion
#print axioms RecordAccessContext.records_refine_iff_coarse_record_decoder
