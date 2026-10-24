import PhysicsLogicConsumer.ThermalProbeCompleteness

open PhysicsLogicConsumer.ThermalProbeCompleteness
open DescriptiveScope
open scoped ComplexOrder

example : ∀ (selected : Level × Level → Prop) (actual : Operator),
    (entryDescription selected).CompleteAt (fullProbeAccess.recordAt () actual) actual ↔
      (actual.PosSemidef ∧ Matrix.trace actual = 1) ∧
        (∃ entry, selected entry) ∧
          ∀ candidate, candidate.PosSemidef → Matrix.trace candidate = 1 →
            fullProbeAccess.recordAt () candidate = fullProbeAccess.recordAt () actual →
              ∀ entry, selected entry → candidate entry.1 entry.2 = actual entry.1 entry.2 :=
  completeness_iff_nonempty_entry_scope_and_recovery

example : ∀ (actual : Operator), actual.PosSemidef → Matrix.trace actual = 1 →
    (entryDescription (fun entry => entry.1 = entry.2)).CompleteAt
      (fullProbeAccess.recordAt () actual) actual := all_energy_populations_are_descriptively_complete

example :
    let record := fullProbeAccess.recordAt () (density gibbs)
    (entryDescription (fun entry => entry.1 = entry.2)).CompleteAt record (density gibbs) ∧
      (entryDescription (fun _ => True)).IncompleteAt record (density gibbs) ∧
        ¬(entryDescription (fun _ => True)).CompleteAt record (density gibbs) :=
  the_same_record_is_complete_for_populations_but_omits_coherence

example :
    let record := fullProbeAccess.recordAt () (density gibbs)
    (∃ candidate, fullProbeAccess.RecordFiberAt () record candidate) ∧
      ¬(entryDescription (fun _ => False)).CompleteAt record (density gibbs) ∧
        ¬(entryDescription (fun _ => False)).IncompleteAt record (density gibbs) :=
  empty_entry_scope_is_neither_complete_nor_incomplete

#print axioms the_same_record_is_complete_for_populations_but_omits_coherence
#print axioms empty_entry_scope_is_neither_complete_nor_incomplete
