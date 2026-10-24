import PhysicsLogicConsumer.ThermalProbeCompleteness

open PhysicsLogicConsumer.ThermalProbeCompleteness
open PhysicsLogic.Philosophy.DescriptiveCompleteness
open scoped ComplexOrder

example (selected : (Fin 4 × Fin 4) → Prop) :
    entryDescription selected = ({
      physicallyAdmissible := fun entry actual =>
        selected entry ∧ actual.PosSemidef ∧ Matrix.trace actual = 1
      representedBy := fun record entry actual =>
        (∃ candidate : Operator, (candidate.PosSemidef ∧ Matrix.trace candidate = 1) ∧
          fullProbeAccess.recordAt () candidate = record) ∧
        ∀ candidate : Operator,
          (candidate.PosSemidef ∧ Matrix.trace candidate = 1) ∧
            fullProbeAccess.recordAt () candidate = record →
              candidate entry.1 entry.2 = actual entry.1 entry.2
    } : CompletenessContext
      (Fin 3 → Real → Complex × Complex) (Fin 4 × Fin 4) Operator) := by
  rfl
