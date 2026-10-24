import PhysicsLogicConsumer.MeasurementRecords

open PhysicsLogic.Philosophy.Measurement
open PhysicsLogicConsumer.MeasurementRecords

example : biasedThermometers =
    ({ admissible := fun configuration => 0 ≤ configuration.1 ∧ |configuration.2| ≤ 1
       recordAt := fun _ configuration => configuration.1 + configuration.2
       valueAt := Prod.fst } : RecordAccessContext (Real × Real) Bool Real Real) := rfl
