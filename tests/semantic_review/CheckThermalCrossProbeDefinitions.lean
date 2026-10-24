import PhysicsLogicConsumer.ThermalProbeCompleteness

open PhysicsLogicConsumer.ThermalProbeCompleteness
open PhysicsLogic.Philosophy.Measurement
open scoped ComplexOrder

example (state : Operator) (first second : Fin 3) (time : Real) :
    CrossProbeScope.records state first second time =
      Matrix.trace (state * probe first * (propagator (-time) * probe second * propagator time)) := by
  rfl

example : CrossProbeScope.access = ({
    admissible := fun state => state.PosSemidef ∧ Matrix.trace state = 1
    recordAt := fun _ state first second time =>
      Matrix.trace (state * probe first * (propagator (-time) * probe second * propagator time))
    valueAt := fun state => state
  } : RecordAccessContext Operator Unit (Fin 3 → Fin 3 → Real → Complex) Operator) := by
  rfl

example : CrossProbeScope.hidden =
    Matrix.diagonal (fun level : Fin 4 => ((![8 / 15, 4 / 15, 2 / 15, 1 / 15] level : Real) : Complex)) +
      Matrix.single 0 3 (1 / 60 : Complex) + Matrix.single 3 0 (1 / 60 : Complex) := by
  rfl

example : CrossProbeScope.outerProbe =
    Matrix.single (0 : Fin 4) 3 (1 : Complex) + Matrix.single 3 0 (1 : Complex) := by
  rfl
