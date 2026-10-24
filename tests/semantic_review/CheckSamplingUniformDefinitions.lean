import PhysicsLogicConsumer.PeriodicSampling

open PhysicsLogicConsumer.PeriodicSampling.UniformControl
open PhysicsLogic.Paradigm.ScaleAndRegime
open scoped BigOperators

example : lawComparison = ({
    predictions := {
      observableIn := fun _ _ => True
      predicts := fun law state value => value = law state }
    validity := { validAt := fun law _ =>
      (∀ state, 0 ≤ law state) ∧ ∑ state, law state = 1 }
    agreesWithin := fun error first second => |first - second| ≤ error
  } : ApproximationContext (Bool → Real) Unit Bool Real Real) := rfl
