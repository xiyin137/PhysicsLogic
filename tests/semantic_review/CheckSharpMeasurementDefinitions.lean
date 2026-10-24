import PhysicsLogicConsumer.StatePositivity

open PhysicsLogicConsumer.StatePositivity.SharpMeasurement
open scoped Matrix ComplexOrder

example : Effect = Matrix (Fin 2) (Fin 2) Complex := rfl
example : zYes = !![1, 0; 0, 0] := rfl
example : xYes = !![1 / 2, 1 / 2; 1 / 2, 1 / 2] := rfl
example (effect : Effect) : BinaryMeasurementAt effect =
    (effect.PosSemidef ∧ ((1 : Effect) - effect).PosSemidef) := rfl
example (left right : Effect) : JointMeasurementAt left right =
    (∃ joint : Bool → Bool → Effect,
      (∀ a b, (joint a b).PosSemidef) ∧
        joint true true + joint true false = left ∧
        joint false true + joint false false = (1 : Effect) - left ∧
        joint true true + joint false true = right ∧
        joint true false + joint false false = (1 : Effect) - right) := rfl
example : availability =
    PhysicsLogic.Philosophy.Observability.ObservableAvailabilityContext.mk
      (fun (effect : Effect) (_ : Unit) (_ : Unit) =>
        effect.PosSemidef ∧ ((1 : Effect) - effect).PosSemidef) := rfl
