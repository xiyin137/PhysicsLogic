import PhysicsLogic.Paradigm.ScaleAndRegime

set_option autoImplicit false
open PhysicsLogic.Philosophy.Representation PhysicsLogic.Paradigm.ScaleAndRegime
universe u v w x y
variable {Description : Type u} {Regime : Type v} {Observable : Type w}
  {Value : Type x} {Accuracy : Type y}

example : ∀ (context : ApproximationContext Description Regime Observable Value Accuracy)
    (approximate target : Description) (regime : Regime) (sector : Observable → Prop) (accuracy : Accuracy),
    context.ControlledApproximation approximate target regime sector accuracy ↔
      context.validity.validAt approximate regime ∧ context.validity.validAt target regime ∧
        (∃ observable value, sector observable ∧ context.predictions.observableIn observable regime ∧
          context.predictions.predicts target observable value) ∧
        ∀ observable, sector observable → context.predictions.observableIn observable regime →
          ∀ value, context.predictions.predicts target observable value →
            ∃ candidate, context.predictions.predicts approximate observable candidate ∧
              context.agreesWithin accuracy candidate value :=
  controlled_approximation_iff_explicit_prediction_matches

#print axioms controlled_approximation_iff_explicit_prediction_matches
