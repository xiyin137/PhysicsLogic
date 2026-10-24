import PhysicsLogic.Paradigm.ScaleAndRegime

set_option autoImplicit false
open PhysicsLogic.Philosophy.Representation PhysicsLogic.Paradigm.ScaleAndRegime
universe u v w x y z t
variable {Description : Type u} {Regime : Type v} {Observable : Type w}
  {Value : Type x} {Accuracy : Type y} {Output : Type z} {OutputAccuracy : Type t}

example (context : ValidityContext Description Regime) :
    ValidityContext.mk context.validAt = context := rfl
example (context : ApproximationContext Description Regime Observable Value Accuracy) :
    ApproximationContext.mk context.predictions context.validity context.agreesWithin = context := rfl
example (context : ApproximationContext Description Regime Observable Value Accuracy)
    (target : Description) (regime : Regime) (sector : Observable → Prop) :
    context.ActiveTargetSectorAt target regime sector =
      context.predictions.ActivePredictionSectorAt target regime sector := rfl
example (context : ApproximationContext Description Regime Observable Value Accuracy)
    (target : Description) (regime : Regime) (sector : Observable → Prop) :
    context.ActiveTargetSectorAt target regime sector ↔
      ∃ observable value, sector observable ∧ context.predictions.observableIn observable regime ∧
        context.predictions.predicts target observable value := Iff.rfl
example (context : ApproximationContext Description Regime Observable Value Accuracy)
    (approximate target : Description) (regime : Regime) (sector : Observable → Prop) (accuracy : Accuracy) :
    context.ControlledApproximation approximate target regime sector accuracy ↔
      context.validity.validAt approximate regime ∧ context.validity.validAt target regime ∧
        (∃ observable value, sector observable ∧ context.predictions.observableIn observable regime ∧
          context.predictions.predicts target observable value) ∧
        ∀ observable, sector observable → context.predictions.observableIn observable regime →
          ∀ value, context.predictions.predicts target observable value →
            ∃ candidate, context.predictions.predicts approximate observable candidate ∧
              context.agreesWithin accuracy candidate value := Iff.rfl
example (context : ApproximationContext Description Regime Observable Value Accuracy)
    (readout : Observable → Value → Output)
    (agreement : OutputAccuracy → Output → Output → Prop) :
    context.mapValues readout agreement =
      ApproximationContext.mk (context.predictions.mapValues readout) context.validity agreement := rfl
