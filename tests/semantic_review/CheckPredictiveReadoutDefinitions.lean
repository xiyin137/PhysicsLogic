import PhysicsLogic.Philosophy.Representation

set_option autoImplicit false
open PhysicsLogic.Philosophy.Representation

universe u v w x y z
variable {Description : Type u} {Regime : Type v} {Observable : Type w}
  {Value : Type x} {Accuracy : Type y} {Output : Type z}

example (context : PredictionContext Description Regime Observable Value) :
    PredictionContext.mk context.observableIn context.predicts = context := rfl
example (context : PredictionContext Description Regime Observable Value)
    (description : Description) (regime : Regime) (sector : Observable → Prop) :
    context.ActivePredictionSectorAt description regime sector ↔
      ∃ observable value, sector observable ∧ context.observableIn observable regime ∧
        context.predicts description observable value := Iff.rfl
example (context : PredictionContext Description Regime Observable Value)
    (left right : Description) (regime : Regime) (sector : Observable → Prop) :
    context.CommonPredictionSectorAt left right regime sector ↔
      ∃ observable value, sector observable ∧ context.observableIn observable regime ∧
        context.predicts left observable value ∧ context.predicts right observable value := Iff.rfl
example (context : PredictionContext Description Regime Observable Value)
    (left right : Description) (regime : Regime) (sector : Observable → Prop) :
    context.SamePredictionsAt left right regime sector ↔
      ∀ observable, sector observable → context.observableIn observable regime →
        ∀ value, context.predicts left observable value ↔ context.predicts right observable value := Iff.rfl
example (context : PredictionContext Description Regime Observable Value)
    (left right : Description) (regime : Regime) (sector : Observable → Prop) :
    context.EmpiricallyEquivalent left right regime sector ↔
      context.CommonPredictionSectorAt left right regime sector ∧
        context.SamePredictionsAt left right regime sector := Iff.rfl
example (context : PredictionContext Description Regime Observable Value)
    (agreement : Accuracy → Value → Value → Prop) (approximate target : Description)
    (regime : Regime) (sector : Observable → Prop) (accuracy : Accuracy) :
    context.Approximates agreement approximate target regime sector accuracy ↔
      ∀ observable, sector observable → context.observableIn observable regime →
        ∀ value, context.predicts target observable value →
          ∃ candidate, context.predicts approximate observable candidate ∧
            agreement accuracy candidate value := Iff.rfl
example (context : PredictionContext Description Regime Observable Value)
    (readout : Observable → Value → Output) :
    context.mapValues readout =
      { observableIn := context.observableIn
        predicts := fun description observable output =>
          ∃ value, context.predicts description observable value ∧ output = readout observable value } := rfl
