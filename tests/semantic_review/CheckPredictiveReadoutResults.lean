import PhysicsLogic.Philosophy.Representation

set_option autoImplicit false
open PhysicsLogic.Philosophy.Representation

universe u v w x z
variable {Description : Type u} {Regime : Type v} {Observable : Type w}
  {Value : Type x} {Output : Type z}

example : ∀ (context : PredictionContext Description Regime Observable Value)
    (readout : Observable → Value → Output) description regime sector,
    context.ActivePredictionSectorAt description regime sector ↔
      (context.mapValues readout).ActivePredictionSectorAt description regime sector :=
  active_prediction_sector_iff_value_readout

example : ∀ (context : PredictionContext Description Regime Observable Value)
    (readout : Observable → Value → Output) left right regime sector,
    context.EmpiricallyEquivalent left right regime sector →
      (context.mapValues readout).EmpiricallyEquivalent left right regime sector :=
  empirical_equivalence_is_preserved_by_value_readout

example : ∀ (context : PredictionContext Description Regime Observable Value)
    (readout : Observable → Value → Output) left right regime sector,
    (∀ observable, sector observable → context.observableIn observable regime →
      ∀ leftValue rightValue, context.predicts left observable leftValue →
        context.predicts right observable rightValue →
          readout observable leftValue = readout observable rightValue → leftValue = rightValue) →
    (context.EmpiricallyEquivalent left right regime sector ↔
      (context.mapValues readout).EmpiricallyEquivalent left right regime sector) :=
  empirical_equivalence_iff_readout_equivalence_of_separating_predictions

#print axioms PhysicsLogic.Philosophy.Representation.empirical_equivalence_is_preserved_by_value_readout
#print axioms PhysicsLogic.Philosophy.Representation.active_prediction_sector_iff_value_readout
#print axioms PhysicsLogic.Philosophy.Representation.empirical_equivalence_iff_readout_equivalence_of_separating_predictions
