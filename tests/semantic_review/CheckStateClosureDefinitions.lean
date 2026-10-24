import PhysicsLogic.Framework.StochasticStatePrediction

open PhysicsLogic.Framework.InitialEnsemblePrediction

example {Sample State Index : Type*} [Preorder Index] [MeasurableSpace State]
    (process : Index → Sample → State) (domain : Set Index) :
    MeasurableStateClosureOn process domain =
      (∀ current ∈ domain, ∀ future ∈ domain, current ≤ future →
        ∃ update : State → State, Measurable update ∧
          ∀ initial, process future initial = update (process current initial)) := rfl
