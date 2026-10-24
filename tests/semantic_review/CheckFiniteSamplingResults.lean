import PhysicsLogic.Framework.EquilibriumSampling

open PhysicsLogic.Framework
open FiniteTransitionKernel Filter
open scoped BigOperators Topology

example : ∀ {State : Type} [Fintype State] (kernel : FiniteTransitionKernel State) (weight : State → Real),
    kernel.NonvacuousFiniteStationaryUpdateAt weight ↔
      kernel.StochasticAt ∧ NormalizedWeightsAt weight ∧
        ∀ final, ∑ initial, weight initial * kernel.transition initial final = weight final :=
  nonvacuous_stationary_update_iff_stochastic_normalized_stationary

example : ∀ {State : Type} [Fintype State] (kernel : FiniteTransitionKernel State)
    (weight observable : State → Real) (rate : Real),
    (∀ state, kernel.conditionalMean observable state = rate * observable state) → |rate| < 1 →
      Tendsto (fun steps => observableMean (kernel.evolveSteps steps weight) observable) atTop (𝓝 0) :=
  an_absolutely_contracting_mode_has_zero_asymptotic_mean

#print axioms nonvacuous_stationary_update_iff_stochastic_normalized_stationary
#print axioms an_absolutely_contracting_mode_has_zero_asymptotic_mean
