import PhysicsLogic.Framework.EquilibriumSampling

open PhysicsLogic.Framework
open FiniteTransitionKernel
open scoped BigOperators

noncomputable section
variable {State : Type} [Fintype State]

example (transition : State → State → Real) :
    FiniteTransitionKernel.mk transition = ({ transition := transition } : FiniteTransitionKernel State) := rfl

example (kernel : FiniteTransitionKernel State) (weight : State → Real) (final : State) :
    kernel.evolve weight final = ∑ initial, weight initial * kernel.transition initial final := rfl

example (kernel : FiniteTransitionKernel State) : kernel.StochasticAt =
    ((∀ initial final, 0 ≤ kernel.transition initial final) ∧
      ∀ initial, ∑ final, kernel.transition initial final = 1) := rfl

example (weight : State → Real) : NormalizedWeightsAt weight =
    ((∀ state, 0 ≤ weight state) ∧ ∑ state, weight state = 1) := rfl

example (kernel : FiniteTransitionKernel State) (weight : State → Real) :
    kernel.StationaryAt weight =
      (∀ final, ∑ initial, weight initial * kernel.transition initial final = weight final) := rfl

example (kernel : FiniteTransitionKernel State) (weight : State → Real) :
    kernel.DetailedBalanceAt weight = (∀ initial final,
      weight initial * kernel.transition initial final = weight final * kernel.transition final initial) := rfl

example (kernel : FiniteTransitionKernel State) (weight : State → Real) :
    kernel.NonvacuousFiniteStationaryUpdateAt weight =
      (kernel.StochasticAt ∧ NormalizedWeightsAt weight ∧ kernel.StationaryAt weight ∧
        ∃ initial final, 0 < weight initial * kernel.transition initial final) := rfl

example (kernel : FiniteTransitionKernel State) (weight : State → Real) :
    kernel.evolveSteps 0 weight = weight := rfl

example (kernel : FiniteTransitionKernel State) (weight : State → Real) (steps : Nat) :
    kernel.evolveSteps (steps + 1) weight =
      fun final => ∑ initial, kernel.evolveSteps steps weight initial * kernel.transition initial final := rfl

example (weight observable : State → Real) :
    observableMean weight observable = ∑ state, weight state * observable state := rfl

example (kernel : FiniteTransitionKernel State) (observable : State → Real) (initial : State) :
    kernel.conditionalMean observable initial = ∑ final, kernel.transition initial final * observable final := rfl

open scoped Classical in
example (target : State → Real) (probability : Real) : refresh target probability = ({
    transition := fun initial final => (1 - probability) * (if final = initial then 1 else 0) +
      probability * target final
  } : FiniteTransitionKernel State) := by
  classical
  rfl

end
