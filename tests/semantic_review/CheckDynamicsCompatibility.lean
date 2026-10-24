import PhysicsLogic.Framework.EquilibriumSampling

open PhysicsLogic.Paradigm.Dynamics PhysicsLogic.Framework
open PhysicsLogic.Framework.FiniteTransitionKernel
variable {State Time : Type}

-- These deliberately exercise deprecated public names for existing consumers.
example (d : Dynamics State Time) : d.WellPosedForwardEvolution ↔
    d.ForwardTotal ∧ d.ForwardDeterministic := Iff.rfl
example : ∀ (d : Dynamics State Time) (_ : d.WellPosedForwardEvolution),
    ∀ time initial, ∃ final, d.evolves time initial final ∧
      ∀ candidate, d.evolves time initial candidate → candidate = final :=
  well_posed_forward_evolution_is_unique_everywhere
example [Fintype State] : ∀ (kernel : FiniteTransitionKernel State) (_ : kernel.StochasticAt),
    kernel.distributionStepDynamics.ForwardTotal ∧ kernel.distributionStepDynamics.ForwardDeterministic :=
  stochastic_evolution_is_well_posed_on_normalized_laws
example : (twoCoordinateDynamics State).ForwardTotal ∧
    (twoCoordinateDynamics State).ForwardDeterministic :=
  two_coordinate_evolution_is_well_posed_and_deterministic
