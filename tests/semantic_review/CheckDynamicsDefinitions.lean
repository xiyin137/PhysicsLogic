import PhysicsLogic.Paradigm.Dynamics

open PhysicsLogic.Paradigm.Dynamics
variable {State Time : Type} (d : Dynamics State Time)

example : d.ForwardDeterministic ↔ ∀ time initial first second,
    d.evolves time initial first → d.evolves time initial second → first = second := Iff.rfl
example (time : Time) (initial : State) : d.ForwardDeterministicAt time initial ↔
    ∀ first second, d.evolves time initial first → d.evolves time initial second → first = second := Iff.rfl
example (time : Time) (initial : State) : d.HasForwardEvolutionAt time initial ↔
    ∃ final, d.evolves time initial final := Iff.rfl
example (time : Time) (initial : State) : d.UniqueForwardEvolutionAt time initial ↔
    ∃ final, d.evolves time initial final ∧
      ∀ candidate, d.evolves time initial candidate → candidate = final := Iff.rfl
example : d.ForwardTotal ↔ ∀ time initial, ∃ final, d.evolves time initial final := Iff.rfl
example : d.TotalDeterministicEvolution ↔ d.ForwardTotal ∧ d.ForwardDeterministic := Iff.rfl
