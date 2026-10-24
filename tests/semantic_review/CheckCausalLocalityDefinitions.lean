import PhysicsLogic.Paradigm.CausalLocality

open PhysicsLogic.Paradigm.CausalLocality

universe u
variable {R : Type u}

example (s l : R → R → Prop) : (SignallingContext.mk s l).spacelike = s := rfl
example (s l : R → R → Prop) : (SignallingContext.mk s l).signalPossible = l := rfl
example (s r l : R → R → Prop) : (PropagationContext.mk s r l).spacelike = s := rfl
example (s r l : R → R → Prop) : (PropagationContext.mk s r l).causallyReachable = r := rfl
example (s r l : R → R → Prop) : (PropagationContext.mk s r l).signalPossible = l := rfl
example (c : SignallingContext R) : c.NoSuperluminalSignalling ↔
    ∀ p q, c.spacelike p q → ¬c.signalPossible p q := Iff.rfl
example (c : SignallingContext R) : c.SpacelikeScopeInhabited ↔
    ∃ p q, c.spacelike p q := Iff.rfl
example (c : SignallingContext R) : c.NonvacuousNoSuperluminalSignalling ↔
    (∀ p q, c.spacelike p q → ¬c.signalPossible p q) ∧ (∃ p q, c.spacelike p q) := Iff.rfl
example (c : PropagationContext R) : c.toSignallingContext.spacelike = c.spacelike := rfl
example (c : PropagationContext R) : c.toSignallingContext.signalPossible = c.signalPossible := rfl
example (c : PropagationContext R) : c.SpacelikeExcludesCausalReach ↔
    ∀ p q, c.spacelike p q → ¬c.causallyReachable p q := Iff.rfl
example (c : PropagationContext R) : c.FinitePropagation ↔
    ∀ p q, c.signalPossible p q → c.causallyReachable p q := Iff.rfl
example (c : PropagationContext R) : c.NoSuperluminalSignalling ↔
    ∀ p q, c.spacelike p q → ¬c.signalPossible p q := Iff.rfl
example (c : PropagationContext R) : c.SignalScopeInhabited ↔
    ∃ p q, c.signalPossible p q := Iff.rfl
example (c : PropagationContext R) : c.SpacelikeScopeInhabited ↔
    ∃ p q, c.spacelike p q := Iff.rfl
example (c : PropagationContext R) : c.NonvacuousFinitePropagation ↔
    (∀ p q, c.signalPossible p q → c.causallyReachable p q) ∧
      (∃ p q, c.signalPossible p q) := Iff.rfl
example (c : PropagationContext R) : c.NonvacuousSpacelikeExcludesCausalReach ↔
    (∀ p q, c.spacelike p q → ¬c.causallyReachable p q) ∧
      (∃ p q, c.spacelike p q) := Iff.rfl
example (c : PropagationContext R) : c.NonvacuousNoSuperluminalSignalling ↔
    (∀ p q, c.spacelike p q → ¬c.signalPossible p q) ∧
      (∃ p q, c.spacelike p q) := Iff.rfl
