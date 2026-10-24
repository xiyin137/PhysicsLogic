import PhysicsLogic.Philosophy.Probability

set_option autoImplicit false
open PhysicsLogic.Philosophy.Probability

universe u v w
variable {Description : Type u} {State : Type v} {Outcome : Type w}

-- These literal specifications are independent of the delegating definitions.
example (context : PhysicalPossibilityContext State Outcome) :
    context = (⟨context.physicallyPossible⟩ : PhysicalPossibilityContext State Outcome) := rfl
example (context : PossibilityContext State Outcome) :
    context = (⟨context.stateComplete, context.physicallyPossible⟩ :
      PossibilityContext State Outcome) := rfl
example (description : ProbabilisticDescription Description State Outcome) :
    description = (⟨description.assignsPositiveWeight⟩ :
      ProbabilisticDescription Description State Outcome) := rfl

example (context : PossibilityContext State Outcome) :
    context.toPhysicalPossibilityContext =
      (⟨context.physicallyPossible⟩ : PhysicalPossibilityContext State Outcome) := rfl
example (context : PhysicalPossibilityContext State Outcome) (complete : State → Prop) :
    context.withCompleteness complete =
      (⟨complete, context.physicallyPossible⟩ : PossibilityContext State Outcome) := rfl

example (context : PhysicalPossibilityContext State Outcome) (state : State) :
    context.PhysicallyBranchesAt state ↔
      ∃ first second, context.physicallyPossible state first ∧
        context.physicallyPossible state second ∧ first ≠ second := Iff.rfl
example (context : PossibilityContext State Outcome) (state : State) :
    context.PhysicallyBranchesAt state ↔
      ∃ first second, context.physicallyPossible state first ∧
        context.physicallyPossible state second ∧ first ≠ second := Iff.rfl
example (context : PossibilityContext State Outcome) (state : State) :
    context.OnticallyBranchesAt state ↔
      context.stateComplete state ∧
        ∃ first second, context.physicallyPossible state first ∧
          context.physicallyPossible state second ∧ first ≠ second := Iff.rfl

example (description : ProbabilisticDescription Description State Outcome)
    (model : Description) (state : State) :
    description.PredictivelyBranchesAt model state ↔
      ∃ first second, description.assignsPositiveWeight model state first ∧
        description.assignsPositiveWeight model state second ∧ first ≠ second := Iff.rfl
example (description : ProbabilisticDescription Description State Outcome)
    (possibility : PhysicalPossibilityContext State Outcome) (model : Description) :
    description.PhysicallySoundFor possibility model ↔
      ∀ state outcome, description.assignsPositiveWeight model state outcome →
        possibility.physicallyPossible state outcome := Iff.rfl
example (description : ProbabilisticDescription Description State Outcome)
    (possibility : PossibilityContext State Outcome) (model : Description) :
    description.SoundFor possibility model ↔
      ∀ state outcome, description.assignsPositiveWeight model state outcome →
        possibility.physicallyPossible state outcome := Iff.rfl
example (description : ProbabilisticDescription Description State Outcome)
    (possibility : PossibilityContext State Outcome) (model : Description) :
    description.CoversPossibilitiesOf possibility model ↔
      ∀ state outcome, possibility.physicallyPossible state outcome →
        description.assignsPositiveWeight model state outcome := Iff.rfl
example (description : ProbabilisticDescription Description State Outcome)
    (possibility : PossibilityContext State Outcome) (model : Description) :
    description.ExactFor possibility model ↔
      ∀ state outcome, description.assignsPositiveWeight model state outcome ↔
        possibility.physicallyPossible state outcome := Iff.rfl
