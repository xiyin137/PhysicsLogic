/-!
# Deprecated Broad Explanation Context

This executable archive preserves the former seven-relation union of fine
tuning, target production, and side-effect viability. The active philosophy
layer replaces it with clause-exact contexts in
`PhysicsLogic.Philosophy.Explanation`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Philosophy.Explanation

universe u v w x y

structure ExplanationContext
    (Model : Type u) (InitialCondition : Type v) (Target : Type w)
    (Mechanism : Type x) (Consequence : Type y) where
  admissible : Model → InitialCondition → Prop
  natural : Model → InitialCondition → Prop
  targetObtains : Model → InitialCondition → Target → Prop
  mechanismApplies : Mechanism → Model → InitialCondition → Prop
  mechanismProduces :
    Mechanism → Model → InitialCondition → Target → Prop
  sideEffect :
    Mechanism → Model → InitialCondition → Consequence → Prop
  unacceptable : Model → Consequence → Prop

def ExplanationContext.RequiresFineTunedInitialConditions
    {Model : Type u} {InitialCondition : Type v} {Target : Type w}
    {Mechanism : Type x} {Consequence : Type y}
    (context :
      ExplanationContext
        Model InitialCondition Target Mechanism Consequence)
    (model : Model) (target : Target) : Prop :=
  (∃ initial,
      context.admissible model initial ∧
        context.targetObtains model initial target) ∧
    (∃ initial,
      context.admissible model initial ∧
        context.natural model initial) ∧
      ∀ initial,
        context.admissible model initial →
          context.natural model initial →
            ¬context.targetObtains model initial target

/--
Fine tuning identifies an admissible realization of the target that lies
outside the declared natural class. This is derived from the naturalness
judgment and exclusion law, not stored as an additional label.
-/
theorem fine_tuning_exhibits_unnatural_target_realization
    {Model : Type u} {InitialCondition : Type v} {Target : Type w}
    {Mechanism : Type x} {Consequence : Type y}
    (context :
      ExplanationContext
        Model InitialCondition Target Mechanism Consequence)
    (model : Model) (target : Target)
    (fineTuned : context.RequiresFineTunedInitialConditions model target) :
    ∃ initial,
      context.admissible model initial ∧
        context.targetObtains model initial target ∧
          ¬context.natural model initial := by
  obtain ⟨initial, admissible, obtains⟩ := fineTuned.1
  refine ⟨initial, admissible, obtains, ?_⟩
  intro natural
  exact fineTuned.2.2 initial admissible natural obtains

theorem fine_tuning_requires_admissible_natural_baseline
    {Model : Type u} {InitialCondition : Type v} {Target : Type w}
    {Mechanism : Type x} {Consequence : Type y}
    (context :
      ExplanationContext
        Model InitialCondition Target Mechanism Consequence)
    (model : Model) (target : Target)
    (fineTuned : context.RequiresFineTunedInitialConditions model target) :
    ∃ initial,
      context.admissible model initial ∧
        context.natural model initial :=
  fineTuned.2.1

def ExplanationContext.Solves
    {Model : Type u} {InitialCondition : Type v} {Target : Type w}
    {Mechanism : Type x} {Consequence : Type y}
    (context :
      ExplanationContext
        Model InitialCondition Target Mechanism Consequence)
    (mechanism : Mechanism) (model : Model)
    (targets : Target → Prop) : Prop :=
  ∀ initial,
    context.admissible model initial →
      context.mechanismApplies mechanism model initial →
        ∀ target,
          targets target →
            context.mechanismProduces mechanism model initial target

/--
Nonvacuous explanatory success at one declared initial condition. The model
and mechanism must be in scope, at least one target must be selected, and the
mechanism must produce every selected target at that same initial condition.
-/
def ExplanationContext.SolvesAt
    {Model : Type u} {InitialCondition : Type v} {Target : Type w}
    {Mechanism : Type x} {Consequence : Type y}
    (context :
      ExplanationContext
        Model InitialCondition Target Mechanism Consequence)
    (mechanism : Mechanism) (model : Model)
    (initial : InitialCondition) (targets : Target → Prop) : Prop :=
  context.admissible model initial ∧
    context.mechanismApplies mechanism model initial ∧
      (∃ target, targets target) ∧
        ∀ target,
          targets target →
            context.mechanismProduces mechanism model initial target

def ExplanationContext.Viable
    {Model : Type u} {InitialCondition : Type v} {Target : Type w}
    {Mechanism : Type x} {Consequence : Type y}
    (context :
      ExplanationContext
        Model InitialCondition Target Mechanism Consequence)
    (mechanism : Mechanism) (model : Model) : Prop :=
  ∀ initial,
    context.admissible model initial →
      context.mechanismApplies mechanism model initial →
        ∀ consequence,
          context.sideEffect mechanism model initial consequence →
            ¬context.unacceptable model consequence

/--
Viability at one admissible initial condition where the mechanism applies.
Unlike the global conditional `Viable`, this proposition records the selected
scope nonvacuously.
-/
def ExplanationContext.ViableAt
    {Model : Type u} {InitialCondition : Type v} {Target : Type w}
    {Mechanism : Type x} {Consequence : Type y}
    (context :
      ExplanationContext
        Model InitialCondition Target Mechanism Consequence)
    (mechanism : Mechanism) (model : Model)
    (initial : InitialCondition) : Prop :=
  context.admissible model initial ∧
    context.mechanismApplies mechanism model initial ∧
      ∀ consequence,
        context.sideEffect mechanism model initial consequence →
          ¬context.unacceptable model consequence

/--
A witnessed failure of viability at one admissible initial condition where
the mechanism applies. The offending consequence must both occur as a side
effect and be unacceptable in the selected model.
-/
def ExplanationContext.FailsViabilityAt
    {Model : Type u} {InitialCondition : Type v} {Target : Type w}
    {Mechanism : Type x} {Consequence : Type y}
    (context :
      ExplanationContext
        Model InitialCondition Target Mechanism Consequence)
    (mechanism : Mechanism) (model : Model)
    (initial : InitialCondition) : Prop :=
  context.admissible model initial ∧
    context.mechanismApplies mechanism model initial ∧
      ∃ consequence,
        context.sideEffect mechanism model initial consequence ∧
          context.unacceptable model consequence

theorem global_solution_and_nonempty_targets_establish_scoped_solution
    {Model : Type u} {InitialCondition : Type v} {Target : Type w}
    {Mechanism : Type x} {Consequence : Type y}
    (context :
      ExplanationContext
        Model InitialCondition Target Mechanism Consequence)
    (mechanism : Mechanism) (model : Model)
    (initial : InitialCondition) (targets : Target → Prop)
    (solution : context.Solves mechanism model targets)
    (admissible : context.admissible model initial)
    (applies : context.mechanismApplies mechanism model initial)
    (nonempty : ∃ target, targets target) :
    context.SolvesAt mechanism model initial targets :=
  ⟨admissible, applies, nonempty,
    fun target selected =>
      solution initial admissible applies target selected⟩

theorem global_viability_establishes_scoped_viability
    {Model : Type u} {InitialCondition : Type v} {Target : Type w}
    {Mechanism : Type x} {Consequence : Type y}
    (context :
      ExplanationContext
        Model InitialCondition Target Mechanism Consequence)
    (mechanism : Mechanism) (model : Model)
    (initial : InitialCondition)
    (viable : context.Viable mechanism model)
    (admissible : context.admissible model initial)
    (applies : context.mechanismApplies mechanism model initial) :
    context.ViableAt mechanism model initial :=
  ⟨admissible, applies,
    fun consequence sideEffect =>
      viable initial admissible applies consequence sideEffect⟩

theorem unacceptable_side_effect_establishes_scoped_viability_failure
    {Model : Type u} {InitialCondition : Type v} {Target : Type w}
    {Mechanism : Type x} {Consequence : Type y}
    (context :
      ExplanationContext
        Model InitialCondition Target Mechanism Consequence)
    (mechanism : Mechanism) (model : Model)
    (initial : InitialCondition) (consequence : Consequence)
    (admissible : context.admissible model initial)
    (applies : context.mechanismApplies mechanism model initial)
    (sideEffect :
      context.sideEffect mechanism model initial consequence)
    (unacceptable : context.unacceptable model consequence) :
    context.FailsViabilityAt mechanism model initial :=
  ⟨admissible, applies, consequence, sideEffect, unacceptable⟩

theorem scoped_viability_failure_excludes_scoped_viability
    {Model : Type u} {InitialCondition : Type v} {Target : Type w}
    {Mechanism : Type x} {Consequence : Type y}
    (context :
      ExplanationContext
        Model InitialCondition Target Mechanism Consequence)
    (mechanism : Mechanism) (model : Model)
    (initial : InitialCondition)
    (failure : context.FailsViabilityAt mechanism model initial) :
    ¬context.ViableAt mechanism model initial := by
  intro viable
  obtain ⟨consequence, sideEffect, unacceptable⟩ := failure.2.2
  exact (viable.2.2 consequence sideEffect) unacceptable

theorem scoped_viability_failure_refutes_global_viability
    {Model : Type u} {InitialCondition : Type v} {Target : Type w}
    {Mechanism : Type x} {Consequence : Type y}
    (context :
      ExplanationContext
        Model InitialCondition Target Mechanism Consequence)
    (mechanism : Mechanism) (model : Model)
    (initial : InitialCondition)
    (failure : context.FailsViabilityAt mechanism model initial) :
    ¬context.Viable mechanism model := by
  intro viable
  exact scoped_viability_failure_excludes_scoped_viability
    context mechanism model initial failure
      (global_viability_establishes_scoped_viability
        context mechanism model initial viable failure.1 failure.2.1)

theorem solution_and_viability_must_be_established_separately
    {Model : Type u} {InitialCondition : Type v} {Target : Type w}
    {Mechanism : Type x} {Consequence : Type y}
    (context :
      ExplanationContext
        Model InitialCondition Target Mechanism Consequence)
    (mechanism : Mechanism) (model : Model)
    (targets : Target → Prop)
    (solution : context.Solves mechanism model targets)
    (viability : context.Viable mechanism model) :
    context.Solves mechanism model targets ∧
      context.Viable mechanism model :=
  ⟨solution, viability⟩

namespace Countermodels

inductive InitialCondition where
  | generic
  | special
deriving DecidableEq

inductive Target where
  | first
  | second
deriving DecidableEq

inductive Consequence where
  | benign
  | fatal
deriving DecidableEq

def successfulButNonviable :
    ExplanationContext Unit InitialCondition Target Unit Consequence where
  admissible := fun _ _ => True
  natural := fun _ initial => initial = .generic
  targetObtains := fun _ initial _ => initial = .special
  mechanismApplies := fun _ _ _ => True
  mechanismProduces := fun _ _ _ _ => True
  sideEffect := fun _ _ _ consequence => consequence = .fatal
  unacceptable := fun _ consequence => consequence = .fatal

theorem mechanism_solves_both_targets :
    successfulButNonviable.Solves () () (fun _ => True) := by
  intro initial admissible applies target selected
  trivial

theorem mechanism_is_not_viable :
    ¬successfulButNonviable.Viable () () := by
  intro viable
  have acceptable :=
    viable .generic trivial trivial .fatal rfl
  exact acceptable rfl

theorem solving_target_problems_does_not_imply_viability :
    successfulButNonviable.Solves () () (fun _ => True) ∧
      ¬successfulButNonviable.Viable () () :=
  ⟨mechanism_solves_both_targets, mechanism_is_not_viable⟩

theorem successful_mechanism_solves_at_selected_initial :
    successfulButNonviable.SolvesAt
      () () .generic (fun _ => True) := by
  exact
    ⟨trivial, trivial, ⟨.first, trivial⟩,
      fun _target _selected => trivial⟩

theorem successful_mechanism_fails_viability_at_selected_initial :
    successfulButNonviable.FailsViabilityAt () () .generic :=
  ⟨trivial, trivial, .fatal, rfl, rfl⟩

theorem scoped_solution_can_coexist_with_scoped_viability_failure :
    successfulButNonviable.SolvesAt
        () () .generic (fun _ => True) ∧
      successfulButNonviable.FailsViabilityAt () () .generic :=
  ⟨successful_mechanism_solves_at_selected_initial,
    successful_mechanism_fails_viability_at_selected_initial⟩

def selectedInitialOnlySolution :
    ExplanationContext Unit InitialCondition Unit Unit Unit where
  admissible := fun _ _ => True
  natural := fun _ _ => True
  targetObtains := fun _ _ _ => True
  mechanismApplies := fun _ _ _ => True
  mechanismProduces := fun _ _ initial _ => initial = .special
  sideEffect := fun _ _ _ _ => False
  unacceptable := fun _ _ => False

theorem scoped_solution_does_not_establish_global_solution :
    selectedInitialOnlySolution.SolvesAt
        () () .special (fun _ => True) ∧
      ¬selectedInitialOnlySolution.Solves () () (fun _ => True) := by
  constructor
  · exact
      ⟨trivial, trivial, ⟨(), trivial⟩,
        fun _target _selected => rfl⟩
  · intro global
    have produced := global .generic trivial trivial () trivial
    cases produced

def selectedInitialOnlyViability :
    ExplanationContext Unit InitialCondition Unit Unit Unit where
  admissible := fun _ _ => True
  natural := fun _ _ => True
  targetObtains := fun _ _ _ => True
  mechanismApplies := fun _ _ _ => True
  mechanismProduces := fun _ _ _ _ => True
  sideEffect := fun _ _ initial _ => initial = .special
  unacceptable := fun _ _ => True

theorem scoped_viability_does_not_establish_global_viability :
    selectedInitialOnlyViability.ViableAt () () .generic ∧
      ¬selectedInitialOnlyViability.Viable () () := by
  constructor
  · refine ⟨trivial, trivial, ?_⟩
    intro consequence sideEffect unacceptable
    cases sideEffect
  · intro global
    exact (global .special trivial trivial () rfl) trivial

def outputsOutsideDeclaredScope :
    ExplanationContext Unit Unit Unit Unit Unit where
  admissible := fun _ _ => False
  natural := fun _ _ => True
  targetObtains := fun _ _ _ => True
  mechanismApplies := fun _ _ _ => True
  mechanismProduces := fun _ _ _ _ => True
  sideEffect := fun _ _ _ _ => False
  unacceptable := fun _ _ => False

theorem target_outputs_without_admissibility_do_not_establish_scoped_solution :
    (∀ target,
        outputsOutsideDeclaredScope.mechanismProduces () () () target) ∧
      ¬outputsOutsideDeclaredScope.SolvesAt
        () () () (fun _ => True) := by
  constructor
  · intro target
    trivial
  · intro solution
    exact solution.1

theorem empty_target_selection_does_not_establish_scoped_solution :
    ¬selectedInitialOnlySolution.SolvesAt
      () () .special (fun _ => False) := by
  intro solution
  obtain ⟨target, selected⟩ := solution.2.2.1
  exact selected

def fineTuningJudgment
    (naturalJudgment : InitialCondition → Prop) :
    ExplanationContext Unit InitialCondition Unit Unit Unit where
  admissible := fun _ _ => True
  natural := fun _ initial => naturalJudgment initial
  targetObtains := fun _ initial _ => initial = .special
  mechanismApplies := fun _ _ _ => True
  mechanismProduces := fun _ _ _ _ => True
  sideEffect := fun _ _ _ _ => False
  unacceptable := fun _ _ => False

theorem restricted_naturalness_yields_fine_tuning :
    ExplanationContext.RequiresFineTunedInitialConditions
      (fineTuningJudgment fun initial => initial = .generic) () () := by
  constructor
  · exact ⟨.special, trivial, rfl⟩
  · constructor
    · exact ⟨.generic, trivial, rfl⟩
    · intro initial admissible natural obtains
      rw [natural] at obtains
      cases obtains

theorem inclusive_naturalness_rejects_fine_tuning :
    ¬ExplanationContext.RequiresFineTunedInitialConditions
      (fineTuningJudgment fun _ => True) () () := by
  intro fineTuned
  exact fineTuned.2.2 .special trivial trivial rfl

def noNaturalBaseline :
    ExplanationContext Unit Unit Unit Unit Unit where
  admissible := fun _ _ => True
  natural := fun _ _ => False
  targetObtains := fun _ _ _ => True
  mechanismApplies := fun _ _ _ => True
  mechanismProduces := fun _ _ _ _ => True
  sideEffect := fun _ _ _ _ => False
  unacceptable := fun _ _ => False

theorem target_attainment_and_universal_exclusion_without_natural_baseline_do_not_establish_fine_tuning :
    (∃ initial,
        noNaturalBaseline.admissible () initial ∧
          noNaturalBaseline.targetObtains () initial ()) ∧
      (∀ initial,
        noNaturalBaseline.admissible () initial →
          noNaturalBaseline.natural () initial →
            ¬noNaturalBaseline.targetObtains () initial ()) ∧
      ¬noNaturalBaseline.RequiresFineTunedInitialConditions () () := by
  refine ⟨⟨(), trivial, trivial⟩, ?_, ?_⟩
  · intro initial admissible natural
    exact False.elim natural
  · intro fineTuned
    obtain ⟨initial, admissible, natural⟩ := fineTuned.2.1
    exact natural

theorem fine_tuning_is_relative_to_a_naturalness_judgment :
    ExplanationContext.RequiresFineTunedInitialConditions
        (fineTuningJudgment fun initial => initial = .generic) () () ∧
      ¬ExplanationContext.RequiresFineTunedInitialConditions
        (fineTuningJudgment fun _ => True) () () :=
  ⟨restricted_naturalness_yields_fine_tuning,
    inclusive_naturalness_rejects_fine_tuning⟩

end Countermodels

end PhysicsLogic.Philosophy.Explanation
