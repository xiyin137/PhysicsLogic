/-!
# Fine Tuning, Explanatory Success, and Viability

Fine tuning, production of selected targets, and avoidance of unacceptable
side effects are independent logical contracts. They share types where useful,
but no paper or framework must supply relations belonging to another contract.
-/

set_option autoImplicit false

namespace PhysicsLogic.Philosophy.Explanation

universe u v w x y

/-- Naturalness-relative fine tuning of initial conditions for one model. -/
structure FineTuningContext
    (Model : Type u) (InitialCondition : Type v) (Target : Type w) where
  admissible : Model → InitialCondition → Prop
  natural : Model → InitialCondition → Prop
  targetObtains : Model → InitialCondition → Target → Prop

def FineTuningContext.RequiresFineTunedInitialConditions
    {Model : Type u} {InitialCondition : Type v} {Target : Type w}
    (context : FineTuningContext Model InitialCondition Target)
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
outside the declared natural class. This is derived rather than stored.
-/
theorem fine_tuning_exhibits_unnatural_target_realization
    {Model : Type u} {InitialCondition : Type v} {Target : Type w}
    (context : FineTuningContext Model InitialCondition Target)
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
    (context : FineTuningContext Model InitialCondition Target)
    (model : Model) (target : Target)
    (fineTuned : context.RequiresFineTunedInitialConditions model target) :
    ∃ initial,
      context.admissible model initial ∧
        context.natural model initial :=
  fineTuned.2.1

/-- The exact scope shared by target-production and viability questions. -/
structure MechanismScopeContext
    (Model : Type u) (InitialCondition : Type v) (Mechanism : Type x) where
  admissible : Model → InitialCondition → Prop
  mechanismApplies : Mechanism → Model → InitialCondition → Prop

/-- A mechanism produces targets within a declared scope. -/
structure MechanismSolutionContext
    (Model : Type u) (InitialCondition : Type v)
    (Target : Type w) (Mechanism : Type x)
    extends MechanismScopeContext Model InitialCondition Mechanism where
  mechanismProduces :
    Mechanism → Model → InitialCondition → Target → Prop

def MechanismSolutionContext.Solves
    {Model : Type u} {InitialCondition : Type v}
    {Target : Type w} {Mechanism : Type x}
    (context :
      MechanismSolutionContext Model InitialCondition Target Mechanism)
    (mechanism : Mechanism) (model : Model)
    (targets : Target → Prop) : Prop :=
  ∀ initial,
    context.admissible model initial →
      context.mechanismApplies mechanism model initial →
        ∀ target,
          targets target →
            context.mechanismProduces mechanism model initial target

/-- Nonvacuous success at one selected admissible initial condition. -/
def MechanismSolutionContext.SolvesAt
    {Model : Type u} {InitialCondition : Type v}
    {Target : Type w} {Mechanism : Type x}
    (context :
      MechanismSolutionContext Model InitialCondition Target Mechanism)
    (mechanism : Mechanism) (model : Model)
    (initial : InitialCondition) (targets : Target → Prop) : Prop :=
  context.admissible model initial ∧
    context.mechanismApplies mechanism model initial ∧
      (∃ target, targets target) ∧
        ∀ target,
          targets target →
            context.mechanismProduces mechanism model initial target

/-- A mechanism's side effects are judged against explicit acceptability. -/
structure MechanismViabilityContext
    (Model : Type u) (InitialCondition : Type v)
    (Mechanism : Type x) (Consequence : Type y)
    extends MechanismScopeContext Model InitialCondition Mechanism where
  sideEffect :
    Mechanism → Model → InitialCondition → Consequence → Prop
  unacceptable : Model → Consequence → Prop

def MechanismViabilityContext.Viable
    {Model : Type u} {InitialCondition : Type v}
    {Mechanism : Type x} {Consequence : Type y}
    (context :
      MechanismViabilityContext Model InitialCondition Mechanism Consequence)
    (mechanism : Mechanism) (model : Model) : Prop :=
  ∀ initial,
    context.admissible model initial →
      context.mechanismApplies mechanism model initial →
        ∀ consequence,
          context.sideEffect mechanism model initial consequence →
            ¬context.unacceptable model consequence

/-- Viability at one selected admissible initial condition. -/
def MechanismViabilityContext.ViableAt
    {Model : Type u} {InitialCondition : Type v}
    {Mechanism : Type x} {Consequence : Type y}
    (context :
      MechanismViabilityContext Model InitialCondition Mechanism Consequence)
    (mechanism : Mechanism) (model : Model)
    (initial : InitialCondition) : Prop :=
  context.admissible model initial ∧
    context.mechanismApplies mechanism model initial ∧
      ∀ consequence,
        context.sideEffect mechanism model initial consequence →
          ¬context.unacceptable model consequence

/-- A witnessed unacceptable side effect at one selected initial condition. -/
def MechanismViabilityContext.FailsViabilityAt
    {Model : Type u} {InitialCondition : Type v}
    {Mechanism : Type x} {Consequence : Type y}
    (context :
      MechanismViabilityContext Model InitialCondition Mechanism Consequence)
    (mechanism : Mechanism) (model : Model)
    (initial : InitialCondition) : Prop :=
  context.admissible model initial ∧
    context.mechanismApplies mechanism model initial ∧
      ∃ consequence,
        context.sideEffect mechanism model initial consequence ∧
          context.unacceptable model consequence

theorem global_solution_and_nonempty_targets_establish_scoped_solution
    {Model : Type u} {InitialCondition : Type v}
    {Target : Type w} {Mechanism : Type x}
    (context :
      MechanismSolutionContext Model InitialCondition Target Mechanism)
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
    {Model : Type u} {InitialCondition : Type v}
    {Mechanism : Type x} {Consequence : Type y}
    (context :
      MechanismViabilityContext Model InitialCondition Mechanism Consequence)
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
    {Model : Type u} {InitialCondition : Type v}
    {Mechanism : Type x} {Consequence : Type y}
    (context :
      MechanismViabilityContext Model InitialCondition Mechanism Consequence)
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
    {Model : Type u} {InitialCondition : Type v}
    {Mechanism : Type x} {Consequence : Type y}
    (context :
      MechanismViabilityContext Model InitialCondition Mechanism Consequence)
    (mechanism : Mechanism) (model : Model)
    (initial : InitialCondition)
    (failure : context.FailsViabilityAt mechanism model initial) :
    ¬context.ViableAt mechanism model initial := by
  intro viable
  obtain ⟨consequence, sideEffect, unacceptable⟩ := failure.2.2
  exact (viable.2.2 consequence sideEffect) unacceptable

theorem scoped_viability_failure_refutes_global_viability
    {Model : Type u} {InitialCondition : Type v}
    {Mechanism : Type x} {Consequence : Type y}
    (context :
      MechanismViabilityContext Model InitialCondition Mechanism Consequence)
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
    {Model : Type u} {InitialCondition : Type v}
    {Target : Type w} {Mechanism : Type x} {Consequence : Type y}
    (solutionContext :
      MechanismSolutionContext Model InitialCondition Target Mechanism)
    (viabilityContext :
      MechanismViabilityContext Model InitialCondition Mechanism Consequence)
    (mechanism : Mechanism) (model : Model)
    (targets : Target → Prop)
    (solution : solutionContext.Solves mechanism model targets)
    (viability : viabilityContext.Viable mechanism model) :
    solutionContext.Solves mechanism model targets ∧
      viabilityContext.Viable mechanism model :=
  ⟨solution, viability⟩

namespace Countermodels

inductive TestModel where
  | selected
  | control
deriving DecidableEq

inductive TestMechanism where
  | effective
  | control
deriving DecidableEq

inductive InitialCondition where
  | generic
  | special
  | control
deriving DecidableEq

inductive Target where
  | first
  | second
  | control
deriving DecidableEq

inductive Consequence where
  | benign
  | fatal
deriving DecidableEq

def selectedTargets (target : Target) : Prop :=
  target = .first ∨ target = .second

def commonMechanismScope :
    MechanismScopeContext TestModel InitialCondition TestMechanism where
  admissible
    | .selected, .generic => True
    | .selected, .special => True
    | .control, .control => True
    | _, _ => False
  mechanismApplies
    | .effective, .selected, .generic => True
    | .effective, .selected, .special => True
    | .control, .control, .control => True
    | _, _, _ => False

def successfulSolution :
    MechanismSolutionContext
      TestModel InitialCondition Target TestMechanism where
  toMechanismScopeContext := commonMechanismScope
  mechanismProduces
    | .effective, .selected, .generic, .first => True
    | .effective, .selected, .generic, .second => True
    | .effective, .selected, .special, .first => True
    | .effective, .selected, .special, .second => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False

def nonviableMechanism :
    MechanismViabilityContext
      TestModel InitialCondition TestMechanism Consequence where
  toMechanismScopeContext := commonMechanismScope
  sideEffect
    | .effective, .selected, .generic, .fatal => True
    | .effective, .selected, .special, .fatal => True
    | .control, .control, .control, .benign => True
    | _, _, _, _ => False
  unacceptable
    | .selected, .fatal => True
    | _, _ => False

theorem mechanism_roles_distinguish_models_targets_and_consequences :
    commonMechanismScope.admissible .selected .generic ∧
      commonMechanismScope.admissible .selected .special ∧
      commonMechanismScope.admissible .control .control ∧
      ¬commonMechanismScope.admissible .selected .control ∧
      commonMechanismScope.mechanismApplies
        .effective .selected .generic ∧
      ¬commonMechanismScope.mechanismApplies
        .control .selected .generic ∧
      successfulSolution.mechanismProduces
        .effective .selected .generic .first ∧
      successfulSolution.mechanismProduces
        .effective .selected .generic .second ∧
      ¬successfulSolution.mechanismProduces
        .effective .selected .generic .control ∧
      successfulSolution.mechanismProduces
        .control .control .control .control ∧
      nonviableMechanism.sideEffect
        .effective .selected .generic .fatal ∧
      ¬nonviableMechanism.sideEffect
        .effective .selected .generic .benign ∧
      nonviableMechanism.unacceptable .selected .fatal ∧
      ¬nonviableMechanism.unacceptable .selected .benign ∧
      nonviableMechanism.sideEffect
        .control .control .control .benign ∧
      ¬nonviableMechanism.unacceptable .control .benign := by
  simp [commonMechanismScope, successfulSolution, nonviableMechanism]

theorem mechanism_solves_both_targets :
    successfulSolution.Solves .effective .selected selectedTargets := by
  intro initial admissible applies target selected
  cases initial <;> cases target <;>
    simp [successfulSolution, commonMechanismScope, selectedTargets] at *

theorem mechanism_is_not_viable :
    ¬nonviableMechanism.Viable .effective .selected := by
  intro viable
  have acceptable := viable .generic trivial trivial .fatal trivial
  exact acceptable trivial

theorem solving_target_problems_does_not_imply_viability :
    successfulSolution.Solves .effective .selected selectedTargets ∧
      ¬nonviableMechanism.Viable .effective .selected :=
  ⟨mechanism_solves_both_targets, mechanism_is_not_viable⟩

theorem successful_mechanism_solves_at_selected_initial :
    successfulSolution.SolvesAt
      .effective .selected .generic selectedTargets := by
  refine ⟨trivial, trivial, ⟨.first, Or.inl rfl⟩, ?_⟩
  intro target selected
  cases target <;> simp [selectedTargets, successfulSolution] at *

theorem successful_mechanism_fails_viability_at_selected_initial :
    nonviableMechanism.FailsViabilityAt
      .effective .selected .generic :=
  ⟨trivial, trivial, .fatal, trivial, trivial⟩

theorem scoped_solution_can_coexist_with_scoped_viability_failure :
    successfulSolution.SolvesAt
        .effective .selected .generic selectedTargets ∧
      nonviableMechanism.FailsViabilityAt
        .effective .selected .generic :=
  ⟨successful_mechanism_solves_at_selected_initial,
    successful_mechanism_fails_viability_at_selected_initial⟩

def unsuccessfulSolution :
    MechanismSolutionContext
      TestModel InitialCondition Target TestMechanism where
  toMechanismScopeContext := commonMechanismScope
  mechanismProduces
    | .control, .control, .control, .control => True
    | _, _, _, _ => False

def viableMechanism :
    MechanismViabilityContext
      TestModel InitialCondition TestMechanism Consequence where
  toMechanismScopeContext := commonMechanismScope
  sideEffect
    | .effective, .selected, .generic, .benign => True
    | .effective, .selected, .special, .benign => True
    | .control, .control, .control, .benign => True
    | _, _, _, _ => False
  unacceptable := nonviableMechanism.unacceptable

theorem viable_mechanism_retains_actual_benign_control_effects :
    viableMechanism.sideEffect .effective .selected .generic .benign ∧
      ¬viableMechanism.unacceptable .selected .benign ∧
      viableMechanism.sideEffect .control .control .control .benign ∧
      unsuccessfulSolution.mechanismProduces
        .control .control .control .control ∧
      ¬unsuccessfulSolution.mechanismProduces
        .effective .selected .generic .first := by
  simp [viableMechanism, unsuccessfulSolution, nonviableMechanism]

theorem viability_does_not_imply_solution :
    viableMechanism.Viable .effective .selected ∧
      ¬unsuccessfulSolution.Solves
        .effective .selected selectedTargets := by
  constructor
  · intro initial admissible applies consequence sideEffect
    cases initial <;> cases consequence <;>
      simp [viableMechanism, commonMechanismScope,
        nonviableMechanism] at *
  · intro solution
    exact solution .generic trivial trivial .first (Or.inl rfl)

def selectedInitialOnlySolution :
    MechanismSolutionContext
      TestModel InitialCondition Target TestMechanism where
  toMechanismScopeContext := commonMechanismScope
  mechanismProduces
    | .effective, .selected, .special, .first => True
    | .effective, .selected, .special, .second => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False

theorem scoped_solution_does_not_establish_global_solution :
    selectedInitialOnlySolution.SolvesAt
        .effective .selected .special selectedTargets ∧
      ¬selectedInitialOnlySolution.Solves
        .effective .selected selectedTargets := by
  constructor
  · refine ⟨trivial, trivial, ⟨.first, Or.inl rfl⟩, ?_⟩
    intro target selected
    cases target <;>
      simp [selectedInitialOnlySolution, selectedTargets] at *
  · intro global
    exact global .generic trivial trivial .first (Or.inl rfl)

def selectedInitialOnlyViability :
    MechanismViabilityContext
      TestModel InitialCondition TestMechanism Consequence where
  toMechanismScopeContext := commonMechanismScope
  sideEffect
    | .effective, .selected, .special, .fatal => True
    | .control, .control, .control, .benign => True
    | _, _, _, _ => False
  unacceptable := nonviableMechanism.unacceptable

theorem scoped_viability_does_not_establish_global_viability :
    selectedInitialOnlyViability.ViableAt
        .effective .selected .generic ∧
      ¬selectedInitialOnlyViability.Viable
        .effective .selected := by
  constructor
  · refine ⟨trivial, trivial, ?_⟩
    intro consequence sideEffect unacceptable
    cases consequence <;>
      simp [selectedInitialOnlyViability, nonviableMechanism] at sideEffect
  · intro global
    exact (global .special trivial trivial .fatal trivial) trivial

def outputsOutsideDeclaredScope :
    MechanismSolutionContext
      TestModel InitialCondition Target TestMechanism where
  admissible
    | .control, .control => True
    | _, _ => False
  mechanismApplies
    | .effective, .selected, .special => True
    | .control, .control, .control => True
    | _, _, _ => False
  mechanismProduces
    | .effective, .selected, .special, .first => True
    | .effective, .selected, .special, .second => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False

theorem excluded_selected_scope_retains_a_control_explanation :
    ¬outputsOutsideDeclaredScope.admissible .selected .special ∧
      outputsOutsideDeclaredScope.admissible .control .control ∧
      outputsOutsideDeclaredScope.mechanismApplies
        .control .control .control ∧
      outputsOutsideDeclaredScope.mechanismProduces
        .control .control .control .control ∧
      outputsOutsideDeclaredScope.SolvesAt
        .control .control .control (fun target => target = .control) := by
  simp [outputsOutsideDeclaredScope, MechanismSolutionContext.SolvesAt]

theorem target_outputs_without_admissibility_do_not_establish_scoped_solution :
    (∀ target,
        selectedTargets target →
          outputsOutsideDeclaredScope.mechanismProduces
            .effective .selected .special target) ∧
      ¬outputsOutsideDeclaredScope.SolvesAt
        .effective .selected .special selectedTargets := by
  constructor
  · intro target selected
    cases target <;>
      simp [selectedTargets, outputsOutsideDeclaredScope] at *
  · intro solution
    exact solution.1

theorem empty_target_selection_does_not_establish_scoped_solution :
    ¬selectedInitialOnlySolution.SolvesAt
      .effective .selected .special (fun _ => False) := by
  intro solution
  obtain ⟨target, selected⟩ := solution.2.2.1
  exact selected

def fineTuningJudgment
    (naturalJudgment : InitialCondition → Prop) :
    FineTuningContext TestModel InitialCondition Target where
  admissible := commonMechanismScope.admissible
  natural
    | .selected, initial => naturalJudgment initial
    | .control, .control => True
    | _, _ => False
  targetObtains
    | .selected, .special, .first => True
    | .control, .control, .control => True
    | _, _, _ => False

theorem fine_tuning_roles_distinguish_natural_baselines_targets_and_control :
    (fineTuningJudgment fun initial => initial = .generic).natural
        .selected .generic ∧
      ¬(fineTuningJudgment fun initial => initial = .generic).natural
        .selected .special ∧
      (fineTuningJudgment fun initial => initial = .generic).targetObtains
        .selected .special .first ∧
      ¬(fineTuningJudgment fun initial => initial = .generic).targetObtains
        .selected .generic .first ∧
      (fineTuningJudgment fun initial => initial = .generic).natural
        .control .control ∧
      (fineTuningJudgment fun initial => initial = .generic).targetObtains
        .control .control .control := by
  simp [fineTuningJudgment]

theorem restricted_naturalness_yields_fine_tuning :
    FineTuningContext.RequiresFineTunedInitialConditions
      (fineTuningJudgment fun initial => initial = .generic)
        .selected .first := by
  constructor
  · exact ⟨.special, trivial, trivial⟩
  · constructor
    · exact ⟨.generic, trivial, rfl⟩
    · intro initial admissible natural obtains
      rw [natural] at obtains
      exact obtains

theorem inclusive_naturalness_rejects_fine_tuning :
    ¬FineTuningContext.RequiresFineTunedInitialConditions
      (fineTuningJudgment fun _ => True) .selected .first := by
  intro fineTuned
  exact fineTuned.2.2 .special trivial trivial trivial

def noNaturalBaseline :
    FineTuningContext TestModel InitialCondition Target where
  admissible
    | .selected, .special => True
    | .control, .control => True
    | _, _ => False
  natural
    | .control, .control => True
    | _, _ => False
  targetObtains
    | .selected, .special, .first => True
    | .control, .control, .control => True
    | _, _, _ => False

theorem missing_selected_natural_baseline_retains_natural_control :
    noNaturalBaseline.admissible .selected .special ∧
      noNaturalBaseline.targetObtains .selected .special .first ∧
      ¬noNaturalBaseline.natural .selected .special ∧
      noNaturalBaseline.admissible .control .control ∧
      noNaturalBaseline.natural .control .control ∧
      noNaturalBaseline.targetObtains .control .control .control := by
  simp [noNaturalBaseline]

theorem target_attainment_and_universal_exclusion_without_natural_baseline_do_not_establish_fine_tuning :
    (∃ initial,
        noNaturalBaseline.admissible .selected initial ∧
          noNaturalBaseline.targetObtains .selected initial .first) ∧
      (∀ initial,
        noNaturalBaseline.admissible .selected initial →
          noNaturalBaseline.natural .selected initial →
            ¬noNaturalBaseline.targetObtains
              .selected initial .first) ∧
      ¬noNaturalBaseline.RequiresFineTunedInitialConditions
        .selected .first := by
  refine ⟨⟨.special, trivial, trivial⟩, ?_, ?_⟩
  · intro initial admissible natural
    exact False.elim natural
  · intro fineTuned
    obtain ⟨initial, admissible, natural⟩ := fineTuned.2.1
    exact natural

theorem fine_tuning_is_relative_to_a_naturalness_judgment :
    FineTuningContext.RequiresFineTunedInitialConditions
        (fineTuningJudgment fun initial => initial = .generic)
          .selected .first ∧
      ¬FineTuningContext.RequiresFineTunedInitialConditions
        (fineTuningJudgment fun _ => True) .selected .first :=
  ⟨restricted_naturalness_yields_fine_tuning,
    inclusive_naturalness_rejects_fine_tuning⟩

end Countermodels

end PhysicsLogic.Philosophy.Explanation
