/-!
# Measurement Context and Value Assignment

Contextuality concerns whether one observable receives one value independently
of the other compatible observables measured with it.  It is not identified
with noncommutativity, nonlocality, or indeterminism.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.Contextuality

universe uObservable uContext uValue uModel

structure ContextualityScenario
    (Observable : Type uObservable) (Context : Type uContext)
    (Value : Type uValue) (Model : Type uModel) where
  availableIn : Observable → Context → Prop
  assignedValue : Model → Observable → Context → Value
  contextConstraint : Context → (Observable → Value) → Prop

variable
  {Observable : Type uObservable} {Context : Type uContext}
  {Value : Type uValue} {Model : Type uModel}

def ContextualityScenario.SatisfiesEveryContext
    (scenario : ContextualityScenario Observable Context Value Model)
    (model : Model) : Prop :=
  ∀ context,
    scenario.contextConstraint context
      (fun observable => scenario.assignedValue model observable context)

def ContextualityScenario.RealizesNoncontextualAssignment
    (scenario : ContextualityScenario Observable Context Value Model)
    (model : Model) (assignment : Observable → Value) : Prop :=
  ∀ observable context,
    scenario.availableIn observable context →
      scenario.assignedValue model observable context =
        assignment observable

def ContextualityScenario.HasNoncontextualModel
    (scenario : ContextualityScenario Observable Context Value Model) : Prop :=
  ∃ model assignment,
    scenario.SatisfiesEveryContext model ∧
      scenario.RealizesNoncontextualAssignment model assignment

def ContextualityScenario.NoGlobalAssignmentSatisfiesConstraints
    (scenario : ContextualityScenario Observable Context Value Model) : Prop :=
  ∀ assignment,
    ¬∀ context, scenario.contextConstraint context assignment

def ContextualityScenario.ConstraintsDependOnlyOnAvailableObservables
    (scenario : ContextualityScenario Observable Context Value Model) : Prop :=
  ∀ context leftAssignment rightAssignment,
    (∀ observable,
      scenario.availableIn observable context →
        leftAssignment observable = rightAssignment observable) →
      scenario.contextConstraint context leftAssignment →
        scenario.contextConstraint context rightAssignment

def ContextualityScenario.ContextualAt
    (scenario : ContextualityScenario Observable Context Value Model)
    (model : Model) (observable : Observable) : Prop :=
  ∃ firstContext secondContext,
    scenario.availableIn observable firstContext ∧
      scenario.availableIn observable secondContext ∧
        scenario.assignedValue model observable firstContext ≠
          scenario.assignedValue model observable secondContext

/-- Every observable occurs in at least one admissible measurement context. -/
def ContextualityScenario.EveryObservableHasAvailableContext
    (scenario : ContextualityScenario Observable Context Value Model) : Prop :=
  ∀ observable, ∃ context, scenario.availableIn observable context

/-- A model assigns the same value whenever an observable is available. -/
def ContextualityScenario.ContextIndependentAt
    (scenario : ContextualityScenario Observable Context Value Model)
    (model : Model) : Prop :=
  ∀ observable firstContext secondContext,
    scenario.availableIn observable firstContext →
      scenario.availableIn observable secondContext →
        scenario.assignedValue model observable firstContext =
          scenario.assignedValue model observable secondContext

/-- Some observable receives unequal values in two contexts where it occurs. -/
def ContextualityScenario.HasContextualValue
    (scenario : ContextualityScenario Observable Context Value Model)
    (model : Model) : Prop :=
  ∃ observable, scenario.ContextualAt model observable

theorem noncontextual_assignment_is_context_independent
    (scenario : ContextualityScenario Observable Context Value Model)
    (model : Model) (assignment : Observable → Value)
    (realizes :
      scenario.RealizesNoncontextualAssignment model assignment) :
    scenario.ContextIndependentAt model := by
  intro observable firstContext secondContext firstAvailable secondAvailable
  exact
    (realizes observable firstContext firstAvailable).trans
      (realizes observable secondContext secondAvailable).symm

theorem contextual_value_iff_not_context_independent
    (scenario : ContextualityScenario Observable Context Value Model)
    (model : Model) :
    scenario.HasContextualValue model ↔
      ¬scenario.ContextIndependentAt model := by
  classical
  constructor
  · rintro
      ⟨observable, firstContext, secondContext,
        firstAvailable, secondAvailable, differs⟩ independent
    exact
      differs
        (independent observable firstContext secondContext
          firstAvailable secondAvailable)
  · intro notIndependent
    apply Classical.byContradiction
    intro noContextualValue
    apply notIndependent
    intro observable firstContext secondContext
      firstAvailable secondAvailable
    apply Classical.byContradiction
    intro differs
    exact noContextualValue
      ⟨observable, firstContext, secondContext,
        firstAvailable, secondAvailable, differs⟩

theorem context_independence_and_coverage_supply_noncontextual_assignment
    (scenario : ContextualityScenario Observable Context Value Model)
    (model : Model)
    (coverage : scenario.EveryObservableHasAvailableContext)
    (independent : scenario.ContextIndependentAt model) :
    ∃ assignment,
      scenario.RealizesNoncontextualAssignment model assignment := by
  let referenceContext : Observable → Context :=
    fun observable => Classical.choose (coverage observable)
  have referenceAvailable :
      ∀ observable,
        scenario.availableIn observable (referenceContext observable) :=
    fun observable => Classical.choose_spec (coverage observable)
  refine
    ⟨fun observable =>
        scenario.assignedValue model observable
          (referenceContext observable), ?_⟩
  intro observable context available
  exact
    independent observable context (referenceContext observable)
      available (referenceAvailable observable)

theorem contextual_obstruction_excludes_noncontextual_model
    (scenario : ContextualityScenario Observable Context Value Model)
    (extensional :
      scenario.ConstraintsDependOnlyOnAvailableObservables)
    (obstruction : scenario.NoGlobalAssignmentSatisfiesConstraints) :
    ¬scenario.HasNoncontextualModel := by
  intro noncontextual
  obtain ⟨model, assignment, satisfies, realizes⟩ := noncontextual
  apply obstruction assignment
  intro context
  exact
    extensional context
      (fun observable => scenario.assignedValue model observable context)
      assignment
      (fun observable available =>
        realizes observable context available)
      (satisfies context)

/--
A global obstruction has an observable contextuality consequence only after
the candidate model satisfies every local context and every observable occurs
in at least one context. The conclusion contains the explicit observable and
two available contexts whose assigned values differ.
-/
theorem contextual_obstruction_forces_contextual_value_in_satisfying_model
    (scenario : ContextualityScenario Observable Context Value Model)
    (coverage : scenario.EveryObservableHasAvailableContext)
    (extensional :
      scenario.ConstraintsDependOnlyOnAvailableObservables)
    (obstruction : scenario.NoGlobalAssignmentSatisfiesConstraints)
    (model : Model)
    (satisfies : scenario.SatisfiesEveryContext model) :
    scenario.HasContextualValue model := by
  classical
  have noNoncontextualModel : ¬scenario.HasNoncontextualModel :=
    contextual_obstruction_excludes_noncontextual_model
      scenario extensional obstruction
  apply Classical.byContradiction
  intro noContextualValue
  have independent : scenario.ContextIndependentAt model := by
    apply Classical.byContradiction
    intro notIndependent
    exact
      noContextualValue
        ((contextual_value_iff_not_context_independent scenario model).2
          notIndependent)
  obtain ⟨assignment, realizes⟩ :=
    context_independence_and_coverage_supply_noncontextual_assignment
      scenario model coverage independent
  exact noNoncontextualModel ⟨model, assignment, satisfies, realizes⟩

namespace Countermodels

inductive TestObservable where
  | first
  | second
  | third
  | control
deriving DecidableEq

inductive TestContext where
  | firstSecond
  | secondThird
  | firstThird
  | controlSetup
deriving DecidableEq

inductive TestValue where
  | even
  | odd
  | control
deriving DecidableEq

inductive TestModel where
  | selected
  | control
deriving DecidableEq

def parityScenario :
    ContextualityScenario TestObservable TestContext TestValue TestModel where
  availableIn
    | .first, .firstSecond => True
    | .second, .firstSecond => True
    | .second, .secondThird => True
    | .third, .secondThird => True
    | .first, .firstThird => True
    | .third, .firstThird => True
    | .control, .controlSetup => True
    | _, _ => False
  assignedValue
    | .selected, .third, .firstThird => .odd
    | _, .control, .controlSetup => .control
    | _, _, _ => .even
  contextConstraint
    | .firstSecond, assignment =>
        assignment .first = assignment .second
    | .secondThird, assignment =>
        assignment .second = assignment .third
    | .firstThird, assignment =>
        assignment .first ≠ assignment .third
    | .controlSetup, assignment =>
        assignment .control = .control

theorem local_context_constraints_are_satisfied :
    parityScenario.SatisfiesEveryContext .selected := by
  intro context
  cases context
  · rfl
  · rfl
  · intro equality
    cases equality
  · rfl

theorem no_global_assignment_satisfies_parity_constraints :
    parityScenario.NoGlobalAssignmentSatisfiesConstraints := by
  intro assignment allContexts
  have firstSecond := allContexts .firstSecond
  have secondThird := allContexts .secondThird
  have firstThird := allContexts .firstThird
  exact firstThird (firstSecond.trans secondThird)

theorem parity_constraints_depend_only_on_available_observables :
    parityScenario.ConstraintsDependOnlyOnAvailableObservables := by
  intro context leftAssignment rightAssignment agreement constraint
  cases context with
  | firstSecond =>
      exact
        (agreement .first trivial).symm.trans
          (constraint.trans (agreement .second trivial))
  | secondThird =>
      exact
        (agreement .second trivial).symm.trans
          (constraint.trans (agreement .third trivial))
  | firstThird =>
      intro equality
      apply constraint
      exact
        (agreement .first trivial).trans
          (equality.trans (agreement .third trivial).symm)
  | controlSetup =>
      exact (agreement .control trivial).symm.trans constraint

theorem local_model_is_contextual_for_third_observable :
    parityScenario.ContextualAt .selected .third := by
  refine ⟨.secondThird, .firstThird, trivial, trivial, ?_⟩
  intro equality
  cases equality

theorem satisfying_each_context_does_not_yield_noncontextual_values :
    parityScenario.SatisfiesEveryContext .selected ∧
      parityScenario.ContextualAt .selected .third ∧
      ¬parityScenario.HasNoncontextualModel :=
  ⟨local_context_constraints_are_satisfied,
    local_model_is_contextual_for_third_observable,
    contextual_obstruction_excludes_noncontextual_model
      parityScenario
      parity_constraints_depend_only_on_available_observables
      no_global_assignment_satisfies_parity_constraints⟩

theorem parity_obstruction_forces_an_explicit_contextual_value :
    parityScenario.HasContextualValue .selected :=
  ⟨.third, local_model_is_contextual_for_third_observable⟩

theorem parity_roles_distinguish_observables_contexts_values_models_and_control :
    parityScenario.availableIn .first .firstSecond ∧
      parityScenario.availableIn .second .firstSecond ∧
      parityScenario.availableIn .third .firstThird ∧
      ¬parityScenario.availableIn .third .firstSecond ∧
      parityScenario.assignedValue .selected .third .secondThird = .even ∧
      parityScenario.assignedValue .selected .third .firstThird = .odd ∧
      parityScenario.assignedValue .control .third .firstThird = .even ∧
      parityScenario.availableIn .control .controlSetup ∧
      parityScenario.assignedValue .selected .control .controlSetup = .control ∧
      parityScenario.contextConstraint .controlSetup
        (fun observable =>
          parityScenario.assignedValue .control observable .controlSetup) := by
  simp [parityScenario]

/--
Without observable coverage, failure of a global assignment can be vacuous:
the value type itself may have no element from which to form an assignment.
-/
def uncoveredEmptyValueScenario :
    ContextualityScenario Unit Empty Empty Unit where
  availableIn := fun _ context => Empty.elim context
  assignedValue := fun _ _ context => Empty.elim context
  contextConstraint := fun context _ => Empty.elim context

theorem uncovered_scenario_satisfies_every_context :
    uncoveredEmptyValueScenario.SatisfiesEveryContext () := by
  intro context
  exact Empty.elim context

theorem uncovered_constraints_are_extensional :
    uncoveredEmptyValueScenario.ConstraintsDependOnlyOnAvailableObservables := by
  intro context
  exact Empty.elim context

theorem uncovered_scenario_has_a_global_assignment_obstruction :
    uncoveredEmptyValueScenario.NoGlobalAssignmentSatisfiesConstraints := by
  intro assignment
  exact Empty.elim (assignment ())

theorem uncovered_scenario_has_no_observable_coverage :
    ¬uncoveredEmptyValueScenario.EveryObservableHasAvailableContext := by
  intro coverage
  obtain ⟨context, _available⟩ := coverage ()
  exact Empty.elim context

theorem uncovered_scenario_has_no_contextual_value :
    ¬uncoveredEmptyValueScenario.HasContextualValue () := by
  rintro ⟨_observable, firstContext, _secondContext, _firstAvailable,
    _secondAvailable, _differs⟩
  exact Empty.elim firstContext

theorem obstruction_without_observable_coverage_has_no_contextual_witness :
    uncoveredEmptyValueScenario.SatisfiesEveryContext () ∧
      uncoveredEmptyValueScenario.ConstraintsDependOnlyOnAvailableObservables ∧
      uncoveredEmptyValueScenario.NoGlobalAssignmentSatisfiesConstraints ∧
      ¬uncoveredEmptyValueScenario.EveryObservableHasAvailableContext ∧
      ¬uncoveredEmptyValueScenario.HasContextualValue () :=
  ⟨uncovered_scenario_satisfies_every_context,
    uncovered_constraints_are_extensional,
    uncovered_scenario_has_a_global_assignment_obstruction,
    uncovered_scenario_has_no_observable_coverage,
    uncovered_scenario_has_no_contextual_value⟩

theorem empty_value_obstruction_retains_independent_populated_parity_control :
    uncoveredEmptyValueScenario.NoGlobalAssignmentSatisfiesConstraints ∧
      ¬uncoveredEmptyValueScenario.EveryObservableHasAvailableContext ∧
      parityScenario.SatisfiesEveryContext .selected ∧
      parityScenario.HasContextualValue .selected ∧
      parityScenario.availableIn .control .controlSetup ∧
      parityScenario.assignedValue
        .selected .control .controlSetup = .control :=
  ⟨uncovered_scenario_has_a_global_assignment_obstruction,
    uncovered_scenario_has_no_observable_coverage,
    local_context_constraints_are_satisfied,
    parity_obstruction_forces_an_explicit_contextual_value,
    trivial, rfl⟩

end Countermodels

end PhysicsLogic.Paradigm.Contextuality
