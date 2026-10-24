/-!
# Scoped Dimensional Form Selection

Dimensional reasoning in physics starts only after a physical argument has
selected the quantities and constraints relevant to a problem. It can then
support a functional form within that scope without fixing its dimensionless
coefficient, proving uniqueness among every conceivable form, or establishing
the resulting expression as a physical law.

The context below is neutral about units, dimension groups, numerical values,
and the physical content of a candidate form. Paper-local calculations supply
those meanings.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.DimensionalAnalysis

universe uProblem uForm uInput uConstraint uCoefficient uRegime

/-- Proof-free relation families for one dimensional-form problem. -/
structure DimensionalFormContext
    (Problem : Type uProblem) (Form : Type uForm) (Input : Type uInput)
    (Constraint : Type uConstraint) (Coefficient : Type uCoefficient)
    (Regime : Type uRegime) where
  formInDeclaredFamilyAt : Form -> Problem -> Regime -> Prop
  inputRelevantAt : Input -> Problem -> Regime -> Prop
  selectedInputsSufficientAt :
    (Input -> Prop) -> Problem -> Regime -> Prop
  formDimensionallyAdmissibleAt :
    Form -> (Input -> Prop) -> Problem -> Regime -> Prop
  constraintRelevantAt : Constraint -> Problem -> Regime -> Prop
  constraintSupportsFormAt :
    Constraint -> Form -> Problem -> Regime -> Prop
  coefficientAdmissibleAt :
    Coefficient -> Form -> Problem -> Regime -> Prop
  coefficientUnderdeterminedByDimensionalRouteAt :
    Coefficient -> Form -> Problem -> Regime -> Prop
  normalizedFormPhysicallyEstablishedAt :
    Coefficient -> Form -> Problem -> Regime -> Prop

namespace DimensionalFormContext

variable
  {Problem : Type uProblem} {Form : Type uForm} {Input : Type uInput}
  {Constraint : Type uConstraint} {Coefficient : Type uCoefficient}
  {Regime : Type uRegime}

/-- A selected input family is nonempty and each selected input is relevant. -/
def SelectedInputFamilyAt
    (context :
      DimensionalFormContext Problem Form Input Constraint Coefficient Regime)
    (selectedInputs : Input -> Prop) (problem : Problem)
    (regime : Regime) : Prop :=
  (exists input, selectedInputs input) /\
    forall input,
      selectedInputs input -> context.inputRelevantAt input problem regime

/-- The selected inputs include every input independently declared relevant. -/
def SelectionCoversEveryRelevantInputAt
    (context :
      DimensionalFormContext Problem Form Input Constraint Coefficient Regime)
    (selectedInputs : Input -> Prop) (problem : Problem)
    (regime : Regime) : Prop :=
  forall input,
    context.inputRelevantAt input problem regime -> selectedInputs input

/--
A selected constraint family is nonempty and each selected constraint is
relevant to the declared problem and regime.
-/
def SelectedConstraintFamilyAt
    (context :
      DimensionalFormContext Problem Form Input Constraint Coefficient Regime)
    (selectedConstraints : Constraint -> Prop) (problem : Problem)
    (regime : Regime) : Prop :=
  (exists constraint, selectedConstraints constraint) /\
    forall constraint,
      selectedConstraints constraint ->
        context.constraintRelevantAt constraint problem regime

/-- Every constraint in the selected nonempty family supports the form. -/
def SelectedConstraintsSupportFormAt
    (context :
      DimensionalFormContext Problem Form Input Constraint Coefficient Regime)
    (form : Form) (selectedConstraints : Constraint -> Prop)
    (problem : Problem) (regime : Regime) : Prop :=
  context.SelectedConstraintFamilyAt selectedConstraints problem regime /\
    forall constraint,
      selectedConstraints constraint ->
        context.constraintSupportsFormAt constraint form problem regime

/-- Every constraint declared relevant to the problem supports the form. -/
def EveryRelevantConstraintSupportsFormAt
    (context :
      DimensionalFormContext Problem Form Input Constraint Coefficient Regime)
    (form : Form) (problem : Problem) (regime : Regime) : Prop :=
  forall constraint,
    context.constraintRelevantAt constraint problem regime ->
      context.constraintSupportsFormAt constraint form problem regime

/-- The selected constraints cover every constraint declared relevant. -/
def SelectionCoversEveryRelevantConstraintAt
    (context :
      DimensionalFormContext Problem Form Input Constraint Coefficient Regime)
    (selectedConstraints : Constraint -> Prop) (problem : Problem)
    (regime : Regime) : Prop :=
  forall constraint,
    context.constraintRelevantAt constraint problem regime ->
      selectedConstraints constraint

/--
A scoped dimensional result records the declared candidate family, a
nonempty sufficient input family, dimensional admissibility, and support from
a nonempty selected constraint family.
-/
def ScopedDimensionalFormAt
    (context :
      DimensionalFormContext Problem Form Input Constraint Coefficient Regime)
    (form : Form) (selectedInputs : Input -> Prop)
    (selectedConstraints : Constraint -> Prop) (problem : Problem)
    (regime : Regime) : Prop :=
  context.formInDeclaredFamilyAt form problem regime /\
    context.SelectedInputFamilyAt selectedInputs problem regime /\
      context.selectedInputsSufficientAt selectedInputs problem regime /\
        context.formDimensionallyAdmissibleAt
          form selectedInputs problem regime /\
          context.SelectedConstraintsSupportFormAt
            form selectedConstraints problem regime

/-- A scoped form with an admissible but explicitly unresolved coefficient. -/
def OpenCoefficientDimensionalFormAt
    (context :
      DimensionalFormContext Problem Form Input Constraint Coefficient Regime)
    (form : Form) (coefficient : Coefficient)
    (selectedInputs : Input -> Prop)
    (selectedConstraints : Constraint -> Prop) (problem : Problem)
    (regime : Regime) : Prop :=
  context.ScopedDimensionalFormAt
      form selectedInputs selectedConstraints problem regime /\
    context.coefficientAdmissibleAt coefficient form problem regime /\
      context.coefficientUnderdeterminedByDimensionalRouteAt
        coefficient form problem regime

/--
Uniqueness is only relative to the declared family, selected inputs, and
selected constraints. It is not part of dimensional admissibility itself.
-/
def UniqueWithinDeclaredFamilyAt
    (context :
      DimensionalFormContext Problem Form Input Constraint Coefficient Regime)
    (form : Form) (selectedInputs : Input -> Prop)
    (selectedConstraints : Constraint -> Prop) (problem : Problem)
    (regime : Regime) : Prop :=
  forall alternative,
    context.formInDeclaredFamilyAt alternative problem regime ->
      context.formDimensionallyAdmissibleAt
          alternative selectedInputs problem regime ->
        (forall constraint,
          selectedConstraints constraint ->
            context.constraintSupportsFormAt
              constraint alternative problem regime) ->
          alternative = form

/-- A fully normalized physical law requires an additional physical bridge. -/
def PhysicallyEstablishedDimensionalFormAt
    (context :
      DimensionalFormContext Problem Form Input Constraint Coefficient Regime)
    (form : Form) (coefficient : Coefficient)
    (selectedInputs : Input -> Prop)
    (selectedConstraints : Constraint -> Prop) (problem : Problem)
    (regime : Regime) : Prop :=
  context.ScopedDimensionalFormAt
      form selectedInputs selectedConstraints problem regime /\
    context.coefficientAdmissibleAt coefficient form problem regime /\
      context.normalizedFormPhysicallyEstablishedAt
        coefficient form problem regime

/-- Directional bridge from a scoped form to physical establishment. -/
def DimensionalToPhysicalBridgeAt
    (context :
      DimensionalFormContext Problem Form Input Constraint Coefficient Regime)
    (form : Form) (coefficient : Coefficient)
    (selectedInputs : Input -> Prop)
    (selectedConstraints : Constraint -> Prop) (problem : Problem)
    (regime : Regime) : Prop :=
  context.ScopedDimensionalFormAt
      form selectedInputs selectedConstraints problem regime ->
    context.coefficientAdmissibleAt coefficient form problem regime ->
      context.normalizedFormPhysicallyEstablishedAt
        coefficient form problem regime

theorem selected_constraints_with_coverage_yield_every_relevant_support
    (context :
      DimensionalFormContext Problem Form Input Constraint Coefficient Regime)
    (form : Form) (selectedConstraints : Constraint -> Prop)
    (problem : Problem) (regime : Regime)
    (supported : context.SelectedConstraintsSupportFormAt
      form selectedConstraints problem regime)
    (coverage : context.SelectionCoversEveryRelevantConstraintAt
      selectedConstraints problem regime) :
    context.EveryRelevantConstraintSupportsFormAt form problem regime := by
  intro constraint relevant
  exact supported.2 constraint (coverage constraint relevant)

theorem selected_inputs_with_coverage_include_each_relevant_input
    (context :
      DimensionalFormContext Problem Form Input Constraint Coefficient Regime)
    (selectedInputs : Input -> Prop) (problem : Problem) (regime : Regime)
    (coverage : context.SelectionCoversEveryRelevantInputAt
      selectedInputs problem regime)
    (input : Input)
    (relevant : context.inputRelevantAt input problem regime) :
    selectedInputs input :=
  coverage input relevant

theorem scoped_inputs_yield_dimensional_form
    (context :
      DimensionalFormContext Problem Form Input Constraint Coefficient Regime)
    (form : Form) (selectedInputs : Input -> Prop)
    (selectedConstraints : Constraint -> Prop) (problem : Problem)
    (regime : Regime)
    (declared : context.formInDeclaredFamilyAt form problem regime)
    (inputs : context.SelectedInputFamilyAt
      selectedInputs problem regime)
    (sufficient : context.selectedInputsSufficientAt
      selectedInputs problem regime)
    (admissible : context.formDimensionallyAdmissibleAt
      form selectedInputs problem regime)
    (constraints : context.SelectedConstraintsSupportFormAt
      form selectedConstraints problem regime) :
    context.ScopedDimensionalFormAt
      form selectedInputs selectedConstraints problem regime :=
  ⟨declared, inputs, sufficient, admissible, constraints⟩

theorem open_coefficient_form_retains_scope_and_underdetermination
    (context :
      DimensionalFormContext Problem Form Input Constraint Coefficient Regime)
    (form : Form) (coefficient : Coefficient)
    (selectedInputs : Input -> Prop)
    (selectedConstraints : Constraint -> Prop) (problem : Problem)
    (regime : Regime)
    (openForm : context.OpenCoefficientDimensionalFormAt
      form coefficient selectedInputs selectedConstraints problem regime) :
    context.ScopedDimensionalFormAt
        form selectedInputs selectedConstraints problem regime /\
      context.coefficientAdmissibleAt
          coefficient form problem regime /\
        context.coefficientUnderdeterminedByDimensionalRouteAt
          coefficient form problem regime :=
  openForm

theorem scoped_form_and_bridge_establish_normalized_physical_form
    (context :
      DimensionalFormContext Problem Form Input Constraint Coefficient Regime)
    (form : Form) (coefficient : Coefficient)
    (selectedInputs : Input -> Prop)
    (selectedConstraints : Constraint -> Prop) (problem : Problem)
    (regime : Regime)
    (scopedForm : context.ScopedDimensionalFormAt
      form selectedInputs selectedConstraints problem regime)
    (coefficientAdmissible : context.coefficientAdmissibleAt
      coefficient form problem regime)
    (bridge : context.DimensionalToPhysicalBridgeAt
      form coefficient selectedInputs selectedConstraints problem regime) :
    context.PhysicallyEstablishedDimensionalFormAt
      form coefficient selectedInputs selectedConstraints problem regime :=
  ⟨scopedForm, coefficientAdmissible,
    bridge scopedForm coefficientAdmissible⟩

namespace Countermodels

inductive TestForm where
  | selected
  | alternative
deriving DecidableEq

inductive TestInput where
  | length
  | time
  | omittedMassScale
deriving DecidableEq

inductive TestConstraint where
  | tested
  | untested
deriving DecidableEq

inductive TestRegime where
  | declared
  | extrapolated
deriving DecidableEq

def selectedInputs (input : TestInput) : Prop :=
  input = .length \/ input = .time

def selectedConstraints (constraint : TestConstraint) : Prop :=
  constraint = .tested

def selectiveDimensionalContext :
    DimensionalFormContext
      Unit TestForm TestInput TestConstraint Unit TestRegime where
  formInDeclaredFamilyAt := fun _ _ regime => regime = .declared
  inputRelevantAt := fun _ _ regime => regime = .declared
  selectedInputsSufficientAt := fun selected _ regime =>
    regime = .declared /\ selected .length /\ selected .time
  formDimensionallyAdmissibleAt := fun _ selected _ regime =>
    regime = .declared /\ selected .length /\ selected .time
  constraintRelevantAt := fun _ _ regime => regime = .declared
  constraintSupportsFormAt := fun constraint _ _ regime =>
    regime = .declared /\ constraint = .tested
  coefficientAdmissibleAt := fun _ _ _ regime => regime = .declared
  coefficientUnderdeterminedByDimensionalRouteAt :=
    fun _ _ _ regime => regime = .declared
  normalizedFormPhysicallyEstablishedAt := fun _ _ _ _ => False

theorem selected_input_family_retains_length_time_and_excludes_relevant_mass :
    selectedInputs .length /\
      selectedInputs .time /\
        selectiveDimensionalContext.inputRelevantAt
            .omittedMassScale () .declared /\
          Not (selectedInputs .omittedMassScale) := by
  simp [selectedInputs, selectiveDimensionalContext]

theorem selected_form_is_scoped :
    selectiveDimensionalContext.ScopedDimensionalFormAt
      .selected selectedInputs selectedConstraints () .declared := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨.length, Or.inl rfl⟩, by intro _ _; rfl⟩
  · exact ⟨rfl, Or.inl rfl, Or.inr rfl⟩
  · exact ⟨rfl, Or.inl rfl, Or.inr rfl⟩
  · constructor
    · exact ⟨⟨.tested, rfl⟩, by intro _ _; rfl⟩
    · intro constraint selected
      subst constraint
      exact ⟨rfl, rfl⟩

theorem scoped_dimensional_form_does_not_cover_every_relevant_input :
    selectiveDimensionalContext.ScopedDimensionalFormAt
        .selected selectedInputs selectedConstraints () .declared /\
      Not (selectiveDimensionalContext.SelectionCoversEveryRelevantInputAt
        selectedInputs () .declared) := by
  refine ⟨selected_form_is_scoped, ?_⟩
  intro coverage
  have selected := coverage .omittedMassScale rfl
  simp [selectedInputs] at selected

theorem selected_constraints_do_not_cover_every_relevant_constraint :
    selectiveDimensionalContext.SelectedConstraintsSupportFormAt
        .selected selectedConstraints () .declared /\
      Not (selectiveDimensionalContext.SelectionCoversEveryRelevantConstraintAt
        selectedConstraints () .declared) := by
  refine ⟨selected_form_is_scoped.2.2.2.2, ?_⟩
  intro coverage
  have selected := coverage .untested rfl
  exact TestConstraint.noConfusion selected

theorem selected_constraint_support_does_not_cover_every_relevant_constraint :
    selectiveDimensionalContext.ScopedDimensionalFormAt
        .selected selectedInputs selectedConstraints () .declared /\
      Not (selectiveDimensionalContext.EveryRelevantConstraintSupportsFormAt
        .selected () .declared) := by
  refine ⟨selected_form_is_scoped, ?_⟩
  intro everyConstraint
  have supported := everyConstraint .untested rfl
  exact TestConstraint.noConfusion supported.2

theorem scoped_dimensional_form_can_leave_coefficient_open :
    selectiveDimensionalContext.OpenCoefficientDimensionalFormAt
      .selected () selectedInputs selectedConstraints () .declared :=
  ⟨selected_form_is_scoped, rfl, rfl⟩

theorem scoped_dimensional_form_does_not_supply_physical_establishment :
    selectiveDimensionalContext.ScopedDimensionalFormAt
        .selected selectedInputs selectedConstraints () .declared /\
      Not (selectiveDimensionalContext.PhysicallyEstablishedDimensionalFormAt
        .selected () selectedInputs selectedConstraints () .declared) := by
  refine ⟨selected_form_is_scoped, ?_⟩
  intro established
  exact established.2.2

theorem one_admissible_form_need_not_be_unique_within_declared_family :
    selectiveDimensionalContext.ScopedDimensionalFormAt
        .selected selectedInputs selectedConstraints () .declared /\
      Not (selectiveDimensionalContext.UniqueWithinDeclaredFamilyAt
        .selected selectedInputs selectedConstraints () .declared) := by
  refine ⟨selected_form_is_scoped, ?_⟩
  intro unique
  have equality := unique .alternative rfl
    ⟨rfl, Or.inl rfl, Or.inr rfl⟩ (by
      intro constraint selected
      subst constraint
      exact ⟨rfl, rfl⟩)
  exact TestForm.noConfusion equality

theorem scoped_dimensional_form_does_not_globalize_to_another_regime :
    selectiveDimensionalContext.ScopedDimensionalFormAt
        .selected selectedInputs selectedConstraints () .declared /\
      Not (selectiveDimensionalContext.ScopedDimensionalFormAt
        .selected selectedInputs selectedConstraints () .extrapolated) := by
  refine ⟨selected_form_is_scoped, ?_⟩
  intro extrapolated
  exact TestRegime.noConfusion extrapolated.1

def insufficientInputContext :
    DimensionalFormContext
      Unit TestForm TestInput TestConstraint Unit TestRegime :=
  { selectiveDimensionalContext with
    selectedInputsSufficientAt := fun _ _ _ => False }

theorem selected_relevant_inputs_do_not_supply_input_sufficiency :
    insufficientInputContext.SelectedInputFamilyAt
        selectedInputs () .declared /\
      insufficientInputContext.formInDeclaredFamilyAt
          .selected () .declared /\
        insufficientInputContext.formDimensionallyAdmissibleAt
            .selected selectedInputs () .declared /\
          insufficientInputContext.SelectedConstraintsSupportFormAt
              .selected selectedConstraints () .declared /\
            Not (insufficientInputContext.ScopedDimensionalFormAt
              .selected selectedInputs selectedConstraints () .declared) := by
  refine ⟨?_, rfl, ⟨rfl, Or.inl rfl, Or.inr rfl⟩, ?_, ?_⟩
  · exact ⟨⟨.length, Or.inl rfl⟩, by intro _input _selected; rfl⟩
  · constructor
    · exact ⟨⟨.tested, rfl⟩, by intro _constraint _selected; rfl⟩
    · intro constraint selected
      subst constraint
      exact ⟨rfl, rfl⟩
  · intro scopedForm
    exact scopedForm.2.2.1

end Countermodels

end DimensionalFormContext

end PhysicsLogic.Paradigm.DimensionalAnalysis
