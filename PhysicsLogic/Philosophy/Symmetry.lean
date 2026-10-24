/-!
# Descriptive, Physical, and Variational Symmetry

Covariance under a redescription, a physical transformation of a system, and
invariance of a variational principle are different predicates. Spontaneous
breaking concerns a law-specific selected state, not an arbitrary excited
configuration. Its action is functional and preserves the selected family;
explicit breaking instead removes the law symmetry.
-/

set_option autoImplicit false

namespace PhysicsLogic.Philosophy.Symmetry

universe uTransformation uLaw uState uObservable uValue uRegime

/-- Law symmetry and admissible state action, without interpretation,
vacuum selection, or variational claims. -/
structure SymmetryActionContext
    (Transformation : Type uTransformation) (Law : Type uLaw)
    (State : Type uState) (Regime : Type uRegime) where
  lawInvariantUnder : Law → Transformation → Prop
  stateTransformsTo : Transformation → State → State → Prop
  physicallyAdmissible : State → Regime → Prop

/-- A law-specific selected family adds no physical or descriptive
classification of its representative action. -/
structure UnclassifiedSymmetryContext
    (Transformation : Type uTransformation) (Law : Type uLaw)
    (State : Type uState) (Regime : Type uRegime)
    extends SymmetryActionContext Transformation Law State Regime where
  selectedStateForLaw : Law → State → Regime → Prop

/-- Physical transformation and observable data need neither a selected
vacuum family nor a variational principle. -/
structure PhysicalSymmetryContext
    (Transformation : Type uTransformation) (Law : Type uLaw)
    (State : Type uState) (Observable : Type uObservable)
    (Value : Type uValue) (Regime : Type uRegime)
    extends SymmetryActionContext Transformation Law State Regime where
  observableValue : Observable → State → Value
  physicalTransformation : Transformation → Prop

/-- Physical breaking requires both interpretation and selected-family
data, sharing exactly the same underlying law and state action. -/
structure SelectedPhysicalSymmetryContext
    (Transformation : Type uTransformation) (Law : Type uLaw)
    (State : Type uState) (Observable : Type uObservable)
    (Value : Type uValue) (Regime : Type uRegime)
    extends UnclassifiedSymmetryContext Transformation Law State Regime,
      PhysicalSymmetryContext Transformation Law State Observable Value Regime

/-- Variational invariance and conservation do not classify a transformation
as physical, or specify its action on a space of physical states. -/
structure VariationalSymmetryContext
    (Transformation : Type uTransformation) (Law : Type uLaw) where
  variationalSymmetry : Law → Transformation → Prop
  conservationLaw : Law → Transformation → Prop

/-- A combined interpretation is appropriate only when all these roles are
supplied. The smaller interfaces never fill omitted roles with falsehood. -/
structure SymmetryContext
    (Transformation : Type uTransformation) (Law : Type uLaw)
    (State : Type uState) (Observable : Type uObservable)
    (Value : Type uValue) (Regime : Type uRegime)
    extends SelectedPhysicalSymmetryContext Transformation Law State Observable Value Regime,
      VariationalSymmetryContext Transformation Law where
  descriptiveReexpression : Transformation → Prop

variable
  {Transformation : Type uTransformation} {Law : Type uLaw}
  {State : Type uState} {Observable : Type uObservable}
  {Value : Type uValue} {Regime : Type uRegime}

def SymmetryContext.DescriptivelyCovariant
    (context :
      SymmetryContext Transformation Law State Observable Value Regime)
    (law : Law) (transformation : Transformation) : Prop :=
  context.descriptiveReexpression transformation ∧
    context.lawInvariantUnder law transformation

def PhysicalSymmetryContext.PhysicalSymmetry
    (context :
      PhysicalSymmetryContext Transformation Law State Observable Value Regime)
    (law : Law) (transformation : Transformation) : Prop :=
  context.physicalTransformation transformation ∧
    context.lawInvariantUnder law transformation

def SymmetryActionContext.StateInvariant
    (context :
      SymmetryActionContext Transformation Law State Regime)
    (transformation : Transformation) (state : State) : Prop :=
  context.stateTransformsTo transformation state state

/--
Relation-safe non-invariance: the selected transformation sends the state to
at least one distinct state. This does not by itself exclude a second
self-image when `stateTransformsTo` is nonfunctional.
-/
def SymmetryActionContext.StateMovedAt
    (context :
      SymmetryActionContext Transformation Law State Regime)
    (transformation : Transformation) (state : State) : Prop :=
  ∃ transformed,
    context.stateTransformsTo transformation state transformed ∧
      transformed ≠ state

/--
A moved-state witness whose transformed endpoint remains physically
admissible in the same declared regime.  Bare movement is kept separately
because an arbitrary relation can send a physical state outside the modeled
state space or phase scope.
-/
def SymmetryActionContext.StateMovedWithinRegimeAt
    (context :
      SymmetryActionContext Transformation Law State Regime)
    (transformation : Transformation) (state : State)
    (regime : Regime) : Prop :=
  ∃ transformed,
    context.physicallyAdmissible transformed regime ∧
      context.stateTransformsTo transformation state transformed ∧
        transformed ≠ state

/--
An exact law symmetry with an admissible state that is moved to a distinct
admissible state in the same declared regime. This proposition deliberately
does not classify the transformation as physical rather than descriptive or
gauge-redundant.
-/
def SymmetryActionContext.LawSymmetricMovedStateAt
    (context :
      SymmetryActionContext Transformation Law State Regime)
    (law : Law) (transformation : Transformation)
    (state : State) (regime : Regime) : Prop :=
  context.lawInvariantUnder law transformation ∧
    context.physicallyAdmissible state regime ∧
      context.StateMovedWithinRegimeAt transformation state regime

def SymmetryActionContext.TransformationActsFunctionally
    (context :
      SymmetryActionContext Transformation Law State Regime)
    (transformation : Transformation) : Prop :=
  ∀ initial first second,
    context.stateTransformsTo transformation initial first →
      context.stateTransformsTo transformation initial second →
        first = second

/-- Every admissible source has an admissible transformed image. -/
def SymmetryActionContext.TransformationActsOnAdmissibleStatesAt
    (context :
      SymmetryActionContext Transformation Law State Regime)
    (transformation : Transformation) (regime : Regime) : Prop :=
  ∀ state,
    context.physicallyAdmissible state regime →
      ∃ transformed,
        context.physicallyAdmissible transformed regime ∧
          context.stateTransformsTo transformation state transformed

/-- Selection specifies the relevant vacuum, equilibrium, or other physical
state family for this law. It is not arbitrary kinematic admissibility and
does not pick just one member of a degenerate family. -/
def UnclassifiedSymmetryContext.SelectedStateAt
    (context :
      UnclassifiedSymmetryContext Transformation Law State Regime)
    (law : Law) (state : State) (regime : Regime) : Prop :=
  context.physicallyAdmissible state regime ∧
    context.selectedStateForLaw law state regime

def UnclassifiedSymmetryContext.SelectedStateMovedAt
    (context :
      UnclassifiedSymmetryContext Transformation Law State Regime)
    (law : Law) (transformation : Transformation)
    (state : State) (regime : Regime) : Prop :=
  ∃ transformed,
    context.SelectedStateAt law transformed regime ∧
      context.stateTransformsTo transformation state transformed ∧
        transformed ≠ state

/-- Selected-state movement still leaves physical versus descriptive or
gauge classification, and the action laws, as independent obligations. -/
def UnclassifiedSymmetryContext.LawSymmetricSelectedMovedStateAt
    (context :
      UnclassifiedSymmetryContext Transformation Law State Regime)
    (law : Law) (transformation : Transformation)
    (state : State) (regime : Regime) : Prop :=
  context.lawInvariantUnder law transformation ∧
    context.SelectedStateAt law state regime ∧
      context.SelectedStateMovedAt law transformation state regime

def UnclassifiedSymmetryContext.TransformationActsOnSelectedStatesAt
    (context :
      UnclassifiedSymmetryContext Transformation Law State Regime)
    (law : Law) (transformation : Transformation) (regime : Regime) : Prop :=
  ∀ state, context.SelectedStateAt law state regime →
    ∃ transformed,
      context.SelectedStateAt law transformed regime ∧
        context.stateTransformsTo transformation state transformed

/-- These local action requirements do not assert an entire group
representation. They exclude missing or conflicting images and require
preservation of the selected family for the transformation in question. -/
def UnclassifiedSymmetryContext.SelectedActionAt
    (context :
      UnclassifiedSymmetryContext Transformation Law State Regime)
    (law : Law) (transformation : Transformation) (regime : Regime) : Prop :=
  context.TransformationActsFunctionally transformation ∧
    context.TransformationActsOnSelectedStatesAt law transformation regime

def PhysicalSymmetryContext.ObservableInvariant
    (context :
      PhysicalSymmetryContext Transformation Law State Observable Value Regime)
    (transformation : Transformation) (observable : Observable) : Prop :=
  ∀ initial transformed,
    context.stateTransformsTo transformation initial transformed →
      context.observableValue observable initial =
        context.observableValue observable transformed

def SelectedPhysicalSymmetryContext.SpontaneouslyBrokenAt
    (context :
      SelectedPhysicalSymmetryContext Transformation Law State Observable Value Regime)
    (law : Law) (transformation : Transformation)
    (state : State) (regime : Regime) : Prop :=
  context.PhysicalSymmetry law transformation ∧
    context.SelectedStateAt law state regime ∧
      context.SelectedActionAt law transformation regime ∧
        ¬context.StateInvariant transformation state

/--
Spontaneous breaking stated by exhibition of a distinct selected image.
Both formulations retain selection and the same actual action obligations;
raw movement or absence of a self-image is deliberately weaker.
-/
def SelectedPhysicalSymmetryContext.MovedStateSpontaneouslyBrokenAt
    (context :
      SelectedPhysicalSymmetryContext Transformation Law State Observable Value Regime)
    (law : Law) (transformation : Transformation)
    (state : State) (regime : Regime) : Prop :=
  context.PhysicalSymmetry law transformation ∧
    context.SelectedStateAt law state regime ∧
      context.SelectedActionAt law transformation regime ∧
        context.SelectedStateMovedAt law transformation state regime

def PhysicalSymmetryContext.ExplicitlyBroken
    (context :
      PhysicalSymmetryContext Transformation Law State Observable Value Regime)
    (law : Law) (transformation : Transformation) : Prop :=
  context.physicalTransformation transformation ∧
    ¬context.lawInvariantUnder law transformation

def VariationalSymmetryContext.NoetherBridge
    (context :
      VariationalSymmetryContext Transformation Law) :
    Prop :=
  ∀ law transformation,
    context.variationalSymmetry law transformation →
      context.conservationLaw law transformation

theorem spontaneous_breaking_preserves_law_symmetry
    (context :
      SelectedPhysicalSymmetryContext Transformation Law State Observable Value Regime)
    (law : Law) (transformation : Transformation)
    (state : State) (regime : Regime)
    (broken :
      context.SpontaneouslyBrokenAt law transformation state regime) :
    context.lawInvariantUnder law transformation ∧
      ¬context.StateInvariant transformation state :=
  ⟨broken.1.2, broken.2.2.2⟩

theorem moved_state_breaking_preserves_symmetry_and_exhibits_distinct_state
    (context :
      SelectedPhysicalSymmetryContext Transformation Law State Observable Value Regime)
    (law : Law) (transformation : Transformation)
    (state : State) (regime : Regime)
    (broken :
      context.MovedStateSpontaneouslyBrokenAt
        law transformation state regime) :
    context.lawInvariantUnder law transformation ∧
      ∃ transformed,
        context.physicallyAdmissible transformed regime ∧
          context.stateTransformsTo transformation state transformed ∧
            transformed ≠ state :=
  ⟨broken.1.2, by
    obtain ⟨transformed, selected, acts, distinct⟩ := broken.2.2.2
    exact ⟨transformed, selected.1, acts, distinct⟩⟩

theorem selected_law_movement_retains_unclassified_admissible_movement
    (context :
      UnclassifiedSymmetryContext Transformation Law State Regime)
    (law : Law) (transformation : Transformation)
    (state : State) (regime : Regime)
    (moved :
      context.LawSymmetricSelectedMovedStateAt law transformation state regime) :
    context.LawSymmetricMovedStateAt law transformation state regime := by
  obtain ⟨transformed, selected, acts, distinct⟩ := moved.2.2
  exact ⟨moved.1, moved.2.1.1, transformed, selected.1, acts, distinct⟩

theorem selected_movement_and_physical_action_establish_spontaneous_breaking
    (context :
      SelectedPhysicalSymmetryContext Transformation Law State Observable Value Regime)
    (law : Law) (transformation : Transformation)
    (state : State) (regime : Regime)
    (moved :
      context.LawSymmetricSelectedMovedStateAt law transformation state regime)
    (physical : context.physicalTransformation transformation)
    (action : context.SelectedActionAt law transformation regime) :
    context.MovedStateSpontaneouslyBrokenAt
      law transformation state regime :=
  ⟨⟨physical, moved.1⟩, moved.2.1, action, moved.2.2⟩

theorem moved_selected_breaking_implies_noninvariant_selected_breaking
    (context :
      SelectedPhysicalSymmetryContext Transformation Law State Observable Value Regime)
    (law : Law) (transformation : Transformation)
    (state : State) (regime : Regime)
    (broken :
      context.MovedStateSpontaneouslyBrokenAt
        law transformation state regime) :
    context.SpontaneouslyBrokenAt law transformation state regime := by
  refine ⟨broken.1, broken.2.1, broken.2.2.1, ?_⟩
  intro invariant
  obtain ⟨transformed, _selected, acts, distinct⟩ := broken.2.2.2
  exact distinct (broken.2.2.1.1 state transformed state acts invariant)

theorem noninvariant_selected_breaking_implies_moved_selected_breaking
    (context :
      SelectedPhysicalSymmetryContext Transformation Law State Observable Value Regime)
    (law : Law) (transformation : Transformation)
    (state : State) (regime : Regime)
    (broken : context.SpontaneouslyBrokenAt law transformation state regime) :
    context.MovedStateSpontaneouslyBrokenAt
      law transformation state regime := by
  refine ⟨broken.1, broken.2.1, broken.2.2.1, ?_⟩
  obtain ⟨transformed, transformedSelected, acts⟩ :=
    broken.2.2.1.2 state broken.2.1
  refine ⟨transformed, transformedSelected, acts, ?_⟩
  intro equality
  apply broken.2.2.2
  simpa [equality] using acts

theorem selected_spontaneous_breaking_formulations_agree
    (context :
      SelectedPhysicalSymmetryContext Transformation Law State Observable Value Regime)
    (law : Law) (transformation : Transformation)
    (state : State) (regime : Regime) :
    context.MovedStateSpontaneouslyBrokenAt
        law transformation state regime ↔
      context.SpontaneouslyBrokenAt law transformation state regime :=
  ⟨fun moved =>
      moved_selected_breaking_implies_noninvariant_selected_breaking
        context law transformation state regime moved,
    fun noninvariant =>
      noninvariant_selected_breaking_implies_moved_selected_breaking
        context law transformation state regime noninvariant⟩

theorem spontaneous_breaking_requires_selected_state_and_preserved_family
    (context :
      SelectedPhysicalSymmetryContext Transformation Law State Observable Value Regime)
    (law : Law) (transformation : Transformation)
    (state : State) (regime : Regime)
    (broken : context.SpontaneouslyBrokenAt law transformation state regime) :
    context.selectedStateForLaw law state regime ∧
      context.SelectedActionAt law transformation regime ∧
        context.SelectedStateMovedAt law transformation state regime :=
  ⟨broken.2.1.2, broken.2.2.1,
    (noninvariant_selected_breaking_implies_moved_selected_breaking
      context law transformation state regime broken).2.2.2⟩

theorem variational_symmetry_yields_conservation_only_through_bridge
    (context :
      VariationalSymmetryContext Transformation Law)
    (law : Law) (transformation : Transformation)
    (variational : context.variationalSymmetry law transformation)
    (bridge : context.NoetherBridge) :
    context.conservationLaw law transformation :=
  bridge law transformation variational

namespace Countermodels

inductive TestTransformation where
  | reexpression
  | flip
  | control
deriving DecidableEq

inductive TestState where
  | up
  | down
  | control
deriving DecidableEq

inductive TestLaw where
  | symmetric
  | explicitlyBroken
  | control
deriving DecidableEq

inductive TestObservable where
  | orderParameter
  | conservedCharge
deriving DecidableEq

inductive TestValue where
  | positive
  | negative
  | neutral
deriving DecidableEq

inductive TestRegime where
  | ordered
  | control
deriving DecidableEq

def symmetryModel :
    SymmetryContext
      TestTransformation TestLaw TestState TestObservable TestValue TestRegime where
  lawInvariantUnder
    | .symmetric, .reexpression => True
    | .symmetric, .flip => True
    | .control, .control => True
    | _, _ => False
  stateTransformsTo
    | .reexpression, initial, final => initial = final
    | .flip, .up, .down => True
    | .flip, .down, .up => True
    | .control, .control, .control => True
    | _, _, _ => False
  observableValue
    | .conservedCharge, _ => .neutral
    | .orderParameter, .up => .positive
    | .orderParameter, .down => .negative
    | .orderParameter, .control => .neutral
  physicallyAdmissible
    | .up, .ordered => True
    | .down, .ordered => True
    | .control, .control => True
    | _, _ => False
  selectedStateForLaw
    | .symmetric, .up, .ordered => True
    | .symmetric, .down, .ordered => True
    | .control, .control, .control => True
    | _, _, _ => False
  descriptiveReexpression
    | .reexpression => True
    | _ => False
  physicalTransformation
    | .flip => True
    | .control => True
    | .reexpression => False
  variationalSymmetry
    | .symmetric, .flip => True
    | .control, .control => True
    | _, _ => False
  conservationLaw
    | .symmetric, .flip => True
    | .control, .control => True
    | _, _ => False

theorem symmetry_roles_distinguish_laws_observables_values_and_regimes :
    symmetryModel.lawInvariantUnder .symmetric .flip ∧
      ¬symmetryModel.lawInvariantUnder .explicitlyBroken .flip ∧
      symmetryModel.descriptiveReexpression .reexpression ∧
      ¬symmetryModel.physicalTransformation .reexpression ∧
      symmetryModel.physicalTransformation .flip ∧
      symmetryModel.stateTransformsTo .flip .up .down ∧
      ¬symmetryModel.stateTransformsTo .flip .up .up ∧
      symmetryModel.observableValue .orderParameter .up = .positive ∧
      symmetryModel.observableValue .orderParameter .down = .negative ∧
      symmetryModel.observableValue .conservedCharge .up = .neutral ∧
      symmetryModel.observableValue .conservedCharge .down = .neutral ∧
      symmetryModel.physicallyAdmissible .up .ordered ∧
      symmetryModel.physicallyAdmissible .down .ordered ∧
      symmetryModel.physicallyAdmissible .control .control ∧
      ¬symmetryModel.physicallyAdmissible .control .ordered ∧
      symmetryModel.ObservableInvariant .flip .conservedCharge ∧
      ¬symmetryModel.ObservableInvariant .flip .orderParameter := by
  simp [symmetryModel, PhysicalSymmetryContext.ObservableInvariant]
  exact ⟨.up, .down, trivial,
    fun equality => TestValue.noConfusion equality⟩

theorem descriptive_covariance_need_not_be_physical_symmetry :
    symmetryModel.DescriptivelyCovariant .symmetric .reexpression ∧
      ¬symmetryModel.PhysicalSymmetry .symmetric .reexpression :=
  ⟨⟨trivial, trivial⟩, fun physical => physical.1⟩

theorem the_selected_flip_is_functional_and_preserves_its_family :
    symmetryModel.SelectedActionAt .symmetric .flip .ordered := by
  constructor
  · intro initial first second firstImage secondImage
    cases initial <;> cases first <;> cases second <;>
      simp [symmetryModel] at firstImage secondImage ⊢
  · intro state selected
    cases state with
    | up => exact ⟨.down, ⟨trivial, trivial⟩, trivial⟩
    | down => exact ⟨.up, ⟨trivial, trivial⟩, trivial⟩
    | control => exact False.elim selected.1

theorem symmetric_law_can_have_noninvariant_state :
    symmetryModel.SpontaneouslyBrokenAt .symmetric .flip .up .ordered := by
  refine ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩,
    the_selected_flip_is_functional_and_preserves_its_family, ?_⟩
  intro invariant
  cases invariant

theorem spontaneous_and_explicit_breaking_are_distinct :
    symmetryModel.SpontaneouslyBrokenAt .symmetric .flip .up .ordered ∧
      ¬symmetryModel.ExplicitlyBroken .symmetric .flip := by
  exact
    ⟨symmetric_law_can_have_noninvariant_state,
      fun explicit => explicit.2 trivial⟩

def nondeterministicActionModel :
    SymmetryContext
      TestTransformation TestLaw TestState TestObservable TestValue TestRegime :=
  { symmetryModel with
    stateTransformsTo
      | .reexpression, initial, final => initial = final
      | .flip, .up, .up => True
      | .flip, .up, .down => True
      | .flip, .down, .up => True
      | .control, .control, .control => True
      | _, _, _ => False }

theorem distinct_selected_image_does_not_supply_a_functional_action :
    nondeterministicActionModel.LawSymmetricSelectedMovedStateAt
        .symmetric .flip .up .ordered ∧
      ¬nondeterministicActionModel.SpontaneouslyBrokenAt
        .symmetric .flip .up .ordered ∧
      ¬nondeterministicActionModel.TransformationActsFunctionally .flip := by
  refine ⟨?_, ?_, ?_⟩
  · exact
      ⟨trivial, ⟨trivial, trivial⟩,
        ⟨.down, ⟨trivial, trivial⟩, trivial, fun equality => by cases equality⟩⟩
  · intro broken
    exact broken.2.2.2 trivial
  · intro functional
    have equality := functional .up .up .down trivial trivial
    cases equality

def descriptivelyMovedStateModel :
    SymmetryContext
      TestTransformation TestLaw TestState TestObservable TestValue TestRegime :=
  { symmetryModel with
    stateTransformsTo
      | .reexpression, .up, .down => True
      | .control, .control, .control => True
      | _, _, _ => False }

theorem exact_law_symmetry_with_moved_state_does_not_classify_physical_symmetry :
    descriptivelyMovedStateModel.LawSymmetricMovedStateAt
        .symmetric .reexpression .up .ordered ∧
      ¬descriptivelyMovedStateModel.MovedStateSpontaneouslyBrokenAt
        .symmetric .reexpression .up .ordered := by
  constructor
  · exact
      ⟨trivial, trivial,
        ⟨.down, trivial, trivial,
          fun equality => by cases equality⟩⟩
  · intro broken
    exact broken.1.1

def partialActionModel :
    SymmetryContext
      TestTransformation TestLaw TestState TestObservable TestValue TestRegime :=
  { symmetryModel with
    stateTransformsTo
      | .reexpression, initial, final => initial = final
      | .control, .control, .control => True
      | _, _, _ => False }

theorem partial_action_retains_a_physical_control_sector :
    partialActionModel.physicallyAdmissible .control .control ∧
      partialActionModel.stateTransformsTo .control .control .control ∧
      ¬partialActionModel.stateTransformsTo .flip .up .down := by
  simp [partialActionModel, symmetryModel]

theorem no_self_image_does_not_supply_a_total_selected_action :
    (partialActionModel.PhysicalSymmetry .symmetric .flip ∧
      partialActionModel.SelectedStateAt .symmetric .up .ordered ∧
        ¬partialActionModel.StateInvariant .flip .up) ∧
      ¬partialActionModel.SpontaneouslyBrokenAt .symmetric .flip .up .ordered ∧
      ¬partialActionModel.MovedStateSpontaneouslyBrokenAt
        .symmetric .flip .up .ordered ∧
      ¬partialActionModel.TransformationActsOnSelectedStatesAt
        .symmetric .flip .ordered := by
  refine ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, id⟩, ?_, ?_, ?_⟩
  · intro broken
    obtain ⟨transformed, _selected, acts⟩ :=
      broken.2.2.1.2 .up ⟨trivial, trivial⟩
    exact acts
  · intro moved
    obtain ⟨transformed, _selected, acts, _distinct⟩ := moved.2.2.2
    exact acts
  · intro total
    obtain ⟨transformed, _selected, acts⟩ := total .up ⟨trivial, trivial⟩
    exact acts

def outOfRegimeMoveModel :
    SymmetryContext
      TestTransformation TestLaw TestState TestObservable TestValue TestRegime :=
  { symmetryModel with
    physicallyAdmissible
      | .up, .ordered => True
      | .control, .control => True
      | _, _ => False
    stateTransformsTo
      | .flip, .up, .down => True
      | .control, .control, .control => True
      | _, _, _ => False }

theorem movement_to_an_inadmissible_state_does_not_establish_symmetric_moved_state :
    outOfRegimeMoveModel.lawInvariantUnder .symmetric .flip ∧
      outOfRegimeMoveModel.physicallyAdmissible .up .ordered ∧
        outOfRegimeMoveModel.StateMovedAt .flip .up ∧
          ¬outOfRegimeMoveModel.LawSymmetricMovedStateAt
            .symmetric .flip .up .ordered := by
  refine ⟨trivial, trivial, ?_, ?_⟩
  · exact
      ⟨.down, trivial, fun equality => by cases equality⟩
  · rintro ⟨_law, _source, transformed, admissible, acts, _distinct⟩
    cases transformed <;>
      simp [outOfRegimeMoveModel, symmetryModel] at admissible acts

def nonsymmetricLawModel :
    SymmetryContext
      TestTransformation TestLaw TestState TestObservable TestValue TestRegime :=
  { symmetryModel with
    lawInvariantUnder
      | .symmetric, .reexpression => True
      | .control, .control => True
      | _, _ => False }

theorem noninvariant_state_does_not_by_itself_establish_spontaneous_breaking :
    (¬nonsymmetricLawModel.StateInvariant .flip .up) ∧
      ¬nonsymmetricLawModel.SpontaneouslyBrokenAt
        .symmetric .flip .up .ordered := by
  constructor
  · intro invariant
    cases invariant
  · intro broken
    exact broken.1.2

def variationalWithoutConservation :
    SymmetryContext
      TestTransformation TestLaw TestState TestObservable TestValue TestRegime :=
  { symmetryModel with
    conservationLaw
      | .control, .control => True
      | _, _ => False }

theorem variational_invariance_does_not_encode_conservation_definitionally :
    variationalWithoutConservation.variationalSymmetry .symmetric .flip ∧
      ¬variationalWithoutConservation.NoetherBridge := by
  constructor
  · trivial
  · intro bridge
    exact bridge .symmetric .flip trivial

/-! A finite classical configuration model. Selection is computed by energy
minimization, not assigned from a state or phase label. It asserts neither
a quantum vacuum nor a thermodynamic phase transition. -/

inductive EnergyLaw where
  | centered
  | twoMinima
deriving DecidableEq

def reflectedConfiguration : TestState → TestState
  | .up => .down
  | .down => .up
  | .control => .control

def configurationEnergy : EnergyLaw → TestState → Nat
  | .centered, .control => 0
  | .centered, _ => 1
  | .twoMinima, .control => 1
  | .twoMinima, _ => 0

def configurationOrder : TestState → Int
  | .up => 1
  | .down => -1
  | .control => 0

def energySelectionModel :
    SymmetryContext Unit EnergyLaw TestState Unit Int Unit where
  lawInvariantUnder := fun law _ => ∀ state,
    configurationEnergy law (reflectedConfiguration state) = configurationEnergy law state
  stateTransformsTo := fun _ initial final => final = reflectedConfiguration initial
  observableValue := fun _ => configurationOrder
  physicallyAdmissible := fun _ _ => True
  selectedStateForLaw := fun law state _ => ∀ other,
    configurationEnergy law state ≤ configurationEnergy law other
  descriptiveReexpression := fun _ => False
  physicalTransformation := fun _ => True
  variationalSymmetry := fun _ _ => False
  conservationLaw := fun _ _ => False

theorem reflection_preserves_each_actual_energy_law (law : EnergyLaw) :
    energySelectionModel.lawInvariantUnder law () := by
  intro state
  cases law <;> cases state <;> rfl

theorem energy_preserving_reflection_preserves_the_selected_family (law : EnergyLaw) :
    energySelectionModel.SelectedActionAt law () () := by
  constructor
  · intro initial first second firstImage secondImage
    exact firstImage.trans secondImage.symm
  · intro state selected
    refine ⟨reflectedConfiguration state, ⟨trivial, ?_⟩, rfl⟩
    intro other
    change configurationEnergy law (reflectedConfiguration state) ≤ configurationEnergy law other
    rw [reflection_preserves_each_actual_energy_law law state]
    exact selected.2 other

theorem the_centered_law_selects_exactly_the_invariant_configuration (state : TestState) :
    energySelectionModel.SelectedStateAt .centered state () ↔ state = .control := by
  constructor
  · intro selected
    have bound := selected.2 .control
    cases state with
    | up => exact False.elim (Nat.not_succ_le_zero 0 bound)
    | down => exact False.elim (Nat.not_succ_le_zero 0 bound)
    | control => rfl
  · intro equality
    subst state
    exact ⟨trivial, fun _ => Nat.zero_le _⟩

theorem an_excited_moved_configuration_does_not_establish_selected_breaking :
    energySelectionModel.PhysicalSymmetry .centered () ∧
      energySelectionModel.LawSymmetricMovedStateAt .centered () .up () ∧
      energySelectionModel.SelectedActionAt .centered () () ∧
      ¬energySelectionModel.StateInvariant () .up ∧
      energySelectionModel.SelectedStateAt .centered .control () ∧
      energySelectionModel.StateInvariant () .control ∧
      ¬energySelectionModel.SpontaneouslyBrokenAt .centered () .up () := by
  refine ⟨⟨trivial, reflection_preserves_each_actual_energy_law .centered⟩,
    ⟨reflection_preserves_each_actual_energy_law .centered, trivial,
      .down, trivial, rfl, ?_⟩,
    energy_preserving_reflection_preserves_the_selected_family .centered, ?_,
    (the_centered_law_selects_exactly_the_invariant_configuration .control).mpr rfl, rfl, ?_⟩
  · intro equality
    cases equality
  · intro invariant
    cases invariant
  · intro broken
    have equality := (the_centered_law_selects_exactly_the_invariant_configuration .up).mp broken.2.1
    cases equality

theorem the_two_minimum_law_has_selected_physical_breaking :
    energySelectionModel.SpontaneouslyBrokenAt .twoMinima () .up () ∧
      energySelectionModel.observableValue () .up = 1 ∧
      energySelectionModel.observableValue () .down = -1 := by
  refine ⟨⟨⟨trivial, reflection_preserves_each_actual_energy_law .twoMinima⟩,
    ⟨trivial, fun _ => Nat.zero_le _⟩,
    energy_preserving_reflection_preserves_the_selected_family .twoMinima, ?_⟩, rfl, rfl⟩
  intro invariant
  cases invariant

theorem selection_cannot_be_transferred_between_different_energy_laws :
    energySelectionModel.SelectedStateAt .twoMinima .up () ∧
      ¬energySelectionModel.SelectedStateAt .centered .up () := by
  refine ⟨the_two_minimum_law_has_selected_physical_breaking.1.2.1, ?_⟩
  intro selected
  have equality := (the_centered_law_selects_exactly_the_invariant_configuration .up).mp selected
  cases equality

/-! Two interpretations of the same selected representative orbit. In the
first, the signed coordinate is the complete physical-state image; in the
second, only its squared magnitude is physical. The single nonidentity
representative flip is classified by movement of these complete images,
not by a potentially incomplete collection of observables. This is a
finite interpretation diagnostic, not a universal gauge criterion. -/

def magnitudePhysicalState (state : TestState) : Int := configurationOrder state ^ 2

def signedInterpretationModel :
    SymmetryContext Unit EnergyLaw TestState Unit Int Unit :=
  { energySelectionModel with
    physicalTransformation := fun _ => ∃ state,
      configurationOrder (reflectedConfiguration state) ≠ configurationOrder state
    descriptiveReexpression := fun _ => ∀ state,
      configurationOrder (reflectedConfiguration state) = configurationOrder state }

def magnitudeInterpretationModel :
    SymmetryContext Unit EnergyLaw TestState Unit Int Unit :=
  { energySelectionModel with
    observableValue := fun _ => magnitudePhysicalState
    physicalTransformation := fun _ => ∃ state,
      magnitudePhysicalState (reflectedConfiguration state) ≠ magnitudePhysicalState state
    descriptiveReexpression := fun _ => ∀ state,
      magnitudePhysicalState (reflectedConfiguration state) = magnitudePhysicalState state }

theorem magnitude_identifies_reflected_representatives (state : TestState) :
    magnitudePhysicalState (reflectedConfiguration state) = magnitudePhysicalState state := by
  cases state <;> decide

theorem the_signed_interpretation_has_an_actual_physical_change :
    signedInterpretationModel.physicalTransformation () ∧
      signedInterpretationModel.observableValue () .up = 1 ∧
      signedInterpretationModel.observableValue () .down = -1 := by
  exact ⟨⟨.up, by decide⟩, rfl, rfl⟩

theorem the_magnitude_interpretation_preserves_its_complete_physical_state :
    magnitudeInterpretationModel.descriptiveReexpression () ∧
      ¬magnitudeInterpretationModel.physicalTransformation () ∧
      magnitudeInterpretationModel.observableValue () .up = 1 ∧
      magnitudeInterpretationModel.observableValue () .down = 1 := by
  refine ⟨magnitude_identifies_reflected_representatives, ?_, rfl, rfl⟩
  rintro ⟨state, changed⟩
  exact changed (magnitude_identifies_reflected_representatives state)

theorem the_two_interpretations_have_identical_neutral_symmetry_data :
    signedInterpretationModel.toUnclassifiedSymmetryContext =
      magnitudeInterpretationModel.toUnclassifiedSymmetryContext := rfl

theorem the_shared_neutral_orbit_has_selected_movement :
    energySelectionModel.toUnclassifiedSymmetryContext
      |>.LawSymmetricSelectedMovedStateAt .twoMinima () .up () := by
  refine ⟨reflection_preserves_each_actual_energy_law .twoMinima,
    ⟨trivial, fun _ => Nat.zero_le _⟩,
    .down, ⟨trivial, fun _ => Nat.zero_le _⟩, rfl, ?_⟩
  intro equality
  cases equality

theorem the_signed_selected_state_has_physical_breaking :
    signedInterpretationModel.SpontaneouslyBrokenAt .twoMinima () .up () := by
  have moved := selected_movement_and_physical_action_establish_spontaneous_breaking
    signedInterpretationModel.toSelectedPhysicalSymmetryContext .twoMinima () .up ()
    the_shared_neutral_orbit_has_selected_movement
    the_signed_interpretation_has_an_actual_physical_change.1
    (energy_preserving_reflection_preserves_the_selected_family .twoMinima)
  exact moved_selected_breaking_implies_noninvariant_selected_breaking
    signedInterpretationModel.toSelectedPhysicalSymmetryContext .twoMinima () .up () moved

theorem the_magnitude_interpretation_does_not_supply_physical_breaking :
    ¬magnitudeInterpretationModel.SpontaneouslyBrokenAt .twoMinima () .up () := by
  intro broken
  exact the_magnitude_interpretation_preserves_its_complete_physical_state.2.1 broken.1.1

theorem neutral_selected_orbit_data_do_not_decide_physical_classification :
    signedInterpretationModel.toUnclassifiedSymmetryContext =
        magnitudeInterpretationModel.toUnclassifiedSymmetryContext ∧
      signedInterpretationModel.LawSymmetricSelectedMovedStateAt .twoMinima () .up () ∧
      magnitudeInterpretationModel.SelectedActionAt .twoMinima () () ∧
      signedInterpretationModel.physicalTransformation () ∧
      ¬magnitudeInterpretationModel.physicalTransformation () ∧
      signedInterpretationModel.SpontaneouslyBrokenAt .twoMinima () .up () ∧
      ¬magnitudeInterpretationModel.SpontaneouslyBrokenAt .twoMinima () .up () :=
  ⟨the_two_interpretations_have_identical_neutral_symmetry_data,
    the_shared_neutral_orbit_has_selected_movement,
    energy_preserving_reflection_preserves_the_selected_family .twoMinima,
    the_signed_interpretation_has_an_actual_physical_change.1,
    the_magnitude_interpretation_preserves_its_complete_physical_state.2.1,
    the_signed_selected_state_has_physical_breaking,
    the_magnitude_interpretation_does_not_supply_physical_breaking⟩

end Countermodels

end PhysicsLogic.Philosophy.Symmetry
