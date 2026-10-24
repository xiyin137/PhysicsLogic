/-!
# Probability Support and Physical Possibility

A description may assign positive weight to several outcomes because it is
inaccurate or deliberately coarse. A branching prediction licenses physical
branching only when every positively weighted outcome is physically possible,
and licenses ontic branching only when the conditioning state is additionally
complete. Coverage of all physical possibilities is a different direction and
is not sufficient.
-/

set_option autoImplicit false

namespace PhysicsLogic.Philosophy.Probability

universe u v w

/--
Physical outcome support is meaningful without choosing whether a state is a
complete ontic description.
-/
structure PhysicalPossibilityContext
    (State : Type u) (Outcome : Type v) where
  physicallyPossible : State → Outcome → Prop

structure PossibilityContext
    (State : Type u) (Outcome : Type v) where
  stateComplete : State → Prop
  physicallyPossible : State → Outcome → Prop

structure ProbabilisticDescription
    (Description : Type u) (State : Type v) (Outcome : Type w) where
  assignsPositiveWeight : Description → State → Outcome → Prop

/-- Forget a supplied completeness classification without replacing it by false. -/
def PossibilityContext.toPhysicalPossibilityContext
    {State : Type u} {Outcome : Type v}
    (context : PossibilityContext State Outcome) :
    PhysicalPossibilityContext State Outcome where
  physicallyPossible := context.physicallyPossible

/--
A completeness classification is an extra input. Adding it does not alter the
physical possibilities of the selected state.
-/
def PhysicalPossibilityContext.withCompleteness
    {State : Type u} {Outcome : Type v}
    (context : PhysicalPossibilityContext State Outcome)
    (stateComplete : State → Prop) :
    PossibilityContext State Outcome where
  stateComplete := stateComplete
  physicallyPossible := context.physicallyPossible

def PhysicalPossibilityContext.PhysicallyBranchesAt
    {State : Type u} {Outcome : Type v}
    (context : PhysicalPossibilityContext State Outcome)
    (state : State) : Prop :=
  ∃ first second,
    context.physicallyPossible state first ∧
      context.physicallyPossible state second ∧
        first ≠ second

def PossibilityContext.PhysicallyBranchesAt
    {State : Type u} {Outcome : Type v}
    (context : PossibilityContext State Outcome)
    (state : State) : Prop :=
  context.toPhysicalPossibilityContext.PhysicallyBranchesAt state

def PossibilityContext.OnticallyBranchesAt
    {State : Type u} {Outcome : Type v}
    (context : PossibilityContext State Outcome)
    (state : State) : Prop :=
  context.stateComplete state ∧ context.PhysicallyBranchesAt state

theorem physical_possibility_projection_preserves_branching
    {State : Type u} {Outcome : Type v}
    (context : PossibilityContext State Outcome)
    (state : State) :
    context.toPhysicalPossibilityContext.PhysicallyBranchesAt state ↔
      context.PhysicallyBranchesAt state :=
  Iff.rfl

def ProbabilisticDescription.PredictivelyBranchesAt
    {Description : Type u} {State : Type v} {Outcome : Type w}
    (description :
      ProbabilisticDescription Description State Outcome)
    (model : Description) (state : State) : Prop :=
  ∃ first second,
    description.assignsPositiveWeight model state first ∧
      description.assignsPositiveWeight model state second ∧
        first ≠ second

/-- Support soundness never needs an ontic-completeness classification. -/
def ProbabilisticDescription.PhysicallySoundFor
    {Description : Type u} {State : Type v} {Outcome : Type w}
    (description :
      ProbabilisticDescription Description State Outcome)
    (possibility : PhysicalPossibilityContext State Outcome)
    (model : Description) : Prop :=
  forall state outcome,
    description.assignsPositiveWeight model state outcome ->
      possibility.physicallyPossible state outcome

def ProbabilisticDescription.SoundFor
    {Description : Type u} {State : Type v} {Outcome : Type w}
    (description :
      ProbabilisticDescription Description State Outcome)
    (possibility : PossibilityContext State Outcome)
    (model : Description) : Prop :=
  description.PhysicallySoundFor possibility.toPhysicalPossibilityContext model

theorem soundness_is_preserved_by_forgetting_state_completeness
    {Description : Type u} {State : Type v} {Outcome : Type w}
    (description :
      ProbabilisticDescription Description State Outcome)
    (possibility : PossibilityContext State Outcome)
    (model : Description) :
    description.PhysicallySoundFor
        possibility.toPhysicalPossibilityContext model ↔
      description.SoundFor possibility model :=
  Iff.rfl

def ProbabilisticDescription.CoversPossibilitiesOf
    {Description : Type u} {State : Type v} {Outcome : Type w}
    (description :
      ProbabilisticDescription Description State Outcome)
    (possibility : PossibilityContext State Outcome)
    (model : Description) : Prop :=
  forall state outcome,
    possibility.physicallyPossible state outcome ->
      description.assignsPositiveWeight model state outcome

def ProbabilisticDescription.ExactFor
    {Description : Type u} {State : Type v} {Outcome : Type w}
    (description :
      ProbabilisticDescription Description State Outcome)
    (possibility : PossibilityContext State Outcome)
    (model : Description) : Prop :=
  ∀ state outcome,
    description.assignsPositiveWeight model state outcome ↔
      possibility.physicallyPossible state outcome

theorem exact_support_iff_sound_and_covering
    {Description : Type u} {State : Type v} {Outcome : Type w}
    (description :
      ProbabilisticDescription Description State Outcome)
    (possibility : PossibilityContext State Outcome)
    (model : Description) :
    description.ExactFor possibility model ↔
      description.SoundFor possibility model ∧
        description.CoversPossibilitiesOf possibility model := by
  constructor
  · intro exact
    exact
      ⟨fun state outcome assigned => (exact state outcome).1 assigned,
        fun state outcome possible => (exact state outcome).2 possible⟩
  · rintro ⟨sound, covering⟩ state outcome
    exact ⟨sound state outcome, covering state outcome⟩

theorem physically_sound_predictive_branching_implies_physical_branching
    {Description : Type u} {State : Type v} {Outcome : Type w}
    (description :
      ProbabilisticDescription Description State Outcome)
    (possibility : PhysicalPossibilityContext State Outcome)
    (model : Description) (state : State)
    (sound : description.PhysicallySoundFor possibility model)
    (branching : description.PredictivelyBranchesAt model state) :
    possibility.PhysicallyBranchesAt state := by
  obtain ⟨first, second, firstWeight, secondWeight, distinct⟩ := branching
  exact
    ⟨first, second,
      sound state first firstWeight,
      sound state second secondWeight,
      distinct⟩

theorem sound_predictive_branching_implies_physical_branching
    {Description : Type u} {State : Type v} {Outcome : Type w}
    (description :
      ProbabilisticDescription Description State Outcome)
    (possibility : PossibilityContext State Outcome)
    (model : Description) (state : State)
    (sound : description.SoundFor possibility model)
    (branching : description.PredictivelyBranchesAt model state) :
    possibility.PhysicallyBranchesAt state :=
  physically_sound_predictive_branching_implies_physical_branching
    description possibility.toPhysicalPossibilityContext model state sound branching

theorem physical_branching_is_ontic_only_with_explicit_completeness
    {State : Type u} {Outcome : Type v}
    (possibility : PhysicalPossibilityContext State Outcome)
    (stateComplete : State → Prop) (state : State)
    (complete : stateComplete state)
    (branching : possibility.PhysicallyBranchesAt state) :
    (possibility.withCompleteness stateComplete).OnticallyBranchesAt state :=
  ⟨complete, branching⟩

theorem complete_state_and_sound_prediction_imply_ontic_branching
    {Description : Type u} {State : Type v} {Outcome : Type w}
    (description :
      ProbabilisticDescription Description State Outcome)
    (possibility : PossibilityContext State Outcome)
    (model : Description) (state : State)
    (complete : possibility.stateComplete state)
    (sound : description.SoundFor possibility model)
    (branching : description.PredictivelyBranchesAt model state) :
    possibility.OnticallyBranchesAt state :=
  ⟨complete,
    sound_predictive_branching_implies_physical_branching
      description possibility model state sound branching⟩

theorem complete_state_and_exact_prediction_imply_ontic_branching
    {Description : Type u} {State : Type v} {Outcome : Type w}
    (description :
      ProbabilisticDescription Description State Outcome)
    (possibility : PossibilityContext State Outcome)
    (model : Description) (state : State)
    (complete : possibility.stateComplete state)
    (exact : description.ExactFor possibility model)
    (branching : description.PredictivelyBranchesAt model state) :
    possibility.OnticallyBranchesAt state :=
  complete_state_and_sound_prediction_imply_ontic_branching
    description possibility model state complete
      (exact_support_iff_sound_and_covering
        description possibility model |>.1 exact |>.1)
      branching

namespace Countermodels

inductive TestState where
  | selected
  | branching
  | incomplete
  | control
deriving DecidableEq

inductive TestDescription where
  | overinclusive
  | restricted
  | exactControl
deriving DecidableEq

inductive Outcome where
  | realized
  | spurious
  | control
deriving DecidableEq

def deterministicPossibility : PossibilityContext TestState Outcome where
  stateComplete
    | .selected => True
    | .control => True
    | _ => False
  physicallyPossible
    | .selected, outcome => outcome = .realized
    | .control, outcome => outcome = .control
    | _, _ => False

def unsoundBranchingDescription :
    ProbabilisticDescription TestDescription TestState Outcome where
  assignsPositiveWeight
    | .overinclusive, .selected, .realized => True
    | .overinclusive, .selected, .spurious => True
    | .overinclusive, .control, .control => True
    | .exactControl, .control, .control => True
    | _, _, _ => False

theorem probability_roles_distinguish_states_outcomes_and_descriptions :
    deterministicPossibility.stateComplete .selected ∧
      deterministicPossibility.stateComplete .control ∧
      ¬deterministicPossibility.stateComplete .incomplete ∧
      deterministicPossibility.physicallyPossible .selected .realized ∧
      ¬deterministicPossibility.physicallyPossible .selected .spurious ∧
      deterministicPossibility.physicallyPossible .control .control ∧
      ¬deterministicPossibility.physicallyPossible .selected .control ∧
      unsoundBranchingDescription.assignsPositiveWeight
        .overinclusive .selected .realized ∧
      unsoundBranchingDescription.assignsPositiveWeight
        .overinclusive .selected .spurious ∧
      unsoundBranchingDescription.assignsPositiveWeight
        .overinclusive .control .control ∧
      unsoundBranchingDescription.assignsPositiveWeight
        .exactControl .control .control ∧
      ¬unsoundBranchingDescription.assignsPositiveWeight
        .restricted .selected .realized := by
  simp [deterministicPossibility, unsoundBranchingDescription]

theorem prediction_branches :
    unsoundBranchingDescription.PredictivelyBranchesAt
      .overinclusive .selected := by
  exact ⟨.realized, .spurious, trivial, trivial,
    by intro equality; cases equality⟩

theorem physical_possibility_does_not_branch :
    ¬deterministicPossibility.PhysicallyBranchesAt .selected := by
  intro branching
  obtain ⟨first, second, firstPossible, secondPossible, distinct⟩ := branching
  exact distinct (firstPossible.trans secondPossible.symm)

theorem stochastic_prediction_does_not_imply_ontic_indeterminism :
    unsoundBranchingDescription.PredictivelyBranchesAt
        .overinclusive .selected ∧
      ¬deterministicPossibility.OnticallyBranchesAt .selected :=
  ⟨prediction_branches,
    fun branching => physical_possibility_does_not_branch branching.2⟩

theorem countermodel_description_is_not_sound :
    ¬unsoundBranchingDescription.SoundFor
      deterministicPossibility .overinclusive := by
  intro sound
  have spuriousPossible := sound .selected .spurious trivial
  cases spuriousPossible

theorem countermodel_description_covers_every_physical_possibility :
    unsoundBranchingDescription.CoversPossibilitiesOf
      deterministicPossibility .overinclusive := by
  intro state outcome possible
  cases state <;> cases outcome <;>
    simp [deterministicPossibility, unsoundBranchingDescription] at *

theorem coverage_without_soundness_does_not_turn_prediction_into_ontic_branching :
    unsoundBranchingDescription.CoversPossibilitiesOf
        deterministicPossibility .overinclusive ∧
      unsoundBranchingDescription.PredictivelyBranchesAt
        .overinclusive .selected ∧
      ¬deterministicPossibility.OnticallyBranchesAt .selected :=
  ⟨countermodel_description_covers_every_physical_possibility,
    prediction_branches,
    fun branching => physical_possibility_does_not_branch branching.2⟩

def soundButNoncoveringDescription :
    ProbabilisticDescription TestDescription TestState Outcome where
  assignsPositiveWeight
    | .restricted, .branching, .realized => True
    | .restricted, .control, .control => True
    | .exactControl, .control, .control => True
    | _, _, _ => False

def twoOutcomePossibility : PossibilityContext TestState Outcome where
  stateComplete
    | .branching => True
    | .control => True
    | _ => False
  physicallyPossible
    | .branching, .realized => True
    | .branching, .spurious => True
    | .control, .control => True
    | _, _ => False

/--
The same survival/escape support can be completed with the opposite selected
state-completeness classification while preserving a meaningful control.
-/
def incompleteClassificationOfSameTwoOutcomes :
    PossibilityContext TestState Outcome :=
  { twoOutcomePossibility with
      stateComplete := fun state => state = .control }

theorem identical_outcome_support_allows_opposite_ontic_classifications :
    incompleteClassificationOfSameTwoOutcomes.toPhysicalPossibilityContext =
        twoOutcomePossibility.toPhysicalPossibilityContext ∧
      twoOutcomePossibility.OnticallyBranchesAt .branching ∧
        ¬incompleteClassificationOfSameTwoOutcomes.OnticallyBranchesAt
            .branching ∧
          (twoOutcomePossibility.toPhysicalPossibilityContext
            |>.PhysicallyBranchesAt .branching) := by
  have physical :
      twoOutcomePossibility.toPhysicalPossibilityContext
        |>.PhysicallyBranchesAt .branching :=
    ⟨.realized, .spurious, trivial, trivial, by decide⟩
  refine ⟨rfl, ⟨trivial, physical⟩, ?_, physical⟩
  intro branching
  have complete := branching.1
  simp [incompleteClassificationOfSameTwoOutcomes] at complete

theorem countermodel_description_is_sound :
    soundButNoncoveringDescription.SoundFor
      twoOutcomePossibility .restricted := by
  change ∀ state outcome,
    soundButNoncoveringDescription.assignsPositiveWeight .restricted state outcome →
      twoOutcomePossibility.physicallyPossible state outcome
  intro state outcome assigned
  cases state <;> cases outcome <;>
    simp [soundButNoncoveringDescription, twoOutcomePossibility] at *

theorem countermodel_description_does_not_cover_every_possibility :
    ¬soundButNoncoveringDescription.CoversPossibilitiesOf
      twoOutcomePossibility .restricted := by
  intro covering
  have weighted := covering .branching .spurious trivial
  cases weighted

theorem soundness_does_not_imply_coverage :
    soundButNoncoveringDescription.SoundFor
        twoOutcomePossibility .restricted ∧
      ¬soundButNoncoveringDescription.CoversPossibilitiesOf
        twoOutcomePossibility .restricted :=
  ⟨countermodel_description_is_sound,
    countermodel_description_does_not_cover_every_possibility⟩

def incompleteTwoOutcomePossibility :
    PossibilityContext TestState Outcome where
  stateComplete
    | .control => True
    | _ => False
  physicallyPossible
    | .incomplete, .realized => True
    | .incomplete, .spurious => True
    | .control, .control => True
    | _, _ => False

theorem incomplete_probability_scope_retains_complete_control_state :
    ¬incompleteTwoOutcomePossibility.stateComplete .incomplete ∧
      incompleteTwoOutcomePossibility.physicallyPossible
        .incomplete .realized ∧
      incompleteTwoOutcomePossibility.physicallyPossible
        .incomplete .spurious ∧
      incompleteTwoOutcomePossibility.stateComplete .control ∧
      incompleteTwoOutcomePossibility.physicallyPossible
        .control .control ∧
      ¬incompleteTwoOutcomePossibility.physicallyPossible
        .control .realized := by
  simp [incompleteTwoOutcomePossibility]

theorem incomplete_state_physically_branches :
    incompleteTwoOutcomePossibility.PhysicallyBranchesAt .incomplete :=
  ⟨.realized, .spurious, trivial, trivial,
    by intro equality; cases equality⟩

theorem branching_relative_to_an_incomplete_state_is_not_ontic_branching :
    incompleteTwoOutcomePossibility.PhysicallyBranchesAt .incomplete ∧
      ¬incompleteTwoOutcomePossibility.OnticallyBranchesAt .incomplete :=
  ⟨incomplete_state_physically_branches, fun branching => branching.1⟩

end Countermodels

end PhysicsLogic.Philosophy.Probability
