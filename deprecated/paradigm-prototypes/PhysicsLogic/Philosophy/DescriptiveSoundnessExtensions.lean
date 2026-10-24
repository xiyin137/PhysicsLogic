import PhysicsLogic.Philosophy.DescriptiveCompleteness

/-!
Archived description-soundness extensions removed from the active package
after a semantic-client and primary-source audit. No active paper or framework
used the proposition that every represented element is physically admissible.
In particular, this proposition is not EPR 1935's empirical correctness
criterion, which concerns agreement between theoretical conclusions and
experience.

These definitions remain executable historical prototypes. They should return
to the active philosophy layer only after independent papers determine their
physical meaning and scope.
-/

set_option autoImplicit false

namespace PhysicsLogic.Deprecated.DescriptiveSoundnessExtensions

open PhysicsLogic.Philosophy.DescriptiveCompleteness

universe uDescription uElement uRegime

variable
  {Description : Type uDescription}
  {Element : Type uElement}
  {Regime : Type uRegime}

/-- Every represented element is physically admissible in the selected regime. -/
def SoundAt
    (context : CompletenessContext Description Element Regime)
    (description : Description) (regime : Regime) : Prop :=
  ∀ element,
    context.representedBy description element regime →
      context.physicallyAdmissible element regime

/-- Both converse coverage and represented-element soundness hold. -/
def ExactAt
    (context : CompletenessContext Description Element Regime)
    (description : Description) (regime : Regime) : Prop :=
  context.CompleteAt description regime ∧
    SoundAt context description regime

namespace Countermodels

inductive TestElement where
  | represented
  | omitted
deriving DecidableEq

def soundButIncomplete :
    CompletenessContext Unit TestElement Unit where
  physicallyAdmissible := fun _ _ => True
  representedBy := fun _ element _ => element = .represented

theorem description_is_sound :
    SoundAt soundButIncomplete () () := by
  intro element represented
  trivial

theorem description_is_incomplete :
    soundButIncomplete.IncompleteAt () () :=
  ⟨.omitted, trivial, by
    intro equality
    cases equality⟩

theorem sound_representation_need_not_be_complete :
    SoundAt soundButIncomplete () () ∧
      ¬soundButIncomplete.CompleteAt () () :=
  ⟨description_is_sound,
    incompleteness_excludes_completeness
      soundButIncomplete () () description_is_incomplete⟩

end Countermodels

end PhysicsLogic.Deprecated.DescriptiveSoundnessExtensions
