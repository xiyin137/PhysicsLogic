/-!
# Description-Relative Particle Content

Particle content may depend on a physically selected particle description
even when the physical system and state are held fixed. The definitions here
do not make particle content arbitrary or observer-consciousness dependent:
both descriptions must apply to the same system, and positive content and
nonvacuum status must be supplied explicitly.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.ParticleContent

universe uDescription uSystem uState uOccupation

structure ParticleContentContext
    (Description : Type uDescription) (System : Type uSystem)
    (State : Type uState) (Occupation : Type uOccupation) where
  stateOfSystem : State → System → Prop
  descriptionAppliesTo : Description → System → Prop
  vacuumAccordingTo : Description → State → Prop
  occupationAccordingTo : Description → State → Occupation → Prop
  positiveOccupation : Occupation → Prop

variable
  {Description : Type uDescription} {System : Type uSystem}
  {State : Type uState} {Occupation : Type uOccupation}

def ParticleContentContext.PositiveParticleContentAccordingTo
    (context :
      ParticleContentContext Description System State Occupation)
    (description : Description) (state : State) : Prop :=
  ∃ occupation,
    context.occupationAccordingTo description state occupation ∧
      context.positiveOccupation occupation

/--
One state of one system is a vacuum under one applicable particle description
and has positive, nonvacuum particle content under another distinct applicable
description.
-/
def ParticleContentContext.DescriptionRelativeParticleContent
    (context :
      ParticleContentContext Description System State Occupation) : Prop :=
  ∃ first second system state occupation,
    first ≠ second ∧
      context.stateOfSystem state system ∧
        context.descriptionAppliesTo first system ∧
          context.descriptionAppliesTo second system ∧
            context.vacuumAccordingTo first state ∧
              context.occupationAccordingTo second state occupation ∧
                context.positiveOccupation occupation ∧
                  ¬context.vacuumAccordingTo second state

/--
A global invariance claim: every two particle descriptions applicable to the
same system assign the same vacuum status to each state of that system.
-/
def ParticleContentContext.ParticleVacuumStatusInvariant
    (context :
      ParticleContentContext Description System State Occupation) : Prop :=
  ∀ first second system state,
    context.stateOfSystem state system →
      context.descriptionAppliesTo first system →
        context.descriptionAppliesTo second system →
          (context.vacuumAccordingTo first state ↔
            context.vacuumAccordingTo second state)

theorem description_relative_particle_content_exposes_same_state_variation
    (context :
      ParticleContentContext Description System State Occupation)
    (relative : context.DescriptionRelativeParticleContent) :
    ∃ first second system state occupation,
      first ≠ second ∧
        context.stateOfSystem state system ∧
          context.descriptionAppliesTo first system ∧
            context.descriptionAppliesTo second system ∧
              context.vacuumAccordingTo first state ∧
                context.occupationAccordingTo second state occupation ∧
                  context.positiveOccupation occupation ∧
                    ¬context.vacuumAccordingTo second state :=
  relative

theorem description_relative_particle_content_refutes_vacuum_status_invariance
    (context :
      ParticleContentContext Description System State Occupation)
    (relative : context.DescriptionRelativeParticleContent) :
    ¬context.ParticleVacuumStatusInvariant := by
  intro invariant
  rcases relative with
    ⟨first, second, system, state, occupation, _distinct, stateOf,
      firstApplies, secondApplies, firstVacuum, _occupation, _positive,
      secondNonvacuum⟩
  exact secondNonvacuum
    ((invariant first second system state stateOf firstApplies secondApplies).1
      firstVacuum)

namespace Countermodels

inductive TestDescription where
  | first
  | second
  | control
deriving DecidableEq

inductive TestSystem where
  | selected
  | control
deriving DecidableEq

inductive TestState where
  | selected
  | control
deriving DecidableEq

inductive TestOccupation where
  | zero
  | positive
  | control
deriving DecidableEq

def positiveContentWithoutStatusVariation :
    ParticleContentContext
      TestDescription TestSystem TestState TestOccupation where
  stateOfSystem
    | .selected, .selected => True
    | .control, .control => True
    | _, _ => False
  descriptionAppliesTo
    | .first, .selected => True
    | .second, .selected => True
    | .control, .control => True
    | _, _ => False
  vacuumAccordingTo
    | .first, .selected => True
    | .second, .selected => True
    | .control, .control => True
    | _, _ => False
  occupationAccordingTo
    | .second, .selected, .positive => True
    | .control, .control, .control => True
    | _, _, _ => False
  positiveOccupation
    | .positive => True
    | .control => True
    | .zero => False

theorem two_descriptions_and_positive_content_do_not_supply_status_variation :
    (TestDescription.first ≠ TestDescription.second) ∧
      positiveContentWithoutStatusVariation.descriptionAppliesTo
        .first .selected ∧
      positiveContentWithoutStatusVariation.descriptionAppliesTo
        .second .selected ∧
      (positiveContentWithoutStatusVariation.PositiveParticleContentAccordingTo
        .second .selected) ∧
      ¬positiveContentWithoutStatusVariation.DescriptionRelativeParticleContent := by
  refine ⟨by decide, trivial, trivial, ?_, ?_⟩
  · exact ⟨.positive, trivial, trivial⟩
  · rintro
      ⟨firstDescription, secondDescription, system, state, occupation,
        distinct, stateOf,
        firstApplies, secondApplies, firstVacuum, assigned, positive,
        secondNonvacuum⟩
    cases secondDescription <;> cases state <;>
      simp [positiveContentWithoutStatusVariation]
        at assigned secondNonvacuum

def genuinelyRelativeContent :
    ParticleContentContext
      TestDescription TestSystem TestState TestOccupation where
  stateOfSystem
    | .selected, .selected => True
    | .control, .control => True
    | _, _ => False
  descriptionAppliesTo
    | .first, .selected => True
    | .second, .selected => True
    | .control, .control => True
    | _, _ => False
  vacuumAccordingTo
    | .first, .selected => True
    | .control, .control => True
    | _, _ => False
  occupationAccordingTo
    | .second, .selected, .positive => True
    | .control, .control, .control => True
    | _, _, _ => False
  positiveOccupation
    | .positive => True
    | .control => True
    | .zero => False

theorem finite_model_realizes_description_relative_particle_content :
    genuinelyRelativeContent.DescriptionRelativeParticleContent := by
  exact
    ⟨.first, .second, .selected, .selected, .positive,
      by decide, trivial, trivial, trivial, trivial, trivial, trivial, id⟩

theorem finite_relative_content_model_refutes_vacuum_status_invariance :
    ¬genuinelyRelativeContent.ParticleVacuumStatusInvariant :=
  description_relative_particle_content_refutes_vacuum_status_invariance
    genuinelyRelativeContent
      finite_model_realizes_description_relative_particle_content

theorem particle_content_distinguishes_descriptions_systems_states_and_occupations :
    genuinelyRelativeContent.stateOfSystem .selected .selected ∧
      ¬genuinelyRelativeContent.stateOfSystem .selected .control ∧
      genuinelyRelativeContent.descriptionAppliesTo .first .selected ∧
      genuinelyRelativeContent.descriptionAppliesTo .second .selected ∧
      genuinelyRelativeContent.vacuumAccordingTo .first .selected ∧
      ¬genuinelyRelativeContent.vacuumAccordingTo .second .selected ∧
      genuinelyRelativeContent.occupationAccordingTo
        .second .selected .positive ∧
      ¬genuinelyRelativeContent.positiveOccupation .zero ∧
      genuinelyRelativeContent.stateOfSystem .control .control ∧
      genuinelyRelativeContent.descriptionAppliesTo .control .control ∧
      genuinelyRelativeContent.vacuumAccordingTo .control .control ∧
      genuinelyRelativeContent.occupationAccordingTo
        .control .control .control ∧
      genuinelyRelativeContent.positiveOccupation .control := by
  simp [genuinelyRelativeContent]

end Countermodels

end PhysicsLogic.Paradigm.ParticleContent
