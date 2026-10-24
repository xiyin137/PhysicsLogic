import PhysicsLogic.Philosophy.Representation

/-!
Archived mathematical-representation extensions removed from the active
package after a semantic-client audit. No active paper or framework consumed
the proposition that every physically possible state has an admissible
mathematical representative, the converse grounding of every mathematically
admissible representative, or the proposition that one physical state has two
distinct representatives in the same selected system and regime.

Einstein 1905 and Hohenberg-Kohn 1964 exercise representation soundness and
concrete physically sound representatives, but neither deductive route uses
these global extensions. They remain executable historical prototypes and
should return only after independent paper routes determine their physical
scope. Hohenberg-Kohn's actual representability caveat remains active through
its paper-local `PositiveNormalizationEntailsGroundStateRepresentability`
proposition rather than this generic converse.
-/

set_option autoImplicit false

namespace PhysicsLogic.Deprecated.MathematicalRepresentationExtensions

open PhysicsLogic.Philosophy.Representation

universe u v w x

def RepresentationCompleteAt
    {System : Type u} {PhysicalState : Type v}
    {MathematicalRepresentation : Type w} {Regime : Type x}
    (context :
      MathematicalRepresentationContext
        System PhysicalState MathematicalRepresentation Regime)
    (system : System) (regime : Regime) : Prop :=
  ∀ physical,
    context.physicallyPossibleAt physical system regime →
      ∃ mathematical,
        context.mathematicallyAdmissibleAt mathematical regime ∧
          context.representsAt mathematical physical system regime

/-- Every admissible mathematical object has a represented physical subject. -/
def MathematicalAdmissibilityGroundedAt
    {System : Type u} {PhysicalState : Type v}
    {MathematicalRepresentation : Type w} {Regime : Type x}
    (context :
      MathematicalRepresentationContext
        System PhysicalState MathematicalRepresentation Regime)
    (system : System) (regime : Regime) : Prop :=
  ∀ mathematical,
    context.mathematicallyAdmissibleAt mathematical regime →
      ∃ physical,
        context.physicallyPossibleAt physical system regime ∧
          context.representsAt mathematical physical system regime

def NonuniqueRepresentationAt
    {System : Type u} {PhysicalState : Type v}
    {MathematicalRepresentation : Type w} {Regime : Type x}
    (context :
      MathematicalRepresentationContext
        System PhysicalState MathematicalRepresentation Regime)
    (physical : PhysicalState) (system : System) (regime : Regime) : Prop :=
  ∃ first second,
    first ≠ second ∧
      context.PhysicallySoundRepresentationAt
        first physical system regime ∧
      context.PhysicallySoundRepresentationAt
        second physical system regime

theorem physically_possible_state_has_admissible_representation
    {System : Type u} {PhysicalState : Type v}
    {MathematicalRepresentation : Type w} {Regime : Type x}
    (context :
      MathematicalRepresentationContext
        System PhysicalState MathematicalRepresentation Regime)
    (physical : PhysicalState) (system : System) (regime : Regime)
    (possible : context.physicallyPossibleAt physical system regime)
    (complete : RepresentationCompleteAt context system regime) :
    ∃ mathematical,
      context.PhysicallySoundRepresentationAt
        mathematical physical system regime := by
  obtain ⟨mathematical, admissible, represents⟩ :=
    complete physical possible
  exact ⟨mathematical, admissible, represents, possible⟩

theorem grounded_mathematical_admissibility_has_physical_representative
    {System : Type u} {PhysicalState : Type v}
    {MathematicalRepresentation : Type w} {Regime : Type x}
    (context :
      MathematicalRepresentationContext
        System PhysicalState MathematicalRepresentation Regime)
    (mathematical : MathematicalRepresentation)
    (system : System) (regime : Regime)
    (admissible :
      context.mathematicallyAdmissibleAt mathematical regime)
    (grounded :
      MathematicalAdmissibilityGroundedAt context system regime) :
    ∃ physical,
      context.PhysicallySoundRepresentationAt
        mathematical physical system regime := by
  obtain ⟨physical, possible, represents⟩ :=
    grounded mathematical admissible
  exact ⟨physical, admissible, represents, possible⟩

namespace Countermodels

def soundWithoutGrounding :
    MathematicalRepresentationContext Unit Unit Bool Unit where
  physicallyPossibleAt := fun _ _ _ => True
  mathematicallyAdmissibleAt := fun _ _ => True
  representsAt := fun mathematical _ _ _ => mathematical = false

theorem representation_soundness_does_not_imply_admissibility_grounding :
    soundWithoutGrounding.RepresentationSoundAt () () ∧
      ¬MathematicalAdmissibilityGroundedAt soundWithoutGrounding () () := by
  constructor
  · intro mathematical physical admissible represents
    trivial
  · intro grounding
    obtain ⟨physical, possible, represents⟩ := grounding true trivial
    simp [soundWithoutGrounding] at represents

def groundingWithoutSoundness :
    MathematicalRepresentationContext Unit Bool Unit Unit where
  physicallyPossibleAt := fun physical _ _ => physical = false
  mathematicallyAdmissibleAt := fun _ _ => True
  representsAt := fun _ _ _ _ => True

theorem admissibility_grounding_does_not_imply_representation_soundness :
    MathematicalAdmissibilityGroundedAt groundingWithoutSoundness () () ∧
      ¬groundingWithoutSoundness.RepresentationSoundAt () () := by
  constructor
  · intro mathematical admissible
    exact ⟨false, rfl, trivial⟩
  · intro sound
    have impossible := sound () true trivial trivial
    simp [groundingWithoutSoundness] at impossible

inductive TwoMathematicalRepresentations where
  | first
  | second
deriving DecidableEq

def nonuniquePhysicalRepresentation :
    MathematicalRepresentationContext
      Unit Unit TwoMathematicalRepresentations Unit where
  physicallyPossibleAt := fun _ _ _ => True
  mathematicallyAdmissibleAt := fun _ _ => True
  representsAt := fun _ _ _ _ => True

theorem one_physical_state_can_have_distinct_mathematical_representatives :
    NonuniqueRepresentationAt nonuniquePhysicalRepresentation () () () := by
  refine ⟨.first, .second, ?_, ?_, ?_⟩
  · intro equality
    cases equality
  · exact ⟨trivial, trivial, trivial⟩
  · exact ⟨trivial, trivial, trivial⟩

end Countermodels

end PhysicsLogic.Deprecated.MathematicalRepresentationExtensions
