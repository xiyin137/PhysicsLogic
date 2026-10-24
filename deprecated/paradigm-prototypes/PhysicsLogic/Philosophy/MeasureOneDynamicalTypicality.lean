import PhysicsLogic.Philosophy.ProbabilityRoles

/-!
Archived typicality prototype removed from the active package after a
semantic-client audit found no paper, framework, or non-aggregate foundation
user. Its exact `measureOne` predicate and unrelated `dynamicallyReached`
relation are stronger than the paper-selected small-exception semantics used
independently by Everett 1957 and Dürr-Goldstein-Zanghì 1992. The active
minimal contract is `TypicalitySelectionContext` in
`PhysicsLogic.Philosophy.ProbabilityRoles`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Deprecated.MeasureOneDynamicalTypicality

open PhysicsLogic.Philosophy.ProbabilityRoles

universe uState uProperty uEnsemble

structure TypicalityContext
    (State : Type uState) (Property : Type uProperty)
    (Ensemble : Type uEnsemble) where
  typical : Ensemble → State → Prop
  hasProperty : State → Property → Prop
  measureOne : Ensemble → Property → Prop
  dynamicallyReached : State → State → Prop

variable
  {State : Type uState} {Property : Type uProperty}
  {Ensemble : Type uEnsemble}

def TypicalityContext.toSelectionContext
    (context : TypicalityContext State Property Ensemble) :
    TypicalitySelectionContext State Property Ensemble where
  typical := context.typical
  hasProperty := context.hasProperty
  propertyTypicalFor := context.measureOne

def TypicalityContext.MeasureOneImpliesTypicalProperty
    (context : TypicalityContext State Property Ensemble) : Prop :=
  ∀ ensemble property,
    context.measureOne ensemble property →
      ∀ state,
        context.typical ensemble state →
          context.hasProperty state property

def TypicalityContext.UniversalProperty
    (context : TypicalityContext State Property Ensemble)
    (property : Property) : Prop :=
  ∀ state, context.hasProperty state property

theorem typical_state_has_measure_one_property_through_bridge
    (context : TypicalityContext State Property Ensemble)
    (ensemble : Ensemble) (state : State) (property : Property)
    (measureOne : context.measureOne ensemble property)
    (typical : context.typical ensemble state)
    (bridge : context.MeasureOneImpliesTypicalProperty) :
    context.hasProperty state property :=
  bridge ensemble property measureOne state typical

namespace Countermodels

inductive TestState where
  | typical
  | exceptional
deriving DecidableEq

def measureOneButNotUniversal :
    TypicalityContext TestState Unit Unit where
  typical := fun _ state => state = .typical
  hasProperty := fun state _ => state = .typical
  measureOne := fun _ _ => True
  dynamicallyReached := fun _ _ => False

theorem measure_one_property_holds_for_typical_states :
    measureOneButNotUniversal.MeasureOneImpliesTypicalProperty := by
  intro ensemble property measureOne state typical
  exact typical

theorem measure_one_property_is_not_universal :
    ¬measureOneButNotUniversal.UniversalProperty () := by
  intro universal
  have exceptional := universal .exceptional
  cases exceptional

theorem measure_one_does_not_mean_every_state_or_dynamical_approach :
    measureOneButNotUniversal.measureOne () () ∧
      ¬measureOneButNotUniversal.UniversalProperty () ∧
      ¬measureOneButNotUniversal.dynamicallyReached
        .exceptional .typical :=
  ⟨trivial, measure_one_property_is_not_universal, id⟩

end Countermodels

end PhysicsLogic.Deprecated.MeasureOneDynamicalTypicality
