import PhysicsLogic.Philosophy.Determination

/-!
# Deprecated Determination Extensions

The active shared core retains scoped exact determination because independent
Hohenberg-Kohn and density-functional routes use it. Global determination and
generic property recovery had no paper clients. Equivalence-qualified
determination had only one client, Runge-Gross 1984, which now owns a narrower
paper-local gauge context. These declarations remain available until
independent primary papers require common semantics.
-/

set_option autoImplicit false

namespace PhysicsLogic.Philosophy.Determination

universe u v w

def DeterminationContext.GloballyDetermines
    {FullDescription : Type u} {ReducedDescription : Type v}
    {Condition : Type w}
    (context :
      DeterminationContext FullDescription ReducedDescription Condition) :
    Prop :=
  forall condition, context.ReducedDeterminesFullAt condition

def DeterminationContext.PropertyRecoverableAt
    {FullDescription : Type u} {ReducedDescription : Type v}
    {Condition : Type w}
    (context :
      DeterminationContext FullDescription ReducedDescription Condition)
    (condition : Condition) (property : FullDescription -> Prop) : Prop :=
  exists reducedProperty : ReducedDescription -> Prop,
    forall full,
      context.admissible full condition ->
        (reducedProperty (context.reduce full) ↔ property full)

theorem determination_makes_admissible_properties_recoverable
    {FullDescription : Type u} {ReducedDescription : Type v}
    {Condition : Type w}
    (context :
      DeterminationContext FullDescription ReducedDescription Condition)
    (condition : Condition)
    (determines : context.ReducedDeterminesFullAt condition)
    (property : FullDescription -> Prop) :
    context.PropertyRecoverableAt condition property := by
  refine ⟨fun reduced =>
    ∃ full,
      context.admissible full condition ∧
        context.reduce full = reduced ∧ property full, ?_⟩
  intro full admissible
  constructor
  · rintro ⟨witness, witnessAdmissible, sameReduced, witnessProperty⟩
    have sameFull :=
      determines witness full witnessAdmissible admissible sameReduced
    simpa [sameFull] using witnessProperty
  · intro fullProperty
    exact ⟨full, admissible, rfl, fullProperty⟩

structure DeterminationUpToContext
    (FullDescription : Type u) (ReducedDescription : Type v)
    (Condition : Type w) where
  reduce : FullDescription -> ReducedDescription
  admissible : FullDescription -> Condition -> Prop
  equivalent : FullDescription -> FullDescription -> Condition -> Prop

def DeterminationUpToContext.EquivalenceLawsAt
    {FullDescription : Type u} {ReducedDescription : Type v}
    {Condition : Type w}
    (context :
      DeterminationUpToContext FullDescription ReducedDescription Condition)
    (condition : Condition) : Prop :=
  (forall full,
      context.admissible full condition ->
        context.equivalent full full condition) ∧
    (forall left right,
      context.admissible left condition ->
        context.admissible right condition ->
          context.equivalent left right condition ->
            context.equivalent right left condition) ∧
      (forall first second third,
        context.admissible first condition ->
          context.admissible second condition ->
            context.admissible third condition ->
              context.equivalent first second condition ->
                context.equivalent second third condition ->
                  context.equivalent first third condition)

def DeterminationUpToContext.ReducedDeterminesFullUpToAt
    {FullDescription : Type u} {ReducedDescription : Type v}
    {Condition : Type w}
    (context :
      DeterminationUpToContext FullDescription ReducedDescription Condition)
    (condition : Condition) : Prop :=
  forall left right,
    context.admissible left condition ->
      context.admissible right condition ->
        context.reduce left = context.reduce right ->
          context.equivalent left right condition

def DeterminationUpToContext.EquivalentDescriptionsHaveSameReductionAt
    {FullDescription : Type u} {ReducedDescription : Type v}
    {Condition : Type w}
    (context :
      DeterminationUpToContext FullDescription ReducedDescription Condition)
    (condition : Condition) : Prop :=
  forall left right,
    context.admissible left condition ->
      context.admissible right condition ->
        context.equivalent left right condition ->
          context.reduce left = context.reduce right

def DeterminationUpToContext.ReducedClassifiesFullUpToAt
    {FullDescription : Type u} {ReducedDescription : Type v}
    {Condition : Type w}
    (context :
      DeterminationUpToContext FullDescription ReducedDescription Condition)
    (condition : Condition) : Prop :=
  forall left right,
    context.admissible left condition ->
      context.admissible right condition ->
        (context.reduce left = context.reduce right ↔
          context.equivalent left right condition)

def DeterminationUpToContext.GloballyDeterminesUpTo
    {FullDescription : Type u} {ReducedDescription : Type v}
    {Condition : Type w}
    (context :
      DeterminationUpToContext FullDescription ReducedDescription Condition) :
    Prop :=
  forall condition, context.ReducedDeterminesFullUpToAt condition

def DeterminationUpToContext.PropertyInvariantAt
    {FullDescription : Type u} {ReducedDescription : Type v}
    {Condition : Type w}
    (context :
      DeterminationUpToContext FullDescription ReducedDescription Condition)
    (condition : Condition) (property : FullDescription -> Prop) : Prop :=
  forall left right,
    context.admissible left condition ->
      context.admissible right condition ->
        context.equivalent left right condition ->
          (property left ↔ property right)

def DeterminationUpToContext.InvariantPropertyRecoverableAt
    {FullDescription : Type u} {ReducedDescription : Type v}
    {Condition : Type w}
    (context :
      DeterminationUpToContext FullDescription ReducedDescription Condition)
    (condition : Condition) (property : FullDescription -> Prop) : Prop :=
  exists reducedProperty : ReducedDescription -> Prop,
    forall full,
      context.admissible full condition ->
        (reducedProperty (context.reduce full) ↔ property full)

theorem determination_and_soundness_make_reduction_a_complete_invariant
    {FullDescription : Type u} {ReducedDescription : Type v}
    {Condition : Type w}
    (context :
      DeterminationUpToContext FullDescription ReducedDescription Condition)
    (condition : Condition)
    (determines : context.ReducedDeterminesFullUpToAt condition)
    (sound : context.EquivalentDescriptionsHaveSameReductionAt condition) :
    context.ReducedClassifiesFullUpToAt condition := by
  intro left right leftAdmissible rightAdmissible
  exact
    ⟨determines left right leftAdmissible rightAdmissible,
      sound left right leftAdmissible rightAdmissible⟩

theorem determination_up_to_equivalence_recovers_invariant_properties
    {FullDescription : Type u} {ReducedDescription : Type v}
    {Condition : Type w}
    (context :
      DeterminationUpToContext FullDescription ReducedDescription Condition)
    (condition : Condition)
    (determines : context.ReducedDeterminesFullUpToAt condition)
    (property : FullDescription -> Prop)
    (invariant : context.PropertyInvariantAt condition property) :
    context.InvariantPropertyRecoverableAt condition property := by
  refine ⟨fun reduced =>
    ∃ full,
      context.admissible full condition ∧
        context.reduce full = reduced ∧ property full, ?_⟩
  intro full fullAdmissible
  constructor
  · rintro ⟨witness, witnessAdmissible, sameReduced, witnessProperty⟩
    have equivalent :=
      determines witness full witnessAdmissible fullAdmissible sameReduced
    exact
      (invariant witness full witnessAdmissible fullAdmissible equivalent).mp
        witnessProperty
  · intro fullProperty
    exact ⟨full, fullAdmissible, rfl, fullProperty⟩

def DeterminationContext.toDeterminationUpToEqualityContext
    {FullDescription : Type u} {ReducedDescription : Type v}
    {Condition : Type w}
    (context :
      DeterminationContext FullDescription ReducedDescription Condition) :
    DeterminationUpToContext FullDescription ReducedDescription Condition where
  reduce := context.reduce
  admissible := context.admissible
  equivalent := fun left right _condition => left = right

theorem exact_determination_realizes_determination_up_to_equality
    {FullDescription : Type u} {ReducedDescription : Type v}
    {Condition : Type w}
    (context :
      DeterminationContext FullDescription ReducedDescription Condition)
    (condition : Condition)
    (determines : context.ReducedDeterminesFullAt condition) :
    context.toDeterminationUpToEqualityContext
      |>.ReducedDeterminesFullUpToAt condition :=
  determines

namespace Countermodels

theorem restricted_determination_does_not_imply_global_determination :
    restrictedDetermination.ReducedDeterminesFullAt .restricted ∧
      ¬restrictedDetermination.GloballyDetermines :=
  ⟨reduced_variable_determines_on_restricted_class,
    by
      intro global
      exact
        reduced_variable_does_not_determine_on_unrestricted_class
          (global .unrestricted)⟩

inductive GaugeVariant where
  | first
  | second
deriving DecidableEq

def quotientDetermination :
    DeterminationUpToContext GaugeVariant Unit Unit where
  reduce := fun _ => ()
  admissible := fun _ _ => True
  equivalent := fun _ _ _ => True

theorem quotient_relation_obeys_equivalence_laws :
    quotientDetermination.EquivalenceLawsAt () := by
  exact ⟨fun _ _ => trivial, fun _ _ _ _ _ => trivial,
    fun _ _ _ _ _ _ _ _ => trivial⟩

theorem quotient_reduction_determines_only_up_to_equivalence :
    quotientDetermination.ReducedDeterminesFullUpToAt () := by
  intro left right leftAdmissible rightAdmissible sameReduced
  trivial

theorem quotient_equivalence_preserves_reduction :
    quotientDetermination.EquivalentDescriptionsHaveSameReductionAt () := by
  intro left right leftAdmissible rightAdmissible equivalent
  rfl

theorem determination_up_to_equivalence_does_not_imply_exact_identity :
    quotientDetermination.ReducedDeterminesFullUpToAt () ∧
      quotientDetermination.reduce .first =
        quotientDetermination.reduce .second ∧
      quotientDetermination.equivalent .first .second () ∧
      GaugeVariant.first ≠ GaugeVariant.second := by
  exact
    ⟨quotient_reduction_determines_only_up_to_equivalence,
      rfl, trivial, by intro equality; cases equality⟩

def gaugeVariantProperty : GaugeVariant -> Prop
  | .first => True
  | .second => False

theorem gauge_variant_property_is_not_recoverable_from_the_quotient :
    ¬quotientDetermination.InvariantPropertyRecoverableAt
      () gaugeVariantProperty := by
  intro recoverable
  rcases recoverable with ⟨reducedProperty, recovers⟩
  have reducedHolds : reducedProperty () :=
    (recovers .first trivial).mpr trivial
  exact (recovers .second trivial).mp reducedHolds

def restrictedDeterminationUpToEquality :
    DeterminationUpToContext FullDescription Unit Condition :=
  restrictedDetermination.toDeterminationUpToEqualityContext

theorem restricted_determination_up_to_equivalence_is_not_global :
    restrictedDeterminationUpToEquality.ReducedDeterminesFullUpToAt
        .restricted ∧
      ¬restrictedDeterminationUpToEquality.GloballyDeterminesUpTo := by
  constructor
  · exact reduced_variable_determines_on_restricted_class
  · intro global
    exact
      reduced_variable_does_not_determine_on_unrestricted_class
        (global .unrestricted)

end Countermodels

end PhysicsLogic.Philosophy.Determination
