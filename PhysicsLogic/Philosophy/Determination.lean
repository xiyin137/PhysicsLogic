/-!
# Determination by Reduced Variables

A reduced representation may determine a fuller description on a restricted
admissible class.  The restriction is part of the claim: determination in one
sector or under one condition is not silently promoted to global
determination.
-/

set_option autoImplicit false

namespace PhysicsLogic.Philosophy.Determination

universe u v w

structure DeterminationContext
    (FullDescription : Type u) (ReducedDescription : Type v)
    (Condition : Type w) where
  reduce : FullDescription → ReducedDescription
  admissible : FullDescription → Condition → Prop

def DeterminationContext.AdmissibleDomainInhabitedAt
    {FullDescription : Type u} {ReducedDescription : Type v}
    {Condition : Type w}
    (context :
      DeterminationContext FullDescription ReducedDescription Condition)
    (condition : Condition) : Prop :=
  ∃ full, context.admissible full condition

def DeterminationContext.ReducedInjectiveOnAdmissibleAt
    {FullDescription : Type u} {ReducedDescription : Type v}
    {Condition : Type w}
    (context :
      DeterminationContext FullDescription ReducedDescription Condition)
    (condition : Condition) : Prop :=
  ∀ left right,
    context.admissible left condition →
      context.admissible right condition →
        context.reduce left = context.reduce right →
          left = right

/--
A reduced description determines the full description only on a nonempty
admissible domain. Injectivity alone would hold vacuously if the declared
physical sector contained no full descriptions.
-/
def DeterminationContext.ReducedDeterminesFullAt
    {FullDescription : Type u} {ReducedDescription : Type v}
    {Condition : Type w}
    (context :
      DeterminationContext FullDescription ReducedDescription Condition)
    (condition : Condition) : Prop :=
  context.AdmissibleDomainInhabitedAt condition ∧
    context.ReducedInjectiveOnAdmissibleAt condition

theorem reduced_determination_has_admissible_full_description
    {FullDescription : Type u} {ReducedDescription : Type v}
    {Condition : Type w}
    (context :
      DeterminationContext FullDescription ReducedDescription Condition)
    (condition : Condition)
    (determines : context.ReducedDeterminesFullAt condition) :
    ∃ full, context.admissible full condition :=
  determines.1

theorem reduced_determination_is_injective_on_admissible_domain
    {FullDescription : Type u} {ReducedDescription : Type v}
    {Condition : Type w}
    (context :
      DeterminationContext FullDescription ReducedDescription Condition)
    (condition : Condition)
    (determines : context.ReducedDeterminesFullAt condition) :
    context.ReducedInjectiveOnAdmissibleAt condition :=
  determines.2

/-!
Some physical descriptions are determined only modulo a declared
equivalence. The relation, its compatibility with the reduction, and
nonemptiness of the physical domain are independent parts of such a claim.
-/

structure EquivalenceQualifiedDeterminationContext
    (FullDescription : Type u) (ReducedDescription : Type v)
    (Condition : Type w) where
  reduce : FullDescription → ReducedDescription
  admissible : FullDescription → Condition → Prop
  equivalent : FullDescription → FullDescription → Condition → Prop

namespace EquivalenceQualifiedDeterminationContext

def AdmissibleDomainInhabitedAt
    {FullDescription : Type u} {ReducedDescription : Type v}
    {Condition : Type w}
    (context :
      EquivalenceQualifiedDeterminationContext
        FullDescription ReducedDescription Condition)
    (condition : Condition) : Prop :=
  ∃ full, context.admissible full condition

def EquivalenceLawsAt
    {FullDescription : Type u} {ReducedDescription : Type v}
    {Condition : Type w}
    (context :
      EquivalenceQualifiedDeterminationContext
        FullDescription ReducedDescription Condition)
    (condition : Condition) : Prop :=
  (∀ full,
      context.admissible full condition →
        context.equivalent full full condition) ∧
    (∀ left right,
      context.admissible left condition →
        context.admissible right condition →
          context.equivalent left right condition →
            context.equivalent right left condition) ∧
      (∀ first second third,
        context.admissible first condition →
          context.admissible second condition →
            context.admissible third condition →
              context.equivalent first second condition →
                context.equivalent second third condition →
                  context.equivalent first third condition)

def ReducedDeterminationLawUpToAt
    {FullDescription : Type u} {ReducedDescription : Type v}
    {Condition : Type w}
    (context :
      EquivalenceQualifiedDeterminationContext
        FullDescription ReducedDescription Condition)
    (condition : Condition) : Prop :=
  ∀ left right,
    context.admissible left condition →
      context.admissible right condition →
        context.reduce left = context.reduce right →
          context.equivalent left right condition

def EquivalentDescriptionsHaveSameReductionAt
    {FullDescription : Type u} {ReducedDescription : Type v}
    {Condition : Type w}
    (context :
      EquivalenceQualifiedDeterminationContext
        FullDescription ReducedDescription Condition)
    (condition : Condition) : Prop :=
  ∀ left right,
    context.admissible left condition →
      context.admissible right condition →
        context.equivalent left right condition →
          context.reduce left = context.reduce right

def ReducedClassificationLawUpToAt
    {FullDescription : Type u} {ReducedDescription : Type v}
    {Condition : Type w}
    (context :
      EquivalenceQualifiedDeterminationContext
        FullDescription ReducedDescription Condition)
    (condition : Condition) : Prop :=
  ∀ left right,
    context.admissible left condition →
      context.admissible right condition →
        (context.reduce left = context.reduce right ↔
          context.equivalent left right condition)

/--
Substantive determination up to equivalence requires an inhabited physical
domain, equivalence laws on that domain, and the determination law.
-/
def ReducedDeterminesFullUpToAt
    {FullDescription : Type u} {ReducedDescription : Type v}
    {Condition : Type w}
    (context :
      EquivalenceQualifiedDeterminationContext
        FullDescription ReducedDescription Condition)
    (condition : Condition) : Prop :=
  context.AdmissibleDomainInhabitedAt condition ∧
    context.EquivalenceLawsAt condition ∧
      context.ReducedDeterminationLawUpToAt condition

/--
A reduction classifies full descriptions up to equivalence when the domain is
inhabited and equality of reductions is equivalent to the declared physical
equivalence. The equivalence laws then follow; they are not an extra premise.
-/
def ReducedClassifiesFullUpToAt
    {FullDescription : Type u} {ReducedDescription : Type v}
    {Condition : Type w}
    (context :
      EquivalenceQualifiedDeterminationContext
        FullDescription ReducedDescription Condition)
    (condition : Condition) : Prop :=
  context.AdmissibleDomainInhabitedAt condition ∧
    context.ReducedClassificationLawUpToAt condition

theorem classification_law_implies_equivalence_laws
    {FullDescription : Type u} {ReducedDescription : Type v}
    {Condition : Type w}
    (context :
      EquivalenceQualifiedDeterminationContext
        FullDescription ReducedDescription Condition)
    (condition : Condition)
    (classification : context.ReducedClassificationLawUpToAt condition) :
    context.EquivalenceLawsAt condition := by
  refine ⟨?_, ?_, ?_⟩
  · intro full admissible
    exact (classification full full admissible admissible).mp rfl
  · intro left right leftAdmissible rightAdmissible equivalent
    have equal :=
      (classification left right leftAdmissible rightAdmissible).mpr equivalent
    exact (classification right left rightAdmissible leftAdmissible).mp equal.symm
  · intro first second third firstAdmissible secondAdmissible thirdAdmissible
        firstSecond secondThird
    have firstReduction :=
      (classification first second firstAdmissible secondAdmissible).mpr firstSecond
    have secondReduction :=
      (classification second third secondAdmissible thirdAdmissible).mpr secondThird
    exact (classification first third firstAdmissible thirdAdmissible).mp
      (firstReduction.trans secondReduction)

/-- The explicit-equivalence presentation and the smaller classification
criterion have exactly the same meaning on the selected admissible domain. -/
theorem classification_iff_inhabited_equivalence_and_reduction_law
    {FullDescription : Type u} {ReducedDescription : Type v}
    {Condition : Type w}
    (context :
      EquivalenceQualifiedDeterminationContext
        FullDescription ReducedDescription Condition)
    (condition : Condition) :
    context.ReducedClassifiesFullUpToAt condition ↔
      context.AdmissibleDomainInhabitedAt condition ∧
        context.EquivalenceLawsAt condition ∧
          context.ReducedClassificationLawUpToAt condition := by
  constructor
  · intro classification
    exact ⟨classification.1,
      classification_law_implies_equivalence_laws context condition classification.2,
      classification.2⟩
  · rintro ⟨inhabited, _laws, classification⟩
    exact ⟨inhabited, classification⟩

theorem determination_and_soundness_classify_up_to_equivalence
    {FullDescription : Type u} {ReducedDescription : Type v}
    {Condition : Type w}
    (context :
      EquivalenceQualifiedDeterminationContext
        FullDescription ReducedDescription Condition)
    (condition : Condition)
    (determines : context.ReducedDeterminesFullUpToAt condition)
    (sound : context.EquivalentDescriptionsHaveSameReductionAt condition) :
    context.ReducedClassifiesFullUpToAt condition := by
  refine ⟨determines.1, ?_⟩
  intro left right leftAdmissible rightAdmissible
  exact
    ⟨determines.2.2 left right leftAdmissible rightAdmissible,
      sound left right leftAdmissible rightAdmissible⟩

theorem classification_is_determination_up_to_equivalence
    {FullDescription : Type u} {ReducedDescription : Type v}
    {Condition : Type w}
    (context :
      EquivalenceQualifiedDeterminationContext
        FullDescription ReducedDescription Condition)
    (condition : Condition)
    (classifies : context.ReducedClassifiesFullUpToAt condition) :
    context.ReducedDeterminesFullUpToAt condition := by
  exact
    ⟨classifies.1,
      classification_law_implies_equivalence_laws context condition classifies.2,
      fun left right leftAdmissible rightAdmissible =>
        (classifies.2 left right leftAdmissible rightAdmissible).mp⟩

end EquivalenceQualifiedDeterminationContext

def DeterminationContext.toEqualityQualifiedContext
    {FullDescription : Type u} {ReducedDescription : Type v}
    {Condition : Type w}
    (context :
      DeterminationContext FullDescription ReducedDescription Condition) :
    EquivalenceQualifiedDeterminationContext
      FullDescription ReducedDescription Condition where
  reduce := context.reduce
  admissible := context.admissible
  equivalent := fun left right _condition => left = right

theorem exact_determination_realizes_equality_qualified_determination
    {FullDescription : Type u} {ReducedDescription : Type v}
    {Condition : Type w}
    (context :
      DeterminationContext FullDescription ReducedDescription Condition)
    (condition : Condition)
    (determines : context.ReducedDeterminesFullAt condition) :
    context.toEqualityQualifiedContext
      |>.ReducedDeterminesFullUpToAt condition := by
  refine ⟨determines.1, ?_, determines.2⟩
  exact
    ⟨fun _ _ => rfl,
      fun _ _ _ _ equality => equality.symm,
      fun _ _ _ _ _ _ firstSecond secondThird =>
        firstSecond.trans secondThird⟩

theorem exact_determination_realizes_equality_qualified_classification
    {FullDescription : Type u} {ReducedDescription : Type v}
    {Condition : Type w}
    (context :
      DeterminationContext FullDescription ReducedDescription Condition)
    (condition : Condition)
    (determines : context.ReducedDeterminesFullAt condition) :
    context.toEqualityQualifiedContext
      |>.ReducedClassifiesFullUpToAt condition := by
  apply
    EquivalenceQualifiedDeterminationContext.determination_and_soundness_classify_up_to_equivalence
        context.toEqualityQualifiedContext condition
          (exact_determination_realizes_equality_qualified_determination
            context condition determines)
  intro left right _ _ equality
  simpa [DeterminationContext.toEqualityQualifiedContext] using
    congrArg context.reduce equality

namespace Countermodels

inductive FullDescription where
  | first
  | second
  | control
deriving DecidableEq

inductive ReducedDescription where
  | shared
  | firstValue
  | secondValue
  | controlValue
deriving DecidableEq

inductive Condition where
  | restricted
  | unrestricted
  | control
  | empty
deriving DecidableEq

def restrictedDetermination :
    DeterminationContext FullDescription ReducedDescription Condition where
  reduce
    | .first => .shared
    | .second => .shared
    | .control => .controlValue
  admissible
    | .first, .restricted => True
    | .first, .unrestricted => True
    | .second, .unrestricted => True
    | .control, .control => True
    | _, _ => False

theorem restricted_reduction_distinguishes_descriptions_and_control_domains :
    restrictedDetermination.reduce .first = .shared /\
      restrictedDetermination.reduce .second = .shared /\
      restrictedDetermination.reduce .control = .controlValue /\
      restrictedDetermination.admissible .first .restricted /\
      Not (restrictedDetermination.admissible .second .restricted) /\
      restrictedDetermination.admissible .second .unrestricted /\
      restrictedDetermination.admissible .control .control /\
      Not (restrictedDetermination.admissible .control .restricted) := by
  simp [restrictedDetermination]

theorem reduced_variable_determines_on_restricted_class :
    restrictedDetermination.ReducedDeterminesFullAt .restricted := by
  constructor
  · exact ⟨.first, trivial⟩
  · intro left right leftAdmissible rightAdmissible sameReduced
    cases left <;> cases right <;>
      simp [restrictedDetermination] at leftAdmissible rightAdmissible ⊢

theorem reduced_variable_does_not_determine_on_unrestricted_class :
    ¬restrictedDetermination.ReducedDeterminesFullAt .unrestricted := by
  intro determines
  have equality :=
    determines.2 .first .second trivial trivial rfl
  cases equality

def emptyAdmissibleDomain :
    DeterminationContext FullDescription ReducedDescription Condition where
  reduce := restrictedDetermination.reduce
  admissible := fun full condition =>
    full = .control /\ condition = .control

theorem empty_selected_domain_retains_a_determined_control :
    Not (emptyAdmissibleDomain.AdmissibleDomainInhabitedAt .empty) /\
      emptyAdmissibleDomain.ReducedDeterminesFullAt .control /\
      emptyAdmissibleDomain.reduce .control = .controlValue /\
      Not (emptyAdmissibleDomain.admissible .first .control) := by
  simp [DeterminationContext.AdmissibleDomainInhabitedAt,
    DeterminationContext.ReducedDeterminesFullAt,
    DeterminationContext.ReducedInjectiveOnAdmissibleAt,
    emptyAdmissibleDomain, restrictedDetermination]

theorem empty_admissible_domain_makes_injectivity_vacuous_but_not_determination :
    emptyAdmissibleDomain.ReducedInjectiveOnAdmissibleAt .empty /\
      Not (emptyAdmissibleDomain.ReducedDeterminesFullAt .empty) := by
  constructor
  · intro _left _right leftAdmissible
    exact Condition.noConfusion leftAdmissible.2
  · intro determines
    obtain ⟨_full, admissible⟩ := determines.1
    exact Condition.noConfusion admissible.2

inductive GaugeVariant where
  | first
  | second
  | control
deriving DecidableEq

def gaugeVariantAdmissible
    (variant : GaugeVariant) (condition : Condition) : Prop :=
  (condition = .restricted /\
    (variant = .first \/ variant = .second)) \/
    (condition = .control /\ variant = .control)

def gaugeVariantsEquivalent
    (left right : GaugeVariant) (condition : Condition) : Prop :=
  (condition = .restricted /\
    (left = .first \/ left = .second) /\
      (right = .first \/ right = .second)) \/
    (condition = .control /\ left = .control /\ right = .control)

def quotientDetermination :
    EquivalenceQualifiedDeterminationContext
      GaugeVariant ReducedDescription Condition where
  reduce
    | .first => .shared
    | .second => .shared
    | .control => .controlValue
  admissible := gaugeVariantAdmissible
  equivalent := gaugeVariantsEquivalent

theorem quotient_reduction_classifies_only_up_to_equivalence :
    quotientDetermination.ReducedClassifiesFullUpToAt .restricted := by
  refine ⟨⟨.first, by simp [quotientDetermination, gaugeVariantAdmissible]⟩,
    ?_⟩
  intro left right leftAdmissible rightAdmissible
  cases left <;> cases right <;>
    simp [quotientDetermination, gaugeVariantAdmissible,
      gaugeVariantsEquivalent] at *

theorem gauge_quotient_distinguishes_equivalence_classes_and_control_domain :
    quotientDetermination.reduce .first = .shared /\
      quotientDetermination.reduce .second = .shared /\
      quotientDetermination.reduce .control = .controlValue /\
      quotientDetermination.equivalent .first .second .restricted /\
      Not (quotientDetermination.equivalent .first .control .restricted) /\
      quotientDetermination.admissible .first .restricted /\
      quotientDetermination.admissible .second .restricted /\
      Not (quotientDetermination.admissible .control .restricted) /\
      quotientDetermination.admissible .control .control := by
  simp [quotientDetermination, gaugeVariantAdmissible,
    gaugeVariantsEquivalent]

theorem determination_up_to_equivalence_does_not_imply_exact_identity :
    quotientDetermination.ReducedDeterminesFullUpToAt .restricted /\
      quotientDetermination.reduce .first =
        quotientDetermination.reduce .second /\
      quotientDetermination.equivalent .first .second .restricted /\
      GaugeVariant.first ≠ GaugeVariant.second := by
  exact
    ⟨EquivalenceQualifiedDeterminationContext.classification_is_determination_up_to_equivalence
        quotientDetermination .restricted
          quotient_reduction_classifies_only_up_to_equivalence,
      rfl,
      gauge_quotient_distinguishes_equivalence_classes_and_control_domain.2.2.2.1,
      by intro equality; cases equality⟩

def emptyEquivalenceQualifiedDomain :
    EquivalenceQualifiedDeterminationContext
      GaugeVariant ReducedDescription Condition where
  reduce := quotientDetermination.reduce
  admissible := fun full condition =>
    full = .control /\ condition = .control
  equivalent := gaugeVariantsEquivalent

theorem empty_selected_equivalence_domain_retains_a_control_class :
    Not (emptyEquivalenceQualifiedDomain.AdmissibleDomainInhabitedAt
      .empty) /\
      emptyEquivalenceQualifiedDomain.admissible .control .control /\
      emptyEquivalenceQualifiedDomain.equivalent
        .control .control .control /\
      Not (emptyEquivalenceQualifiedDomain.equivalent
        .first .control .restricted) /\
      emptyEquivalenceQualifiedDomain.reduce .control = .controlValue := by
  simp [EquivalenceQualifiedDeterminationContext.AdmissibleDomainInhabitedAt,
    emptyEquivalenceQualifiedDomain, quotientDetermination,
    gaugeVariantsEquivalent]

theorem empty_equivalence_domain_makes_classification_law_vacuous :
    emptyEquivalenceQualifiedDomain.ReducedClassificationLawUpToAt .empty /\
      Not (emptyEquivalenceQualifiedDomain.ReducedClassifiesFullUpToAt
        .empty) := by
  constructor
  · intro _left _right leftAdmissible
    exact Condition.noConfusion leftAdmissible.2
  · intro classifies
    obtain ⟨_full, admissible⟩ := classifies.1
    exact Condition.noConfusion admissible.2

def unsoundEquivalence :
    EquivalenceQualifiedDeterminationContext
      GaugeVariant ReducedDescription Condition where
  reduce
    | .first => .firstValue
    | .second => .secondValue
    | .control => .controlValue
  admissible := gaugeVariantAdmissible
  equivalent := gaugeVariantsEquivalent

theorem unsound_equivalence_distinguishes_reductions_and_control_values :
    unsoundEquivalence.reduce .first = .firstValue /\
      unsoundEquivalence.reduce .second = .secondValue /\
      unsoundEquivalence.reduce .control = .controlValue /\
      unsoundEquivalence.equivalent .first .second .restricted /\
      Not (unsoundEquivalence.equivalent
        .first .control .restricted) /\
      unsoundEquivalence.admissible .control .control := by
  simp [unsoundEquivalence, gaugeVariantAdmissible,
    gaugeVariantsEquivalent]

theorem determination_without_equivalence_soundness_does_not_classify :
    unsoundEquivalence.ReducedDeterminesFullUpToAt .restricted /\
      Not (unsoundEquivalence.ReducedClassifiesFullUpToAt
        .restricted) := by
  constructor
  · refine
      ⟨⟨.first, by simp [unsoundEquivalence, gaugeVariantAdmissible]⟩,
        ?_, ?_⟩
    · simpa [unsoundEquivalence, quotientDetermination] using
        (EquivalenceQualifiedDeterminationContext.classification_is_determination_up_to_equivalence
          quotientDetermination .restricted
          quotient_reduction_classifies_only_up_to_equivalence).2.1
    · intro left right leftAdmissible rightAdmissible sameReduction
      cases left <;> cases right <;>
        simp [unsoundEquivalence, gaugeVariantAdmissible,
          gaugeVariantsEquivalent] at *
  · intro classifies
    have classification :=
      classifies.2 .first .second
        (by simp [unsoundEquivalence, gaugeVariantAdmissible])
        (by simp [unsoundEquivalence, gaugeVariantAdmissible])
    have equivalent :
        unsoundEquivalence.equivalent .first .second .restricted :=
      unsound_equivalence_distinguishes_reductions_and_control_values.2.2.2.1
    have sameReduction := classification.mpr equivalent
    exact ReducedDescription.noConfusion sameReduction

end Countermodels

end PhysicsLogic.Philosophy.Determination
