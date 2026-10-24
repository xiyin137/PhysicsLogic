import PhysicsLogic.Paradigm.ReductionAndEmergence

/-!
# Deprecated Cross-Realizer Universality Extensions

The active core retains selected cross-realizer agreement and conditional
agreement laws because Choptuik 1993, Forster-Nelson-Stephen 1977, and
Kolmogorov 1941 use them. No paper consumes the stronger nonvacuous universal
agreement wrapper, a selected-to-universal bridge, or the conversion from
robust realization to support agreement. FNS instead realizes universality
through the independently used universality-explanation route. The stronger
parallel layer is preserved here until primary-paper use earns it.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.ReductionAndEmergence

universe u v w

def CrossRealizerAgreementContext.ScopeHasDistinctRealizersAt
    {Realizer : Type u} {Feature : Type v} {Regime : Type w}
    (context : CrossRealizerAgreementContext Realizer Feature Regime)
    (regime : Regime) : Prop :=
  exists first second,
    first ≠ second ∧
      context.inScopeAt first regime ∧
        context.inScopeAt second regime

def CrossRealizerAgreementContext.UniversalAgreementAt
    {Realizer : Type u} {Feature : Type v} {Regime : Type w}
    (context : CrossRealizerAgreementContext Realizer Feature Regime)
    (feature : Feature) (regime : Regime) : Prop :=
  context.ScopeHasDistinctRealizersAt regime ∧
    context.AgreementLawAt feature regime

def CrossRealizerAgreementContext.SelectedAgreementGeneralizesAt
    {Realizer : Type u} {Feature : Type v} {Regime : Type w}
    (context : CrossRealizerAgreementContext Realizer Feature Regime)
    (first second : Realizer) (feature : Feature) (regime : Regime) : Prop :=
  context.SelectedAgreementAt first second feature regime ->
    context.UniversalAgreementAt feature regime

theorem selected_agreement_generalizes_only_through_explicit_bridge
    {Realizer : Type u} {Feature : Type v} {Regime : Type w}
    (context : CrossRealizerAgreementContext Realizer Feature Regime)
    (first second : Realizer) (feature : Feature) (regime : Regime)
    (selected : context.SelectedAgreementAt first second feature regime)
    (bridge :
      context.SelectedAgreementGeneralizesAt first second feature regime) :
    context.UniversalAgreementAt feature regime :=
  bridge selected

theorem universal_agreement_covers_selected_distinct_realizers
    {Realizer : Type u} {Feature : Type v} {Regime : Type w}
    (context : CrossRealizerAgreementContext Realizer Feature Regime)
    (first second : Realizer) (feature : Feature) (regime : Regime)
    (distinct : first ≠ second)
    (firstInScope : context.inScopeAt first regime)
    (secondInScope : context.inScopeAt second regime)
    (universal : context.UniversalAgreementAt feature regime) :
    context.SelectedAgreementAt first second feature regime :=
  ⟨distinct, firstInScope, secondInScope,
    universal.2 first second firstInScope secondInScope⟩

def RealizationContext.toSupportAgreementContext
    {Microdescription : Type u} {Macrodescription : Type v}
    {Behavior : Type w}
    (context :
      RealizationContext Microdescription Macrodescription Behavior)
    (macroDescription : Macrodescription) :
    CrossRealizerAgreementContext Microdescription Behavior Unit where
  inScopeAt := fun microDescription _ =>
    context.realizes microDescription macroDescription
  agreesOnAt := fun first second behavior _ =>
    context.microSupports first behavior ↔
      context.microSupports second behavior

theorem robust_realization_yields_support_agreement_law
    {Microdescription : Type u} {Macrodescription : Type v}
    {Behavior : Type w}
    (context :
      RealizationContext Microdescription Macrodescription Behavior)
    (macroDescription : Macrodescription) (behavior : Behavior)
    (robust : context.RobustlyRealized macroDescription behavior) :
    (context.toSupportAgreementContext macroDescription).AgreementLawAt
      behavior () := by
  intro first second firstRealizes secondRealizes
  constructor
  · intro _firstSupports
    exact robust.2.2 second secondRealizes
  · intro _secondSupports
    exact robust.2.2 first firstRealizes

theorem multiple_robust_realization_yields_universal_support_agreement
    {Microdescription : Type u} {Macrodescription : Type v}
    {Behavior : Type w}
    (context :
      RealizationContext Microdescription Macrodescription Behavior)
    (macroDescription : Macrodescription) (behavior : Behavior)
    (multiple : context.MultipleRealization macroDescription)
    (robust : context.RobustlyRealized macroDescription behavior) :
    (context.toSupportAgreementContext macroDescription).UniversalAgreementAt
      behavior () := by
  obtain ⟨first, second, firstRealizes, secondRealizes, distinct⟩ := multiple
  exact
    ⟨⟨first, second, distinct, firstRealizes, secondRealizes⟩,
      robust_realization_yields_support_agreement_law
        context macroDescription behavior robust⟩

namespace Countermodels

theorem selected_agreement_does_not_establish_universality :
    selectedAgreementOnly.SelectedAgreementAt .first .second () () ∧
      ¬selectedAgreementOnly.UniversalAgreementAt () () := by
  constructor
  · exact selected_realizers_agree
  · intro universal
    have firstThird := universal.2 .first .third trivial trivial
    simp [selectedAgreementOnly] at firstThird

def universalSupportWithoutMacroBehavior :
    RealizationContext AgreementRealizer Unit Unit where
  realizes := fun _ _ => True
  microSupports := fun _ _ => False
  macroExhibits := fun _ _ => False

theorem universal_support_agreement_does_not_imply_robust_macro_behavior :
    (universalSupportWithoutMacroBehavior.toSupportAgreementContext ()
        |>.UniversalAgreementAt () ()) ∧
      ¬universalSupportWithoutMacroBehavior.RobustlyRealized () () := by
  constructor
  · constructor
    · refine ⟨.first, .second, ?_, trivial, trivial⟩
      intro equality
      cases equality
    · intro left right leftRealizes rightRealizes
      constructor <;> intro support <;> exact support
  · intro robust
    exact robust.2.1

def emptyRealizationWithMacroBehavior :
    RealizationContext Unit Unit Unit where
  realizes := fun _ _ => False
  microSupports := fun _ _ => True
  macroExhibits := fun _ _ => True

theorem macro_behavior_and_support_law_do_not_establish_robust_realization :
    emptyRealizationWithMacroBehavior.macroExhibits () () ∧
      (emptyRealizationWithMacroBehavior.toSupportAgreementContext ()
        |>.AgreementLawAt () ()) ∧
      ¬emptyRealizationWithMacroBehavior.RobustlyRealized () () := by
  refine ⟨trivial, ?_, ?_⟩
  · intro first second firstRealizes
    exact False.elim firstRealizes
  · intro robust
    obtain ⟨micro, realizes⟩ := robust.1
    exact realizes

theorem empty_scope_agreement_law_is_not_universal :
    (emptyRealizationWithMacroBehavior.toSupportAgreementContext ()
        |>.AgreementLawAt () ()) ∧
      ¬(emptyRealizationWithMacroBehavior.toSupportAgreementContext ()
        |>.UniversalAgreementAt () ()) := by
  constructor
  · intro first second firstRealizes
    exact False.elim firstRealizes
  · intro universal
    obtain ⟨first, second, distinct, firstRealizes, secondRealizes⟩ :=
      universal.1
    exact firstRealizes

def singletonScopeAgreement :
    CrossRealizerAgreementContext AgreementRealizer Unit Unit where
  inScopeAt := fun realizer _ => realizer = .first
  agreesOnAt := fun _ _ _ _ => True

theorem singleton_scope_agreement_law_is_not_universal :
    singletonScopeAgreement.AgreementLawAt () () ∧
      ¬singletonScopeAgreement.UniversalAgreementAt () () := by
  constructor
  · intro left right leftInScope rightInScope
    trivial
  · intro universal
    obtain ⟨left, right, distinct, leftInScope, rightInScope⟩ :=
      universal.1
    have leftIsSelected : left = .first := leftInScope
    have rightIsSelected : right = .first := rightInScope
    exact distinct (leftIsSelected.trans rightIsSelected.symm)

end Countermodels

end PhysicsLogic.Paradigm.ReductionAndEmergence
