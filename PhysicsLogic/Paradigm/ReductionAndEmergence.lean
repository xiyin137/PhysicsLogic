/-!
# Reduction, Multiple Realization, and Effective Autonomy

The logical relations here make reduction and emergence independent rather
than opposite labels.  A macro behavior may be derived from every realizing
microdescription while also being multiply realized and robust across those
descriptions.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.ReductionAndEmergence

universe u v w

structure RealizationContext
    (Microdescription : Type u) (Macrodescription : Type v)
    (Behavior : Type w) where
  realizes : Microdescription → Macrodescription → Prop
  microSupports : Microdescription → Behavior → Prop
  macroExhibits : Macrodescription → Behavior → Prop

def RealizationContext.MultipleRealization
    {Microdescription : Type u} {Macrodescription : Type v}
    {Behavior : Type w}
    (context :
      RealizationContext Microdescription Macrodescription Behavior)
    (macroDescription : Macrodescription) : Prop :=
  ∃ first second,
    context.realizes first macroDescription ∧
      context.realizes second macroDescription ∧
        first ≠ second

def RealizationContext.UniqueMicroRecovery
    {Microdescription : Type u} {Macrodescription : Type v}
    {Behavior : Type w}
    (context :
      RealizationContext Microdescription Macrodescription Behavior)
    (macroDescription : Macrodescription) : Prop :=
  ∃ micro,
    context.realizes micro macroDescription ∧
      ∀ candidate,
        context.realizes candidate macroDescription → candidate = micro

theorem multiple_realization_excludes_unique_micro_recovery
    {Microdescription : Type u} {Macrodescription : Type v}
    {Behavior : Type w}
    (context :
      RealizationContext Microdescription Macrodescription Behavior)
    (macroDescription : Macrodescription)
    (multiple : context.MultipleRealization macroDescription) :
    ¬context.UniqueMicroRecovery macroDescription := by
  intro unique
  obtain ⟨first, second, firstRealizes, secondRealizes, distinct⟩ := multiple
  obtain ⟨recovered, recoveredRealizes, onlyRecovered⟩ := unique
  have firstEquality := onlyRecovered first firstRealizes
  have secondEquality := onlyRecovered second secondRealizes
  exact distinct (firstEquality.trans secondEquality.symm)

/--
A bridge principle derives a macro behavior from any realizing
microdescription that supports it.
-/
def RealizationContext.DerivationBridge
    {Microdescription : Type u} {Macrodescription : Type v}
    {Behavior : Type w}
    (context :
      RealizationContext Microdescription Macrodescription Behavior) : Prop :=
  ∀ micro macroDescription behavior,
    context.realizes micro macroDescription →
      context.microSupports micro behavior →
        context.macroExhibits macroDescription behavior

def RealizationContext.AllRealizersSupport
    {Microdescription : Type u} {Macrodescription : Type v}
    {Behavior : Type w}
    (context :
      RealizationContext Microdescription Macrodescription Behavior)
    (macroDescription : Macrodescription) (behavior : Behavior) : Prop :=
  ∀ micro,
    context.realizes micro macroDescription →
      context.microSupports micro behavior

def RealizationContext.RobustlyRealized
    {Microdescription : Type u} {Macrodescription : Type v}
    {Behavior : Type w}
    (context :
      RealizationContext Microdescription Macrodescription Behavior)
    (macroDescription : Macrodescription) (behavior : Behavior) : Prop :=
  (∃ micro, context.realizes micro macroDescription) ∧
    context.macroExhibits macroDescription behavior ∧
      context.AllRealizersSupport macroDescription behavior

theorem robust_realization_is_compatible_with_derivational_reduction
    {Microdescription : Type u} {Macrodescription : Type v}
    {Behavior : Type w}
    (context :
      RealizationContext Microdescription Macrodescription Behavior)
    (macroDescription : Macrodescription) (behavior : Behavior)
    (bridge : context.DerivationBridge)
    (allRealizersSupport :
      context.AllRealizersSupport macroDescription behavior)
    (realized : ∃ micro, context.realizes micro macroDescription) :
    context.RobustlyRealized macroDescription behavior := by
  obtain ⟨micro, realizes⟩ := realized
  exact
    ⟨⟨micro, realizes⟩,
      bridge micro macroDescription behavior realizes
        (allRealizersSupport micro realizes),
      allRealizersSupport⟩

/-!
## Selected agreement and universality

Agreement between two selected realizers is weaker than agreement throughout
the realization class. The distinction matters whenever a paper compares a
finite set of microscopic models or initial-data families and then discusses
universality. A separate generalization bridge is required to pass from the
selected comparison to the class-wide claim.
-/

structure CrossRealizerAgreementContext
    (Realizer : Type u) (Feature : Type v) (Regime : Type w) where
  inScopeAt : Realizer → Regime → Prop
  agreesOnAt : Realizer → Realizer → Feature → Regime → Prop

def CrossRealizerAgreementContext.SelectedAgreementAt
    {Realizer : Type u} {Feature : Type v} {Regime : Type w}
    (context : CrossRealizerAgreementContext Realizer Feature Regime)
    (first second : Realizer) (feature : Feature) (regime : Regime) : Prop :=
  first ≠ second ∧
    context.inScopeAt first regime ∧
      context.inScopeAt second regime ∧
        context.agreesOnAt first second feature regime

/-- A conditional agreement law. It need not supply any in-scope realizers. -/
def CrossRealizerAgreementContext.AgreementLawAt
    {Realizer : Type u} {Feature : Type v} {Regime : Type w}
    (context : CrossRealizerAgreementContext Realizer Feature Regime)
    (feature : Feature) (regime : Regime) : Prop :=
  ∀ first second,
    context.inScopeAt first regime →
      context.inScopeAt second regime →
        context.agreesOnAt first second feature regime

namespace Countermodels

inductive AgreementRealizer where
  | first
  | second
  | third
  | control
deriving DecidableEq

inductive AgreementFeature where
  | selected
  | control
deriving DecidableEq

inductive AgreementRegime where
  | selected
  | control
deriving DecidableEq

def selectedAgreementOnly :
    CrossRealizerAgreementContext
      AgreementRealizer AgreementFeature AgreementRegime where
  inScopeAt
    | .first, .selected => True
    | .second, .selected => True
    | .third, .selected => True
    | .control, .control => True
    | _, _ => False
  agreesOnAt
    | .first, .second, .selected, .selected => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False

theorem realizer_agreement_distinguishes_features_scopes_and_controls :
    selectedAgreementOnly.inScopeAt .first .selected ∧
      selectedAgreementOnly.inScopeAt .second .selected ∧
      selectedAgreementOnly.inScopeAt .third .selected ∧
      ¬selectedAgreementOnly.inScopeAt .control .selected ∧
      selectedAgreementOnly.inScopeAt .control .control ∧
      selectedAgreementOnly.agreesOnAt
        .first .second .selected .selected ∧
      ¬selectedAgreementOnly.agreesOnAt
        .first .third .selected .selected ∧
      ¬selectedAgreementOnly.agreesOnAt
        .first .second .control .selected ∧
      selectedAgreementOnly.agreesOnAt
        .control .control .control .control := by
  simp [selectedAgreementOnly]

theorem selected_realizers_agree :
    selectedAgreementOnly.SelectedAgreementAt
      .first .second .selected .selected := by
  refine ⟨?_, trivial, trivial, trivial⟩
  intro equality
  cases equality

theorem selected_agreement_does_not_establish_agreement_law :
    selectedAgreementOnly.SelectedAgreementAt
        .first .second .selected .selected ∧
      ¬selectedAgreementOnly.AgreementLawAt .selected .selected := by
  constructor
  · exact selected_realizers_agree
  · intro agreementLaw
    have firstThird := agreementLaw .first .third trivial trivial
    simp [selectedAgreementOnly] at firstThird

inductive Microdescription where
  | first
  | second
  | excluded
  | control
deriving DecidableEq

inductive Macrodescription where
  | emergent
  | control
deriving DecidableEq

inductive EmergentBehavior where
  | collective
  | spurious
  | control
deriving DecidableEq

def reductionWithMultipleRealization :
    RealizationContext
      Microdescription Macrodescription EmergentBehavior where
  realizes
    | .first, .emergent => True
    | .second, .emergent => True
    | .control, .control => True
    | _, _ => False
  microSupports
    | .first, .collective => True
    | .second, .collective => True
    | .control, .control => True
    | _, _ => False
  macroExhibits
    | .emergent, .collective => True
    | .control, .control => True
    | _, _ => False

theorem multiple_realization_distinguishes_micro_macro_behavior_and_control :
    reductionWithMultipleRealization.realizes .first .emergent ∧
      reductionWithMultipleRealization.realizes .second .emergent ∧
      ¬reductionWithMultipleRealization.realizes .excluded .emergent ∧
      reductionWithMultipleRealization.realizes .control .control ∧
      ¬reductionWithMultipleRealization.realizes .first .control ∧
      reductionWithMultipleRealization.microSupports .first .collective ∧
      reductionWithMultipleRealization.microSupports .second .collective ∧
      ¬reductionWithMultipleRealization.microSupports .first .spurious ∧
      reductionWithMultipleRealization.macroExhibits
        .emergent .collective ∧
      ¬reductionWithMultipleRealization.macroExhibits
        .emergent .spurious ∧
      reductionWithMultipleRealization.macroExhibits .control .control := by
  simp [reductionWithMultipleRealization]

theorem macro_is_multiply_realized :
    reductionWithMultipleRealization.MultipleRealization .emergent := by
  exact ⟨.first, .second, trivial, trivial,
    by intro equality; cases equality⟩

theorem behavior_is_robustly_realized :
    reductionWithMultipleRealization.RobustlyRealized
      .emergent .collective := by
  refine ⟨⟨.first, trivial⟩, trivial, ?_⟩
  intro micro realizes
  cases micro <;> simp [reductionWithMultipleRealization] at realizes ⊢

theorem bridge_derives_macro_behavior :
    reductionWithMultipleRealization.DerivationBridge := by
  intro micro macroDescription behavior realizes supports
  cases micro <;> cases macroDescription <;> cases behavior <;>
    simp [reductionWithMultipleRealization] at realizes supports ⊢

theorem reduction_and_emergent_autonomy_are_logically_compatible :
    reductionWithMultipleRealization.DerivationBridge ∧
      reductionWithMultipleRealization.MultipleRealization .emergent ∧
      reductionWithMultipleRealization.RobustlyRealized
        .emergent .collective :=
  ⟨bridge_derives_macro_behavior,
    macro_is_multiply_realized,
    behavior_is_robustly_realized⟩

end Countermodels

end PhysicsLogic.Paradigm.ReductionAndEmergence
