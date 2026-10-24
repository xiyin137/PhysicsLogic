/-!
# Translated De-idealization

An idealized calculation and a less idealized calculation need not express
literally the same proposition or belong to the same regime. A transfer must
therefore state:

* the property established in the source regime;
* the admissible relation from the ideal to the concrete description;
* the translation from the ideal property to the concrete property;
* the property established in the target regime.

BCS 1957 and BGK 1957 require distinct source and target regimes. Prandtl
1904 and Oppenheimer-Volkoff 1939 independently realize the same contract with
equal source and target regimes. Source-specific convergence remains
paper-local; independently reused limit-order semantics belong to the
separate `OrderedLimits` paradigm.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.Idealization

universe uIdeal uConcrete uIdealProperty uConcreteProperty uRegime

structure TranslatedDeidealizationContext
    (Ideal : Type uIdeal) (Concrete : Type uConcrete)
    (IdealProperty : Type uIdealProperty)
    (ConcreteProperty : Type uConcreteProperty)
    (Regime : Type uRegime) where
  idealHas : Ideal -> IdealProperty -> Regime -> Prop
  deidealizesTo : Ideal -> Concrete -> Regime -> Regime -> Prop
  propertyTranslation :
    IdealProperty -> ConcreteProperty -> Regime -> Regime -> Prop
  concreteHas : Concrete -> ConcreteProperty -> Regime -> Prop

variable
  {Ideal : Type uIdeal} {Concrete : Type uConcrete}
  {IdealProperty : Type uIdealProperty}
  {ConcreteProperty : Type uConcreteProperty}
  {Regime : Type uRegime}

def TranslatedDeidealizationContext.PropertyRobustUnderDeidealizationAt
    (context :
      TranslatedDeidealizationContext
        Ideal Concrete IdealProperty ConcreteProperty Regime)
    (ideal : Ideal) (idealProperty : IdealProperty)
    (concreteProperty : ConcreteProperty)
    (sourceRegime targetRegime : Regime) : Prop :=
  context.idealHas ideal idealProperty sourceRegime /\
    context.propertyTranslation
        idealProperty concreteProperty sourceRegime targetRegime /\
      forall concrete,
        context.deidealizesTo ideal concrete sourceRegime targetRegime ->
          context.concreteHas concrete concreteProperty targetRegime

def TranslatedDeidealizationContext.SelectedDeidealizationTransferAt
    (context :
      TranslatedDeidealizationContext
        Ideal Concrete IdealProperty ConcreteProperty Regime)
    (ideal : Ideal) (concrete : Concrete)
    (idealProperty : IdealProperty)
    (concreteProperty : ConcreteProperty)
    (sourceRegime targetRegime : Regime) : Prop :=
  context.idealHas ideal idealProperty sourceRegime /\
    context.deidealizesTo ideal concrete sourceRegime targetRegime /\
      context.propertyTranslation
          idealProperty concreteProperty sourceRegime targetRegime /\
        context.concreteHas concrete concreteProperty targetRegime

theorem robust_translated_deidealization_reaches_selected_transfer
    (context :
      TranslatedDeidealizationContext
        Ideal Concrete IdealProperty ConcreteProperty Regime)
    (ideal : Ideal) (concrete : Concrete)
    (idealProperty : IdealProperty)
    (concreteProperty : ConcreteProperty)
    (sourceRegime targetRegime : Regime)
    (robust :
      context.PropertyRobustUnderDeidealizationAt
        ideal idealProperty concreteProperty sourceRegime targetRegime)
    (deidealizes :
      context.deidealizesTo ideal concrete sourceRegime targetRegime) :
    context.SelectedDeidealizationTransferAt
      ideal concrete idealProperty concreteProperty
        sourceRegime targetRegime :=
  ⟨robust.1, deidealizes, robust.2.1,
    robust.2.2 concrete deidealizes⟩

theorem selected_deidealization_transfer_exposes_concrete_property
    (context :
      TranslatedDeidealizationContext
        Ideal Concrete IdealProperty ConcreteProperty Regime)
    (ideal : Ideal) (concrete : Concrete)
    (idealProperty : IdealProperty)
    (concreteProperty : ConcreteProperty)
    (sourceRegime targetRegime : Regime)
    (transfer :
      context.SelectedDeidealizationTransferAt
        ideal concrete idealProperty concreteProperty
          sourceRegime targetRegime) :
    context.concreteHas concrete concreteProperty targetRegime :=
  transfer.2.2.2

namespace Countermodels

inductive IdealSystem where
  | selected
  | control
deriving DecidableEq

inductive ConcreteSystem where
  | faithful
  | failing
  | control
deriving DecidableEq

inductive TestIdealProperty where
  | idealized
  | control
deriving DecidableEq

inductive TestConcreteProperty where
  | translated
  | adjusted
  | control
deriving DecidableEq

inductive TransferRegime where
  | source
  | target
  | control
deriving DecidableEq

def translatedButUnlicensed :
    TranslatedDeidealizationContext
      IdealSystem ConcreteSystem
        TestIdealProperty TestConcreteProperty TransferRegime where
  idealHas
    | .selected, .idealized, .source => True
    | .control, .control, .control => True
    | _, _, _ => False
  deidealizesTo
    | .selected, .faithful, .source, .target => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False
  propertyTranslation
    | .idealized, .translated, .source, .target => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False
  concreteHas
    | .control, .control, .control => True
    | _, _, _ => False

theorem idealization_roles_distinguish_systems_properties_and_regimes :
    translatedButUnlicensed.idealHas .selected .idealized .source ∧
      ¬translatedButUnlicensed.idealHas .selected .idealized .target ∧
      translatedButUnlicensed.deidealizesTo
        .selected .faithful .source .target ∧
      ¬translatedButUnlicensed.deidealizesTo
        .selected .failing .source .target ∧
      translatedButUnlicensed.propertyTranslation
        .idealized .translated .source .target ∧
      ¬translatedButUnlicensed.propertyTranslation
        .idealized .adjusted .source .target ∧
      ¬translatedButUnlicensed.concreteHas
        .faithful .translated .target ∧
      translatedButUnlicensed.idealHas .control .control .control ∧
      translatedButUnlicensed.deidealizesTo
        .control .control .control .control ∧
      translatedButUnlicensed.concreteHas
        .control .control .control := by
  simp [translatedButUnlicensed]

theorem ideal_result_translation_and_deidealization_do_not_supply_concrete_property :
    translatedButUnlicensed.idealHas .selected .idealized .source /\
      translatedButUnlicensed.deidealizesTo
          .selected .faithful .source .target /\
        translatedButUnlicensed.propertyTranslation
            .idealized .translated .source .target /\
          ¬translatedButUnlicensed.concreteHas
            .faithful .translated .target :=
  ⟨trivial, trivial, trivial, id⟩

def adjustedPropertyTransfer :
    TranslatedDeidealizationContext
      IdealSystem ConcreteSystem
        TestIdealProperty TestConcreteProperty TransferRegime where
  idealHas
    | .selected, .idealized, .source => True
    | .control, .control, .control => True
    | _, _, _ => False
  deidealizesTo
    | .selected, .faithful, .source, .target => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False
  propertyTranslation
    | .idealized, .adjusted, .source, .target => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False
  concreteHas
    | .faithful, .adjusted, .target => True
    | .control, .control, .control => True
    | _, _, _ => False

theorem translated_deidealization_can_preserve_an_adjusted_property :
    adjustedPropertyTransfer.PropertyRobustUnderDeidealizationAt
        .selected .idealized .adjusted .source .target /\
      TestConcreteProperty.translated ≠ TestConcreteProperty.adjusted := by
  constructor
  · refine ⟨trivial, trivial, ?_⟩
    intro concrete deidealizes
    cases concrete <;>
      simp [adjustedPropertyTransfer] at deidealizes ⊢
  · intro equality
    cases equality

def selectedButNotUniform :
    TranslatedDeidealizationContext
      IdealSystem ConcreteSystem
        TestIdealProperty TestConcreteProperty TransferRegime where
  idealHas
    | .selected, .idealized, .source => True
    | .control, .control, .control => True
    | _, _, _ => False
  deidealizesTo
    | .selected, .faithful, .source, .target => True
    | .selected, .failing, .source, .target => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False
  propertyTranslation
    | .idealized, .translated, .source, .target => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False
  concreteHas
    | .faithful, .translated, .target => True
    | .control, .control, .control => True
    | _, _, _ => False

theorem selected_deidealization_distinguishes_faithful_and_failing_systems :
    selectedButNotUniform.deidealizesTo
        .selected .faithful .source .target ∧
      selectedButNotUniform.deidealizesTo
        .selected .failing .source .target ∧
      selectedButNotUniform.concreteHas
        .faithful .translated .target ∧
      ¬selectedButNotUniform.concreteHas
        .failing .translated .target ∧
      selectedButNotUniform.concreteHas
        .control .control .control := by
  simp [selectedButNotUniform]

theorem one_selected_deidealization_does_not_establish_uniform_robustness :
    selectedButNotUniform.SelectedDeidealizationTransferAt
        .selected .faithful .idealized .translated .source .target /\
      ¬selectedButNotUniform.PropertyRobustUnderDeidealizationAt
        .selected .idealized .translated .source .target := by
  constructor
  · exact ⟨trivial, trivial, trivial, trivial⟩
  · intro robust
    exact robust.2.2 .failing trivial

def directedCrossRegimeTransfer :
    TranslatedDeidealizationContext
      IdealSystem ConcreteSystem
        TestIdealProperty TestConcreteProperty TransferRegime where
  idealHas
    | .selected, .idealized, .source => True
    | .control, .control, .control => True
    | _, _, _ => False
  deidealizesTo
    | .selected, .faithful, .source, .target => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False
  propertyTranslation
    | .idealized, .translated, .source, .target => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False
  concreteHas
    | .faithful, .translated, .target => True
    | .control, .control, .control => True
    | _, _, _ => False

theorem directed_deidealization_retains_independent_control_transfer :
    directedCrossRegimeTransfer.SelectedDeidealizationTransferAt
        .control .control .control .control .control .control ∧
      ¬directedCrossRegimeTransfer.deidealizesTo
        .selected .faithful .target .source ∧
      ¬directedCrossRegimeTransfer.propertyTranslation
        .idealized .translated .target .source := by
  simp [TranslatedDeidealizationContext.SelectedDeidealizationTransferAt,
    directedCrossRegimeTransfer]

theorem translated_transfer_can_cross_distinct_directed_regimes :
    directedCrossRegimeTransfer.SelectedDeidealizationTransferAt
        .selected .faithful .idealized .translated .source .target /\
      TransferRegime.source ≠ TransferRegime.target /\
        ¬directedCrossRegimeTransfer.SelectedDeidealizationTransferAt
          .selected .faithful .idealized .translated .target .source := by
  refine ⟨⟨trivial, trivial, trivial, trivial⟩, by decide, ?_⟩
  intro reversed
  exact reversed.1

end Countermodels

end PhysicsLogic.Paradigm.Idealization
