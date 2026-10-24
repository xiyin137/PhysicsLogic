/-!
Archived idealization and limiting-explanation prototypes.

The same-property formal-limit context, generic limiting-explanation wrapper,
identity-translation adapter, and generic iterated-limit context had only one
paper client each. The one-regime translated context also could not express
the distinct source and target regimes required by BCS 1957 and BGK 1957.
These executable definitions are retained as historical material and must not
be imported into the active paper-first lane.
-/

set_option autoImplicit false

namespace PhysicsLogic.Deprecated.IdealizationExtensions

universe uParameter uConcrete uIdeal uProperty uRegime
  uIdealProperty uConcreteProperty uFirst uSecond uResult

structure IdealizationContext
    (Parameter : Type uParameter) (Concrete : Type uConcrete)
    (Ideal : Type uIdeal) (Property : Type uProperty)
    (Regime : Type uRegime) where
  family : Parameter -> Concrete
  formalLimit : (Parameter -> Concrete) -> Ideal -> Prop
  idealHas : Ideal -> Property -> Prop
  concreteHas : Concrete -> Property -> Regime -> Prop
  deidealizesTo : Ideal -> Concrete -> Regime -> Prop

variable
  {Parameter : Type uParameter} {Concrete : Type uConcrete}
  {Ideal : Type uIdeal} {Property : Type uProperty}
  {Regime : Type uRegime}

def IdealizationContext.FormalLimitExists
    (context :
      IdealizationContext Parameter Concrete Ideal Property Regime)
    (ideal : Ideal) : Prop :=
  context.formalLimit context.family ideal

def IdealizationContext.PropertyRobustUnderDeidealization
    (context :
      IdealizationContext Parameter Concrete Ideal Property Regime)
    (ideal : Ideal) (property : Property) (regime : Regime) : Prop :=
  context.idealHas ideal property /\
    forall concrete,
      context.deidealizesTo ideal concrete regime ->
        context.concreteHas concrete property regime

def IdealizationContext.FormalLimitTransfersProperty
    (context :
      IdealizationContext Parameter Concrete Ideal Property Regime)
    (ideal : Ideal) (property : Property) (regime : Regime) : Prop :=
  context.FormalLimitExists ideal ->
    context.idealHas ideal property ->
      context.PropertyRobustUnderDeidealization ideal property regime

theorem robust_deidealization_transfers_ideal_property
    (context :
      IdealizationContext Parameter Concrete Ideal Property Regime)
    (ideal : Ideal) (concrete : Concrete)
    (property : Property) (regime : Regime)
    (robust :
      context.PropertyRobustUnderDeidealization ideal property regime)
    (deidealizes : context.deidealizesTo ideal concrete regime) :
    context.concreteHas concrete property regime :=
  robust.2 concrete deidealizes

theorem formal_limit_property_transfers_only_through_bridge
    (context :
      IdealizationContext Parameter Concrete Ideal Property Regime)
    (ideal : Ideal) (concrete : Concrete)
    (property : Property) (regime : Regime)
    (limit : context.FormalLimitExists ideal)
    (idealProperty : context.idealHas ideal property)
    (transfer : context.FormalLimitTransfersProperty ideal property regime)
    (deidealizes : context.deidealizesTo ideal concrete regime) :
    context.concreteHas concrete property regime :=
  (transfer limit idealProperty).2 concrete deidealizes

structure LegacyTranslatedDeidealizationContext
    (Ideal : Type uIdeal) (Concrete : Type uConcrete)
    (IdealProperty : Type uIdealProperty)
    (ConcreteProperty : Type uConcreteProperty)
    (Regime : Type uRegime) where
  idealHas : Ideal -> IdealProperty -> Regime -> Prop
  deidealizesTo : Ideal -> Concrete -> Regime -> Prop
  propertyTranslation : IdealProperty -> ConcreteProperty -> Regime -> Prop
  concreteHas : Concrete -> ConcreteProperty -> Regime -> Prop

variable
  {IdealProperty : Type uIdealProperty}
  {ConcreteProperty : Type uConcreteProperty}

def LegacyTranslatedDeidealizationContext.PropertyRobustUnderDeidealizationAt
    (context :
      LegacyTranslatedDeidealizationContext
        Ideal Concrete IdealProperty ConcreteProperty Regime)
    (ideal : Ideal) (idealProperty : IdealProperty)
    (concreteProperty : ConcreteProperty) (regime : Regime) : Prop :=
  context.idealHas ideal idealProperty regime /\
    context.propertyTranslation idealProperty concreteProperty regime /\
      forall concrete,
        context.deidealizesTo ideal concrete regime ->
          context.concreteHas concrete concreteProperty regime

def IdealizationContext.toLegacyTranslatedDeidealizationContext
    (context :
      IdealizationContext Parameter Concrete Ideal Property Regime) :
    LegacyTranslatedDeidealizationContext
      Ideal Concrete Property Property Regime where
  idealHas := fun ideal property _regime => context.idealHas ideal property
  deidealizesTo := context.deidealizesTo
  propertyTranslation := fun idealProperty concreteProperty _regime =>
    idealProperty = concreteProperty
  concreteHas := context.concreteHas

theorem identity_property_robustness_realizes_legacy_translation
    (context :
      IdealizationContext Parameter Concrete Ideal Property Regime)
    (ideal : Ideal) (property : Property) (regime : Regime)
    (robust :
      context.PropertyRobustUnderDeidealization ideal property regime) :
    context.toLegacyTranslatedDeidealizationContext
      |>.PropertyRobustUnderDeidealizationAt
        ideal property property regime :=
  ⟨robust.1, rfl, robust.2⟩

def LimitingExplanation
    (context :
      IdealizationContext Parameter Concrete Ideal Property Regime)
    (ideal : Ideal) (concrete : Concrete)
    (property : Property) (regime : Regime) : Prop :=
  context.FormalLimitExists ideal /\
    context.idealHas ideal property /\
      context.deidealizesTo ideal concrete regime /\
        context.PropertyRobustUnderDeidealization ideal property regime

theorem limiting_explanation_reaches_concrete_system_through_robustness
    (context :
      IdealizationContext Parameter Concrete Ideal Property Regime)
    (ideal : Ideal) (concrete : Concrete)
    (property : Property) (regime : Regime)
    (explanation :
      LimitingExplanation context ideal concrete property regime) :
    context.concreteHas concrete property regime :=
  explanation.2.2.2.2 concrete explanation.2.2.1

structure IteratedLimitContext
    (FirstParameter : Type uFirst) (SecondParameter : Type uSecond)
    (Result : Type uResult) where
  firstThenSecond : Result
  secondThenFirst : Result

def IteratedLimitContext.LimitsCommute
    {FirstParameter : Type uFirst} {SecondParameter : Type uSecond}
    {Result : Type uResult}
    (context :
      IteratedLimitContext FirstParameter SecondParameter Result) : Prop :=
  context.firstThenSecond = context.secondThenFirst

theorem equal_iterated_results_establish_commuting_limits
    {FirstParameter : Type uFirst} {SecondParameter : Type uSecond}
    {Result : Type uResult}
    (context :
      IteratedLimitContext FirstParameter SecondParameter Result)
    (equality : context.firstThenSecond = context.secondThenFirst) :
    context.LimitsCommute :=
  equality

namespace Countermodels

def formalButPhysicallyUnlicensed :
    IdealizationContext Unit Unit Unit Unit Unit where
  family := fun _ => ()
  formalLimit := fun _ _ => True
  idealHas := fun _ _ => True
  concreteHas := fun _ _ _ => False
  deidealizesTo := fun _ _ _ => True

theorem formal_limit_does_not_justify_physical_extrapolation :
    formalButPhysicallyUnlicensed.FormalLimitExists () /\
      formalButPhysicallyUnlicensed.idealHas () () /\
      ¬formalButPhysicallyUnlicensed.PropertyRobustUnderDeidealization
        () () () := by
  refine ⟨trivial, trivial, ?_⟩
  intro robust
  exact robust.2 () trivial

def robustIdealWithoutSelectedDeidealization :
    IdealizationContext Unit Unit Unit Unit Unit where
  family := fun _ => ()
  formalLimit := fun _ _ => True
  idealHas := fun _ _ => True
  concreteHas := fun _ _ _ => False
  deidealizesTo := fun _ _ _ => False

theorem formal_limit_and_vacuous_robustness_without_deidealization_are_not_limiting_explanation :
    robustIdealWithoutSelectedDeidealization.FormalLimitExists () /\
      robustIdealWithoutSelectedDeidealization.idealHas () () /\
        robustIdealWithoutSelectedDeidealization.PropertyRobustUnderDeidealization
            () () () /\
          ¬LimitingExplanation
            robustIdealWithoutSelectedDeidealization () () () () := by
  refine ⟨trivial, trivial, ⟨trivial, ?_⟩, ?_⟩
  · intro concrete deidealizes
    exact deidealizes
  · intro explanation
    exact explanation.2.2.1

def orderSensitiveLimits :
    IteratedLimitContext Unit Unit Bool where
  firstThenSecond := false
  secondThenFirst := true

theorem iterated_limits_need_not_commute :
    ¬orderSensitiveLimits.LimitsCommute := by
  intro equality
  cases equality

end Countermodels

end PhysicsLogic.Deprecated.IdealizationExtensions
