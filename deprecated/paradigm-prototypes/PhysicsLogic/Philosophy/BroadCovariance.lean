/-!
# Deprecated Broad Covariance Context

This executable archive preserves the former six-parameter context combining
law-form covariance, physical representation, and observable values. The
active module now exposes exact law-covariance and physical-redescription
contracts separately.
-/

set_option autoImplicit false

namespace PhysicsLogic.Philosophy.Covariance

universe
  uDescription uTransformation uLaw uSituation uObservable uValue

structure CovarianceContext
    (Description : Type uDescription)
    (Transformation : Type uTransformation)
    (Law : Type uLaw) (Situation : Type uSituation)
    (Observable : Type uObservable) (Value : Type uValue) where
  admissibleReexpression : Transformation → Prop
  reexpresses :
    Transformation → Description → Description → Prop
  lawSatisfied : Law → Description → Prop
  represents : Description → Situation → Prop
  observableValue : Description → Observable → Value

variable
  {Description : Type uDescription}
  {Transformation : Type uTransformation}
  {Law : Type uLaw} {Situation : Type uSituation}
  {Observable : Type uObservable} {Value : Type uValue}

def CovarianceContext.LawCovariant
    (context :
      CovarianceContext
        Description Transformation Law Situation Observable Value)
    (law : Law) : Prop :=
  ∀ transformation first second,
    context.admissibleReexpression transformation →
      context.reexpresses transformation first second →
        (context.lawSatisfied law first ↔
          context.lawSatisfied law second)

/-- The selected redescription relation has at least one admissible instance. -/
def CovarianceContext.ReexpressionScopeInhabited
    (context :
      CovarianceContext
        Description Transformation Law Situation Observable Value) : Prop :=
  ∃ transformation first second,
    context.admissibleReexpression transformation ∧
      context.reexpresses transformation first second

/-- Law covariance together with an actual admissible redescription. -/
def CovarianceContext.NonvacuousLawCovariant
    (context :
      CovarianceContext
        Description Transformation Law Situation Observable Value)
    (law : Law) : Prop :=
  context.LawCovariant law ∧ context.ReexpressionScopeInhabited

def CovarianceContext.SamePhysicalSituation
    (context :
      CovarianceContext
        Description Transformation Law Situation Observable Value)
    (first second : Description) : Prop :=
  ∃ situation,
    context.represents first situation ∧
      context.represents second situation

def CovarianceContext.InterpretationBridge
    (context :
      CovarianceContext
        Description Transformation Law Situation Observable Value) :
    Prop :=
  ∀ transformation first second,
    context.admissibleReexpression transformation →
      context.reexpresses transformation first second →
        context.SamePhysicalSituation first second

def CovarianceContext.ObservableBridge
    (context :
      CovarianceContext
        Description Transformation Law Situation Observable Value) :
    Prop :=
  ∀ first second,
    context.SamePhysicalSituation first second →
      ∀ observable,
        context.observableValue first observable =
          context.observableValue second observable

theorem covariant_reexpression_preserves_law_satisfaction
    (context :
      CovarianceContext
        Description Transformation Law Situation Observable Value)
    (law : Law) (transformation : Transformation)
    (first second : Description)
    (covariant : context.LawCovariant law)
    (admissible :
      context.admissibleReexpression transformation)
    (reexpression :
      context.reexpresses transformation first second)
    (satisfied : context.lawSatisfied law first) :
    context.lawSatisfied law second :=
  (covariant transformation first second admissible reexpression).mp
    satisfied

theorem nonvacuous_law_covariance_has_admissible_reexpression
    (context :
      CovarianceContext
        Description Transformation Law Situation Observable Value)
    (law : Law)
    (covariant : context.NonvacuousLawCovariant law) :
    ∃ transformation first second,
      context.admissibleReexpression transformation ∧
        context.reexpresses transformation first second :=
  covariant.2

theorem nonvacuous_covariant_reexpression_preserves_law_satisfaction
    (context :
      CovarianceContext
        Description Transformation Law Situation Observable Value)
    (law : Law) (transformation : Transformation)
    (first second : Description)
    (covariant : context.NonvacuousLawCovariant law)
    (admissible : context.admissibleReexpression transformation)
    (reexpression : context.reexpresses transformation first second)
    (satisfied : context.lawSatisfied law first) :
    context.lawSatisfied law second :=
  covariant_reexpression_preserves_law_satisfaction
    context law transformation first second covariant.1 admissible
      reexpression satisfied

theorem physical_observable_agreement_requires_interpretation_bridges
    (context :
      CovarianceContext
        Description Transformation Law Situation Observable Value)
    (transformation : Transformation)
    (first second : Description) (observable : Observable)
    (admissible :
      context.admissibleReexpression transformation)
    (reexpression :
      context.reexpresses transformation first second)
    (interpretation : context.InterpretationBridge)
    (observableBridge : context.ObservableBridge) :
    context.observableValue first observable =
      context.observableValue second observable :=
  observableBridge first second
    (interpretation transformation first second admissible reexpression)
    observable

namespace Countermodels

inductive TestDescription where
  | first
  | second
deriving DecidableEq

inductive TestTransformation where
  | coordinateChange
deriving DecidableEq

def covariantWithoutInterpretation :
    CovarianceContext
      TestDescription TestTransformation Unit TestDescription Unit Bool where
  admissibleReexpression := fun _ => True
  reexpresses := fun _ initial final =>
    initial = .first ∧ final = .second
  lawSatisfied := fun _ _ => True
  represents := fun description situation => description = situation
  observableValue
    | .first, _ => false
    | .second, _ => true

theorem covariant_without_interpretation_has_covariant_law :
    covariantWithoutInterpretation.LawCovariant () := by
  intro transformation initial final admissible reexpression
  exact ⟨fun _ => trivial, fun _ => trivial⟩

theorem covariant_without_interpretation_has_nonvacuous_covariant_law :
    covariantWithoutInterpretation.NonvacuousLawCovariant () :=
  ⟨covariant_without_interpretation_has_covariant_law,
    ⟨.coordinateChange, .first, .second, trivial, rfl, rfl⟩⟩

theorem covariance_does_not_establish_same_physical_situation :
    covariantWithoutInterpretation.LawCovariant () ∧
      ¬covariantWithoutInterpretation.InterpretationBridge := by
  constructor
  · exact covariant_without_interpretation_has_covariant_law
  · intro bridge
    have same :=
      bridge .coordinateChange .first .second trivial
        ⟨rfl, rfl⟩
    obtain ⟨situation, firstRepresents, secondRepresents⟩ := same
    have impossible : TestDescription.first = .second :=
      firstRepresents.trans secondRepresents.symm
    cases impossible

theorem covariance_alone_does_not_force_observable_agreement :
    covariantWithoutInterpretation.LawCovariant () ∧
      covariantWithoutInterpretation.observableValue .first () ≠
        covariantWithoutInterpretation.observableValue .second () := by
  exact
    ⟨covariant_without_interpretation_has_covariant_law,
      by decide⟩

theorem nonvacuous_covariance_does_not_establish_same_physical_situation :
    covariantWithoutInterpretation.NonvacuousLawCovariant () ∧
      ¬covariantWithoutInterpretation.InterpretationBridge :=
  ⟨covariant_without_interpretation_has_nonvacuous_covariant_law,
    covariance_does_not_establish_same_physical_situation.2⟩

theorem nonvacuous_covariance_does_not_force_observable_agreement :
    covariantWithoutInterpretation.NonvacuousLawCovariant () ∧
      covariantWithoutInterpretation.observableValue .first () ≠
        covariantWithoutInterpretation.observableValue .second () :=
  ⟨covariant_without_interpretation_has_nonvacuous_covariant_law,
    covariance_alone_does_not_force_observable_agreement.2⟩

def emptyReexpressionScope :
    CovarianceContext Empty Empty Unit Empty Empty Empty where
  admissibleReexpression := fun transformation => nomatch transformation
  reexpresses := fun transformation => nomatch transformation
  lawSatisfied := fun _ description => nomatch description
  represents := fun description => nomatch description
  observableValue := fun description => nomatch description

theorem universal_covariance_can_hold_without_any_reexpression :
    emptyReexpressionScope.LawCovariant () ∧
      ¬emptyReexpressionScope.NonvacuousLawCovariant () := by
  constructor
  · intro transformation
    exact nomatch transformation
  · intro nonvacuous
    obtain ⟨transformation, _first, _second, _admissible, _reexpresses⟩ :=
      nonvacuous.2
    exact nomatch transformation

end Countermodels

end PhysicsLogic.Philosophy.Covariance
