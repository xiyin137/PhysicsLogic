import PhysicsLogic.Philosophy.Representation

/-!
Archived observable-sector limit prototype.

The active client audit found that this definition encoded convergence as
eventual exact equivalence of prediction relations. That is not Stanley
1968's value-level free-energy convergence, and no second paper independently
realized the same contract. The prototype is retained here as executable
historical material rather than as active paradigm semantics.
-/

set_option autoImplicit false

namespace PhysicsLogic.Deprecated.ObservableSectorLimitPrototype

open PhysicsLogic.Philosophy.Representation

universe u v w x y

structure LimitContext
    (Parameter : Type u) (Description : Type v)
    (Regime : Type w) (Observable : Type x) (Value : Type y) where
  family : Parameter -> Description
  limitingDescription : Description
  predictions : PredictionContext Description Regime Observable Value
  eventually : (Parameter -> Prop) -> Prop

def LimitContext.ConvergesInSector
    {Parameter : Type u} {Description : Type v}
    {Regime : Type w} {Observable : Type x} {Value : Type y}
    (context :
      LimitContext Parameter Description Regime Observable Value)
    (regime : Regime) (sector : ObservableSector Observable) : Prop :=
  forall observable,
    sector observable ->
      context.predictions.observableIn observable regime ->
        context.eventually fun parameter =>
          forall value,
            context.predictions.predicts
                (context.family parameter) observable value <->
              context.predictions.predicts
                context.limitingDescription observable value

def LimitContext.ConvergesForAllObservables
    {Parameter : Type u} {Description : Type v}
    {Regime : Type w} {Observable : Type x} {Value : Type y}
    (context :
      LimitContext Parameter Description Regime Observable Value)
    (regime : Regime) : Prop :=
  context.ConvergesInSector regime (fun _ => True)

theorem total_convergence_implies_sector_convergence
    {Parameter : Type u} {Description : Type v}
    {Regime : Type w} {Observable : Type x} {Value : Type y}
    (context :
      LimitContext Parameter Description Regime Observable Value)
    (regime : Regime) (sector : ObservableSector Observable)
    (total : context.ConvergesForAllObservables regime) :
    context.ConvergesInSector regime sector := by
  intro observable _selected observableIn
  exact total observable trivial observableIn

namespace Countermodels

inductive Description where
  | finite
  | limit
deriving DecidableEq

def selectedSectorLimit :
    LimitContext Unit Description Unit Bool Bool where
  family := fun _ => .finite
  limitingDescription := .limit
  predictions :=
    { observableIn := fun _ _ => True
      predicts
        | .finite, observable, value =>
            if observable then value = true else value = false
        | .limit, _, value => value = true }
  eventually := fun property => property ()

theorem convergence_holds_in_selected_sector :
    selectedSectorLimit.ConvergesInSector () (fun observable => observable) := by
  intro observable selected observableIn
  cases observable <;> simp_all [selectedSectorLimit]

theorem convergence_fails_outside_selected_sector :
    ¬selectedSectorLimit.ConvergesForAllObservables () := by
  intro total
  have agreement := total false trivial trivial
  have valueAgreement := agreement false
  simp [selectedSectorLimit] at valueAgreement

theorem sector_convergence_does_not_imply_total_convergence :
    selectedSectorLimit.ConvergesInSector
        () (fun observable => observable) /\
      ¬selectedSectorLimit.ConvergesForAllObservables () :=
  ⟨convergence_holds_in_selected_sector,
    convergence_fails_outside_selected_sector⟩

end Countermodels

end PhysicsLogic.Deprecated.ObservableSectorLimitPrototype
