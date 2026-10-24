/-!
Archived prototype removed from the active package after a primary-source and
client audit. The generic coupling-regime and complete-saddle abstractions had
no active paper realization. The independently grounded protected-prediction
fragment now lives in `PhysicsLogic/Paradigm/ProtectedPredictionTransfer.lean`.
-/

import PhysicsLogic.Paradigm.ScaleAndRegime

/-!
# Coupling-Regime and Semiclassical Limit Adapters

A weak-coupling calculation reaches another coupling regime only through a
declared protection or continuation principle. A semiclassical expansion is
scoped by its regime, observable sector, accuracy, and coverage of relevant
saddles; expansion around one saddle is not completeness.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.CouplingAndSemiclassicalLimits

open PhysicsLogic.Philosophy.Representation
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uRegime uObservable uValue uDescription uSaddle uAccuracy

/--
Predictions that may be transported between regimes only when the regimes are
admissibly connected, the selected observable is protected along that
connection, and an explicit transfer bridge is supplied.
-/
structure ProtectedPredictionContext
    (Regime : Type uRegime) (Observable : Type uObservable)
    (Value : Type uValue) where
  observableIn : Observable → Regime → Prop
  predicts : Regime → Observable → Value → Prop
  admissiblyConnected : Regime → Regime → Prop
  protectedAlong : Observable → Regime → Regime → Prop

variable
  {Regime : Type uRegime} {Observable : Type uObservable}
  {Value : Type uValue}

def ProtectedPredictionContext.CalculationAt
    (context : ProtectedPredictionContext Regime Observable Value)
    (regime : Regime) (observable : Observable) (value : Value) : Prop :=
  context.observableIn observable regime ∧
    context.predicts regime observable value

def ProtectedPredictionContext.ProtectedTransferBridge
    (context : ProtectedPredictionContext Regime Observable Value) : Prop :=
  ∀ source target observable value,
    context.admissiblyConnected source target →
      context.protectedAlong observable source target →
        context.predicts source observable value →
          context.predicts target observable value

theorem protected_calculation_transfers_through_declared_bridge
    (context : ProtectedPredictionContext Regime Observable Value)
    (source target : Regime) (observable : Observable) (value : Value)
    (calculation : context.CalculationAt source observable value)
    (connected : context.admissiblyConnected source target)
    (protection : context.protectedAlong observable source target)
    (bridge : context.ProtectedTransferBridge) :
    context.predicts target observable value :=
  bridge source target observable value
    connected protection calculation.2

structure CouplingRegimeContext
    (Regime : Type uRegime) (Observable : Type uObservable)
    (Value : Type uValue) where
  observableIn : Observable → Regime → Prop
  predicts : Regime → Observable → Value → Prop
  weaklyCoupled : Regime → Prop
  stronglyCoupled : Regime → Prop
  admissiblyConnected : Regime → Regime → Prop
  protectedAlong : Observable → Regime → Regime → Prop

def CouplingRegimeContext.WeakCouplingCalculationAt
    (context : CouplingRegimeContext Regime Observable Value)
    (regime : Regime) (observable : Observable) (value : Value) : Prop :=
  context.weaklyCoupled regime ∧
    context.observableIn observable regime ∧
      context.predicts regime observable value

def CouplingRegimeContext.ProtectedTransferBridge
    (context : CouplingRegimeContext Regime Observable Value) : Prop :=
  ∀ source target observable value,
    context.weaklyCoupled source →
      context.stronglyCoupled target →
        context.admissiblyConnected source target →
          context.protectedAlong observable source target →
            context.predicts source observable value →
              context.predicts target observable value

theorem weak_coupling_calculation_reaches_strong_coupling_through_protection
    (context : CouplingRegimeContext Regime Observable Value)
    (source target : Regime) (observable : Observable) (value : Value)
    (calculation :
      context.WeakCouplingCalculationAt source observable value)
    (targetStrong : context.stronglyCoupled target)
    (connected : context.admissiblyConnected source target)
    (protection : context.protectedAlong observable source target)
    (bridge : context.ProtectedTransferBridge) :
    context.predicts target observable value :=
  bridge source target observable value
    calculation.1 targetStrong connected protection calculation.2.2

structure SemiclassicalContext
    (Description : Type uDescription) (Saddle : Type uSaddle)
    (Regime : Type uRegime) (Observable : Type uObservable)
    (Value : Type uValue) (Accuracy : Type uAccuracy) where
  semiclassicalDescription : Description
  exactDescription : Description
  predictions : PredictionContext Description Regime Observable Value
  validity : ValidityContext Description Regime
  agreesWithin : Accuracy → Value → Value → Prop
  relevantSaddle : Saddle → Regime → Prop
  expansionAround : Description → Saddle → Regime → Prop
  includedSaddle : Description → Saddle → Regime → Prop

variable
  {Description : Type uDescription} {Saddle : Type uSaddle}
  {Accuracy : Type uAccuracy}

def SemiclassicalContext.toApproximationContext
    (context :
      SemiclassicalContext
        Description Saddle Regime Observable Value Accuracy) :
    ApproximationContext Description Regime Observable Value Accuracy where
  predictions := context.predictions
  validity := context.validity
  agreesWithin := context.agreesWithin

def SemiclassicalContext.RelevantSaddlesCoveredAt
    (context :
      SemiclassicalContext
        Description Saddle Regime Observable Value Accuracy)
    (regime : Regime) : Prop :=
  ∀ saddle,
    context.relevantSaddle saddle regime →
      context.expansionAround
          context.semiclassicalDescription saddle regime ∧
        context.includedSaddle
          context.semiclassicalDescription saddle regime

/--
The bridge packages the mathematical and physical claim that a complete
semiclassical saddle expansion controls the exact description to a declared
accuracy in a declared observable sector.
-/
def SemiclassicalContext.SaddleControlBridge
    (context :
      SemiclassicalContext
        Description Saddle Regime Observable Value Accuracy) :
    Prop :=
  ∀ regime sector accuracy,
    context.RelevantSaddlesCoveredAt regime →
      context.toApproximationContext.ControlledApproximation
        context.semiclassicalDescription context.exactDescription
          regime sector accuracy

theorem complete_saddle_coverage_yields_controlled_semiclassical_approximation
    (context :
      SemiclassicalContext
        Description Saddle Regime Observable Value Accuracy)
    (regime : Regime) (sector : ObservableSector Observable)
    (accuracy : Accuracy)
    (coverage : context.RelevantSaddlesCoveredAt regime)
    (bridge : context.SaddleControlBridge) :
    context.toApproximationContext.ControlledApproximation
      context.semiclassicalDescription context.exactDescription
        regime sector accuracy :=
  bridge regime sector accuracy coverage

namespace Countermodels

inductive TransferRegime where
  | source
  | target
deriving DecidableEq

def protectedLabelWithoutTransfer :
    ProtectedPredictionContext TransferRegime Unit Bool where
  observableIn := fun _ _ => True
  predicts
    | .source, _, value => value = false
    | .target, _, value => value = true
  admissiblyConnected := fun sourceRegime targetRegime =>
    sourceRegime = .source ∧ targetRegime = .target
  protectedAlong := fun _ _ _ => True

theorem connection_and_protection_labels_do_not_supply_transfer_bridge :
    protectedLabelWithoutTransfer.CalculationAt .source () false ∧
      protectedLabelWithoutTransfer.admissiblyConnected .source .target ∧
      protectedLabelWithoutTransfer.protectedAlong () .source .target ∧
      ¬protectedLabelWithoutTransfer.ProtectedTransferBridge := by
  refine ⟨⟨trivial, rfl⟩, ⟨rfl, rfl⟩, trivial, ?_⟩
  intro bridge
  have targetPrediction :=
    bridge .source .target () false ⟨rfl, rfl⟩ trivial rfl
  cases targetPrediction

inductive CouplingRegime where
  | weak
  | strong
deriving DecidableEq

def unprotectedCouplingChange :
    CouplingRegimeContext CouplingRegime Unit Bool where
  observableIn := fun _ _ => True
  predicts
    | .weak, _, value => value = false
    | .strong, _, value => value = true
  weaklyCoupled := fun regime => regime = .weak
  stronglyCoupled := fun regime => regime = .strong
  admissiblyConnected := fun source target =>
    source = .weak ∧ target = .strong
  protectedAlong := fun _ _ _ => True

theorem weak_result_does_not_automatically_survive_strong_coupling :
    unprotectedCouplingChange.WeakCouplingCalculationAt
        .weak () false ∧
      unprotectedCouplingChange.stronglyCoupled .strong ∧
      unprotectedCouplingChange.admissiblyConnected .weak .strong ∧
      unprotectedCouplingChange.protectedAlong () .weak .strong ∧
      ¬unprotectedCouplingChange.predicts .strong () false := by
  simp [CouplingRegimeContext.WeakCouplingCalculationAt,
    unprotectedCouplingChange]

inductive ApproximationDescription where
  | semiclassical
  | exact
deriving DecidableEq

inductive TestSaddle where
  | selected
  | omitted
deriving DecidableEq

def incompleteSemiclassicalExpansion :
    SemiclassicalContext
      ApproximationDescription TestSaddle Unit Unit Bool Unit where
  semiclassicalDescription := .semiclassical
  exactDescription := .exact
  predictions :=
    { observableIn := fun _ _ => True
      predicts
        | .semiclassical, _, value => value = false
        | .exact, _, _ => True }
  validity := { validAt := fun _ _ => True }
  agreesWithin := fun _ _ _ => True
  relevantSaddle := fun _ _ => True
  expansionAround := fun description saddle _ =>
    description = .semiclassical ∧ saddle = .selected
  includedSaddle := fun description saddle _ =>
    description = .semiclassical ∧ saddle = .selected

theorem expansion_around_one_saddle_is_not_complete_coverage :
    incompleteSemiclassicalExpansion.expansionAround
        .semiclassical .selected () ∧
      ¬incompleteSemiclassicalExpansion.RelevantSaddlesCoveredAt () := by
  constructor
  · exact ⟨rfl, rfl⟩
  · intro coverage
    have omitted := coverage .omitted trivial
    cases omitted.1.2

theorem loose_accuracy_semiclassical_control :
    incompleteSemiclassicalExpansion.toApproximationContext.ControlledApproximation
      .semiclassical .exact () (fun _ => True) () := by
  refine ⟨trivial, trivial, ?_⟩
  intro observable selected observableIn targetValue targetPrediction
  exact ⟨false, rfl, trivial⟩

theorem controlled_semiclassical_approximation_need_not_be_exact_agreement :
    incompleteSemiclassicalExpansion.toApproximationContext.ControlledApproximation
        .semiclassical .exact () (fun _ => True) () ∧
      ¬incompleteSemiclassicalExpansion.predictions.EmpiricallyEquivalent
        .semiclassical .exact () (fun _ => True) := by
  refine ⟨loose_accuracy_semiclassical_control, ?_⟩
  intro equivalent
  have exactAgreement := equivalent () trivial trivial true
  simp [incompleteSemiclassicalExpansion] at exactAgreement

end Countermodels

end PhysicsLogic.Paradigm.CouplingAndSemiclassicalLimits
