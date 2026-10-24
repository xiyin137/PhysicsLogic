/-!
# Protected Prediction Transfer Across Regimes

A prediction calculated in one regime reaches another regime only when the
selected observable is defined at the source, the regimes are admissibly
connected, the observable is protected along that connection, and an explicit
transfer bridge is supplied.

Witten 1982 and Strominger-Vafa 1996 independently realize this narrow logic
for index-like observables. Laughlin 1981 realizes it for the property of
integer-quantized Hall response while explicitly not preserving the integer
witness. This module does not identify what supplies protection, equate
descriptions, or claim that arbitrary predictions survive a regime change.
Those meanings remain paper-local.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.ProtectedPredictionTransfer

universe uRegime uObservable uValue

/--
Prediction data together with paper-local relations recording admissible
regime connection and protection of a selected observable.
-/
structure ProtectedPredictionContext
    (Regime : Type uRegime) (Observable : Type uObservable)
    (Value : Type uValue) where
  observableIn : Observable -> Regime -> Prop
  predicts : Regime -> Observable -> Value -> Prop
  admissiblyConnected : Regime -> Regime -> Prop
  protectedAlong : Observable -> Regime -> Regime -> Prop

variable
  {Regime : Type uRegime} {Observable : Type uObservable}
  {Value : Type uValue}

def ProtectedPredictionContext.CalculationAt
    (context : ProtectedPredictionContext Regime Observable Value)
    (regime : Regime) (observable : Observable) (value : Value) : Prop :=
  context.observableIn observable regime ∧
    context.predicts regime observable value

/--
The bridge is the substantive preservation rule. Connection and protection
labels alone do not manufacture a prediction in the target regime.
-/
def ProtectedPredictionContext.ProtectedTransferBridge
    (context : ProtectedPredictionContext Regime Observable Value) : Prop :=
  ∀ source target observable value,
    context.admissiblyConnected source target →
      context.protectedAlong observable source target →
        context.predicts source observable value →
          context.predicts target observable value

def ProtectedPredictionContext.ProtectedTransferRouteAt
    (context : ProtectedPredictionContext Regime Observable Value)
    (source target : Regime) (observable : Observable) (value : Value) : Prop :=
  context.CalculationAt source observable value ∧
    context.observableIn observable target ∧
      context.admissiblyConnected source target ∧
        context.protectedAlong observable source target ∧
          context.ProtectedTransferBridge

def ProtectedPredictionContext.EstablishedPredictionAt
    (context : ProtectedPredictionContext Regime Observable Value)
    (source target : Regime) (observable : Observable) (value : Value) : Prop :=
  context.ProtectedTransferRouteAt source target observable value ∧
    context.predicts target observable value

theorem protected_transfer_route_establishes_target_prediction
    (context : ProtectedPredictionContext Regime Observable Value)
    (source target : Regime) (observable : Observable) (value : Value)
    (route :
      context.ProtectedTransferRouteAt source target observable value) :
    context.EstablishedPredictionAt source target observable value := by
  refine ⟨route, ?_⟩
  exact route.2.2.2.2 source target observable value
    route.2.2.1 route.2.2.2.1 route.1.2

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

namespace Countermodels

inductive TransferRegime where
  | source
  | target
  | controlSource
  | controlTarget
deriving DecidableEq

inductive TransferObservable where
  | selected
  | other
  | control
deriving DecidableEq

inductive TransferValue where
  | selected
  | changed
  | control
deriving DecidableEq

def protectedLabelWithoutTransfer :
    ProtectedPredictionContext
      TransferRegime TransferObservable TransferValue where
  observableIn
    | .selected, .source => True
    | .selected, .target => True
    | .control, .controlSource => True
    | .control, .controlTarget => True
    | _, _ => False
  predicts
    | .source, .selected, .selected => True
    | .target, .selected, .changed => True
    | .controlSource, .control, .control => True
    | .controlTarget, .control, .control => True
    | _, _, _ => False
  admissiblyConnected
    | .source, .target => True
    | .controlSource, .controlTarget => True
    | _, _ => False
  protectedAlong
    | .selected, .source, .target => True
    | .control, .controlSource, .controlTarget => True
    | _, _, _ => False

theorem connection_and_protection_labels_do_not_supply_transfer_bridge :
    protectedLabelWithoutTransfer.CalculationAt
        .source .selected .selected ∧
      protectedLabelWithoutTransfer.admissiblyConnected .source .target ∧
      protectedLabelWithoutTransfer.protectedAlong
          .selected .source .target ∧
      ¬protectedLabelWithoutTransfer.ProtectedTransferBridge := by
  refine ⟨⟨trivial, trivial⟩, trivial, trivial, ?_⟩
  intro bridge
  have targetPrediction :=
    bridge .source .target .selected .selected trivial trivial trivial
  exact targetPrediction

theorem source_calculation_does_not_supply_target_prediction :
    protectedLabelWithoutTransfer.CalculationAt
        .source .selected .selected ∧
      ¬protectedLabelWithoutTransfer.predicts
        .target .selected .selected := by
  exact ⟨⟨trivial, trivial⟩, id⟩

theorem source_connection_and_protection_do_not_complete_transfer_route :
    protectedLabelWithoutTransfer.CalculationAt
        .source .selected .selected ∧
      protectedLabelWithoutTransfer.admissiblyConnected .source .target ∧
      protectedLabelWithoutTransfer.protectedAlong
          .selected .source .target ∧
      ¬protectedLabelWithoutTransfer.ProtectedTransferRouteAt
        .source .target .selected .selected := by
  refine ⟨⟨trivial, trivial⟩, trivial, trivial, ?_⟩
  intro route
  exact connection_and_protection_labels_do_not_supply_transfer_bridge
    |>.2.2.2 route.2.2.2.2

def selectedObservableOnly :
    ProtectedPredictionContext
      TransferRegime TransferObservable TransferValue where
  observableIn
    | .selected, .source => True
    | .selected, .target => True
    | .other, .source => True
    | .other, .target => True
    | .control, .controlSource => True
    | .control, .controlTarget => True
    | _, _ => False
  predicts
    | .source, .selected, .selected => True
    | .source, .other, .selected => True
    | .target, .selected, .selected => True
    | .target, .other, .changed => True
    | .controlSource, .control, .control => True
    | .controlTarget, .control, .control => True
    | _, _, _ => False
  admissiblyConnected
    | .source, .target => True
    | .controlSource, .controlTarget => True
    | _, _ => False
  protectedAlong
    | .selected, .source, .target => True
    | .control, .controlSource, .controlTarget => True
    | _, _, _ => False

theorem selected_observable_transfer_bridge :
    selectedObservableOnly.ProtectedTransferBridge := by
  intro sourceRegime targetRegime observable value connected protection prediction
  cases sourceRegime <;> cases targetRegime <;>
    cases observable <;> cases value <;>
      simp_all [selectedObservableOnly]

theorem selected_observable_protection_does_not_transfer_another_observable :
    selectedObservableOnly.ProtectedTransferRouteAt
        .source .target .selected .selected ∧
      selectedObservableOnly.CalculationAt .source .other .selected ∧
      ¬selectedObservableOnly.predicts .target .other .selected := by
  exact
    ⟨⟨⟨trivial, trivial⟩, trivial, trivial, trivial,
        selected_observable_transfer_bridge⟩,
      ⟨trivial, trivial⟩, id⟩

theorem protected_transfer_distinguishes_regimes_observables_values_and_control_routes :
    protectedLabelWithoutTransfer.predicts
        .source .selected .selected ∧
      protectedLabelWithoutTransfer.predicts
          .target .selected .changed ∧
        ¬protectedLabelWithoutTransfer.protectedAlong
            .other .source .target ∧
          selectedObservableOnly.EstablishedPredictionAt
              .controlSource .controlTarget .control .control ∧
            ¬selectedObservableOnly.predicts
                .target .other .selected ∧
              selectedObservableOnly.predicts .target .other .changed := by
  have controlRoute :
      selectedObservableOnly.ProtectedTransferRouteAt
        .controlSource .controlTarget .control .control :=
    ⟨⟨trivial, trivial⟩, trivial, trivial, trivial,
      selected_observable_transfer_bridge⟩
  exact ⟨trivial, trivial, id,
    protected_transfer_route_establishes_target_prediction
      selectedObservableOnly .controlSource .controlTarget
        .control .control controlRoute,
    id, trivial⟩

inductive QuantizationRegime where
  | ideal
  | dirty
  | control
deriving DecidableEq

inductive QuantizationObservable where
  | hallQuantization
  | control
deriving DecidableEq

inductive QuantizationProperty where
  | integerQuantized
  | control
deriving DecidableEq

def quantizationWitnessAt : QuantizationRegime → Int → Prop
  | .ideal, witness => witness = 1
  | .dirty, witness => witness = 0
  | .control, witness => witness = 2

/--
The protected value can itself be a property. Here both regimes possess an
integer witness, although no single integer witnesses the property in both.
-/
def existentialQuantizationProperty :
    ProtectedPredictionContext
      QuantizationRegime QuantizationObservable QuantizationProperty where
  observableIn
    | .hallQuantization, .ideal => True
    | .hallQuantization, .dirty => True
    | .control, .control => True
    | _, _ => False
  predicts
    | .ideal, .hallQuantization, .integerQuantized =>
        ∃ witness, quantizationWitnessAt .ideal witness
    | .dirty, .hallQuantization, .integerQuantized =>
        ∃ witness, quantizationWitnessAt .dirty witness
    | .control, .control, .control =>
        ∃ witness, quantizationWitnessAt .control witness
    | _, _, _ => False
  admissiblyConnected
    | .ideal, .dirty => True
    | .control, .control => True
    | _, _ => False
  protectedAlong
    | .hallQuantization, .ideal, .dirty => True
    | .control, .control, .control => True
    | _, _, _ => False

theorem existential_quantization_property_transfers_without_common_witness :
    existentialQuantizationProperty.EstablishedPredictionAt
        .ideal .dirty .hallQuantization .integerQuantized ∧
      ¬∃ witness,
        quantizationWitnessAt .ideal witness ∧
          quantizationWitnessAt .dirty witness := by
  have bridge : existentialQuantizationProperty.ProtectedTransferBridge := by
    intro source target observable value connected protection prediction
    cases source <;> cases target <;> cases observable <;> cases value <;>
      simp_all [existentialQuantizationProperty, quantizationWitnessAt]
  have route :
      existentialQuantizationProperty.ProtectedTransferRouteAt
        .ideal .dirty .hallQuantization .integerQuantized :=
    ⟨⟨trivial, ⟨1, rfl⟩⟩, trivial, trivial, trivial, bridge⟩
  refine
    ⟨protected_transfer_route_establishes_target_prediction
        existentialQuantizationProperty .ideal .dirty
          .hallQuantization .integerQuantized route,
      ?_⟩
  rintro ⟨witness, idealWitness, dirtyWitness⟩
  have oneEqualsZero : (1 : Int) = 0 :=
    idealWitness.symm.trans dirtyWitness
  simp at oneEqualsZero

end Countermodels

end PhysicsLogic.Paradigm.ProtectedPredictionTransfer
