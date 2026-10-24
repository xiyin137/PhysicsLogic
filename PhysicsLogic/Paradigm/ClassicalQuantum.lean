import PhysicsLogic.Paradigm.ScaleAndRegime

/-!
# Controlled Classical Recovery

This active dossier retains the neutral recovery contract independently used
by Feynman 1948 and GRW 1986. A quantum description, a controlled regime, a
paper-local calculation, and an explicit bridge are all required before a
classical behavior is established. Earlier unexercised feature-family
prototypes are preserved under deprecated/paradigm-prototypes/.

The prediction-grounded extension below keeps a second boundary explicit:
even a nonvacuous controlled approximation between distinct descriptions is
not yet a classical-recovery claim until a paper supplies the physical
interpretation that the approximating description exhibits classical
behavior. This is the shared pressure in the large-rank supergravity routes
of Maldacena 1997 and Gubser-Klebanov-Polyakov 1998.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.ClassicalQuantum

open PhysicsLogic.Philosophy.Representation
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uQuantumDescription uClassicalDescription uQuantumRegime uClassicalRegime
  uDescription uRegime uObservable uValue uAccuracy

/--
A controlled route by which a quantum description recovers a classical
description.  This is structural or dynamical recovery, not by definition
prediction-level equivalence.  The paper-local calculation and the bridge
from that calculation to classical behavior remain separate propositions.
-/
structure ClassicalRecoveryContext
    (QuantumDescription : Type uQuantumDescription)
    (ClassicalDescription : Type uClassicalDescription)
    (QuantumRegime : Type uQuantumRegime)
    (ClassicalRegime : Type uClassicalRegime) where
  classicalDescriptionOf : QuantumDescription → ClassicalDescription
  quantumDescriptionValidAt : QuantumDescription → QuantumRegime → Prop
  controlConditionAt :
    QuantumDescription → QuantumRegime → ClassicalRegime → Prop
  recoveryCalculationAt :
    QuantumDescription → ClassicalDescription →
      QuantumRegime → ClassicalRegime → Prop
  classicalBehaviorAt : ClassicalDescription → ClassicalRegime → Prop

def ClassicalRecoveryContext.SetupAt
    {QuantumDescription : Type uQuantumDescription}
    {ClassicalDescription : Type uClassicalDescription}
    {QuantumRegime : Type uQuantumRegime}
    {ClassicalRegime : Type uClassicalRegime}
    (context :
      ClassicalRecoveryContext
        QuantumDescription ClassicalDescription QuantumRegime ClassicalRegime)
    (quantum : QuantumDescription) (quantumRegime : QuantumRegime)
    (classicalRegime : ClassicalRegime) : Prop :=
  context.quantumDescriptionValidAt quantum quantumRegime ∧
    context.controlConditionAt quantum quantumRegime classicalRegime

def ClassicalRecoveryContext.RecoveryBridgeAt
    {QuantumDescription : Type uQuantumDescription}
    {ClassicalDescription : Type uClassicalDescription}
    {QuantumRegime : Type uQuantumRegime}
    {ClassicalRegime : Type uClassicalRegime}
    (context :
      ClassicalRecoveryContext
        QuantumDescription ClassicalDescription QuantumRegime ClassicalRegime)
    (quantum : QuantumDescription) (quantumRegime : QuantumRegime)
    (classicalRegime : ClassicalRegime) : Prop :=
  context.SetupAt quantum quantumRegime classicalRegime →
    context.recoveryCalculationAt
        quantum (context.classicalDescriptionOf quantum)
          quantumRegime classicalRegime →
      context.classicalBehaviorAt
        (context.classicalDescriptionOf quantum) classicalRegime

def ClassicalRecoveryContext.RouteApplicableAt
    {QuantumDescription : Type uQuantumDescription}
    {ClassicalDescription : Type uClassicalDescription}
    {QuantumRegime : Type uQuantumRegime}
    {ClassicalRegime : Type uClassicalRegime}
    (context :
      ClassicalRecoveryContext
        QuantumDescription ClassicalDescription QuantumRegime ClassicalRegime)
    (quantum : QuantumDescription) (quantumRegime : QuantumRegime)
    (classicalRegime : ClassicalRegime) : Prop :=
  context.SetupAt quantum quantumRegime classicalRegime ∧
    context.recoveryCalculationAt
        quantum (context.classicalDescriptionOf quantum)
          quantumRegime classicalRegime ∧
      context.RecoveryBridgeAt quantum quantumRegime classicalRegime

def ClassicalRecoveryContext.EstablishedAt
    {QuantumDescription : Type uQuantumDescription}
    {ClassicalDescription : Type uClassicalDescription}
    {QuantumRegime : Type uQuantumRegime}
    {ClassicalRegime : Type uClassicalRegime}
    (context :
      ClassicalRecoveryContext
        QuantumDescription ClassicalDescription QuantumRegime ClassicalRegime)
    (quantum : QuantumDescription) (quantumRegime : QuantumRegime)
    (classicalRegime : ClassicalRegime) : Prop :=
  context.RouteApplicableAt quantum quantumRegime classicalRegime ∧
    context.classicalBehaviorAt
      (context.classicalDescriptionOf quantum) classicalRegime

theorem applicable_route_establishes_controlled_classical_recovery
    {QuantumDescription : Type uQuantumDescription}
    {ClassicalDescription : Type uClassicalDescription}
    {QuantumRegime : Type uQuantumRegime}
    {ClassicalRegime : Type uClassicalRegime}
    (context :
      ClassicalRecoveryContext
        QuantumDescription ClassicalDescription QuantumRegime ClassicalRegime)
    (quantum : QuantumDescription) (quantumRegime : QuantumRegime)
    (classicalRegime : ClassicalRegime)
    (route :
      context.RouteApplicableAt quantum quantumRegime classicalRegime) :
    context.EstablishedAt quantum quantumRegime classicalRegime :=
  ⟨route, route.2.2 route.1 route.2.1⟩

theorem established_classical_recovery_exposes_validity_control_and_behavior
    {QuantumDescription : Type uQuantumDescription}
    {ClassicalDescription : Type uClassicalDescription}
    {QuantumRegime : Type uQuantumRegime}
    {ClassicalRegime : Type uClassicalRegime}
    (context :
      ClassicalRecoveryContext
        QuantumDescription ClassicalDescription QuantumRegime ClassicalRegime)
    (quantum : QuantumDescription) (quantumRegime : QuantumRegime)
    (classicalRegime : ClassicalRegime)
    (established :
      context.EstablishedAt quantum quantumRegime classicalRegime) :
    context.quantumDescriptionValidAt quantum quantumRegime ∧
      context.controlConditionAt quantum quantumRegime classicalRegime ∧
        context.classicalBehaviorAt
          (context.classicalDescriptionOf quantum) classicalRegime :=
  ⟨established.1.1.1, established.1.1.2, established.2⟩

/--
An exactness-aware extension of controlled classical recovery. Exact
replacement is a separate paper- or framework-local relation; it is not
inferred from recovery of selected classical behavior.
-/
structure ClassicalRecoveryExactnessContext
    (QuantumDescription : Type uQuantumDescription)
    (ClassicalDescription : Type uClassicalDescription)
    (QuantumRegime : Type uQuantumRegime)
    (ClassicalRegime : Type uClassicalRegime)
    extends
      ClassicalRecoveryContext
        QuantumDescription ClassicalDescription QuantumRegime ClassicalRegime
    where
  exactClassicalReplacementAt :
    QuantumDescription → ClassicalDescription →
      QuantumRegime → ClassicalRegime → Prop

def ClassicalRecoveryExactnessContext.EffectiveButNotExactAt
    {QuantumDescription : Type uQuantumDescription}
    {ClassicalDescription : Type uClassicalDescription}
    {QuantumRegime : Type uQuantumRegime}
    {ClassicalRegime : Type uClassicalRegime}
    (context :
      ClassicalRecoveryExactnessContext
        QuantumDescription ClassicalDescription QuantumRegime ClassicalRegime)
    (quantum : QuantumDescription) (quantumRegime : QuantumRegime)
    (classicalRegime : ClassicalRegime) : Prop :=
  context.toClassicalRecoveryContext.EstablishedAt
      quantum quantumRegime classicalRegime ∧
    ¬context.exactClassicalReplacementAt
      quantum (context.classicalDescriptionOf quantum)
        quantumRegime classicalRegime

theorem controlled_recovery_and_failed_exact_replacement_establish_effective_classicality
    {QuantumDescription : Type uQuantumDescription}
    {ClassicalDescription : Type uClassicalDescription}
    {QuantumRegime : Type uQuantumRegime}
    {ClassicalRegime : Type uClassicalRegime}
    (context :
      ClassicalRecoveryExactnessContext
        QuantumDescription ClassicalDescription QuantumRegime ClassicalRegime)
    (quantum : QuantumDescription) (quantumRegime : QuantumRegime)
    (classicalRegime : ClassicalRegime)
    (recovery :
      context.toClassicalRecoveryContext.EstablishedAt
        quantum quantumRegime classicalRegime)
    (notExact :
      ¬context.exactClassicalReplacementAt
        quantum (context.classicalDescriptionOf quantum)
          quantumRegime classicalRegime) :
    context.EffectiveButNotExactAt
      quantum quantumRegime classicalRegime :=
  ⟨recovery, notExact⟩

theorem effective_classicality_exposes_controlled_recovery
    {QuantumDescription : Type uQuantumDescription}
    {ClassicalDescription : Type uClassicalDescription}
    {QuantumRegime : Type uQuantumRegime}
    {ClassicalRegime : Type uClassicalRegime}
    (context :
      ClassicalRecoveryExactnessContext
        QuantumDescription ClassicalDescription QuantumRegime ClassicalRegime)
    (quantum : QuantumDescription) (quantumRegime : QuantumRegime)
    (classicalRegime : ClassicalRegime)
    (effective :
      context.EffectiveButNotExactAt
        quantum quantumRegime classicalRegime) :
    context.toClassicalRecoveryContext.EstablishedAt
      quantum quantumRegime classicalRegime :=
  effective.1

theorem effective_classicality_refutes_exact_replacement
    {QuantumDescription : Type uQuantumDescription}
    {ClassicalDescription : Type uClassicalDescription}
    {QuantumRegime : Type uQuantumRegime}
    {ClassicalRegime : Type uClassicalRegime}
    (context :
      ClassicalRecoveryExactnessContext
        QuantumDescription ClassicalDescription QuantumRegime ClassicalRegime)
    (quantum : QuantumDescription) (quantumRegime : QuantumRegime)
    (classicalRegime : ClassicalRegime)
    (effective :
      context.EffectiveButNotExactAt
        quantum quantumRegime classicalRegime) :
    ¬context.exactClassicalReplacementAt
      quantum (context.classicalDescriptionOf quantum)
        quantumRegime classicalRegime :=
  effective.2

/-!
## Prediction-grounded classical recovery

ApproximationContext already gives a nonvacuous, regime- and sector-scoped
prediction match. The context below does not relabel every approximation as
classical. It records which description is being interpreted as quantum,
which distinct description is being interpreted as classical, and the
paper-local physical behavior that makes the latter interpretation meaningful.
The interpretation bridge remains an external proposition rather than a proof
field stored in the data.
-/

/--
A controlled prediction match together with the physical vocabulary needed to
interpret the approximating description as classical. The same description
type is deliberate: many papers compare two descriptions of one system, while
the older ClassicalRecoveryContext still supports genuinely different quantum
and classical description types.
-/
structure PredictionGroundedClassicalRecoveryContext
    (Description : Type uDescription) (Regime : Type uRegime)
    (Observable : Type uObservable) (Value : Type uValue)
    (Accuracy : Type uAccuracy) where
  approximation :
    ApproximationContext Description Regime Observable Value Accuracy
  quantumDescription : Description
  classicalDescription : Description
  selectedSector : ObservableSector Observable
  selectedAccuracy : Accuracy
  classicalBehaviorAt : Description -> Regime -> Prop

def PredictionGroundedClassicalRecoveryContext.ControlledClassicalApproximationAt
    {Description : Type uDescription} {Regime : Type uRegime}
    {Observable : Type uObservable} {Value : Type uValue}
    {Accuracy : Type uAccuracy}
    (context :
      PredictionGroundedClassicalRecoveryContext
        Description Regime Observable Value Accuracy)
    (regime : Regime) : Prop :=
  context.quantumDescription ≠ context.classicalDescription ∧
    context.approximation.ControlledApproximation
      context.classicalDescription context.quantumDescription regime
        context.selectedSector context.selectedAccuracy

/--
The separate physical reading that turns a controlled prediction match into a
classical-behavior claim. A paper may establish the approximation while
withholding this bridge.
-/
def PredictionGroundedClassicalRecoveryContext.ClassicalInterpretationBridgeAt
    {Description : Type uDescription} {Regime : Type uRegime}
    {Observable : Type uObservable} {Value : Type uValue}
    {Accuracy : Type uAccuracy}
    (context :
      PredictionGroundedClassicalRecoveryContext
        Description Regime Observable Value Accuracy)
    (regime : Regime) : Prop :=
  context.ControlledClassicalApproximationAt regime ->
    context.classicalBehaviorAt context.classicalDescription regime

/--
Projection into the neutral recovery contract. Validity of the quantum
description, validity of the distinct classical approximation, the
nonvacuous prediction calculation, and the classical interpretation remain
separate pieces of the route.
-/
def PredictionGroundedClassicalRecoveryContext.toClassicalRecoveryContext
    {Description : Type uDescription} {Regime : Type uRegime}
    {Observable : Type uObservable} {Value : Type uValue}
    {Accuracy : Type uAccuracy}
    (context :
      PredictionGroundedClassicalRecoveryContext
        Description Regime Observable Value Accuracy) :
    ClassicalRecoveryContext Description Description Regime Regime where
  classicalDescriptionOf := fun _ => context.classicalDescription
  quantumDescriptionValidAt := fun description regime =>
    description = context.quantumDescription ∧
      context.approximation.validity.validAt description regime
  controlConditionAt := fun description quantumRegime classicalRegime =>
    description = context.quantumDescription ∧
      quantumRegime = classicalRegime ∧
        context.quantumDescription ≠ context.classicalDescription ∧
          context.approximation.validity.validAt
            context.classicalDescription classicalRegime
  recoveryCalculationAt :=
    fun quantum classical quantumRegime classicalRegime =>
      quantum = context.quantumDescription ∧
        classical = context.classicalDescription ∧
          quantumRegime = classicalRegime ∧
            context.ControlledClassicalApproximationAt classicalRegime
  classicalBehaviorAt := context.classicalBehaviorAt

theorem controlled_approximation_and_classical_interpretation_establish_recovery
    {Description : Type uDescription} {Regime : Type uRegime}
    {Observable : Type uObservable} {Value : Type uValue}
    {Accuracy : Type uAccuracy}
    (context :
      PredictionGroundedClassicalRecoveryContext
        Description Regime Observable Value Accuracy)
    (regime : Regime)
    (controlled : context.ControlledClassicalApproximationAt regime)
    (interpretation : context.ClassicalInterpretationBridgeAt regime) :
    context.toClassicalRecoveryContext.EstablishedAt
      context.quantumDescription regime regime := by
  apply applicable_route_establishes_controlled_classical_recovery
  refine ⟨?_, ?_, ?_⟩
  · exact
      ⟨⟨rfl, controlled.2.2.1⟩,
        rfl, rfl, controlled.1, controlled.2.1⟩
  · exact ⟨rfl, rfl, rfl, controlled⟩
  · intro _setup _calculation
    exact interpretation controlled

theorem prediction_grounded_recovery_exposes_distinct_descriptions_and_approximation
    {Description : Type uDescription} {Regime : Type uRegime}
    {Observable : Type uObservable} {Value : Type uValue}
    {Accuracy : Type uAccuracy}
    (context :
      PredictionGroundedClassicalRecoveryContext
        Description Regime Observable Value Accuracy)
    (regime : Regime)
    (established :
      context.toClassicalRecoveryContext.EstablishedAt
        context.quantumDescription regime regime) :
    context.ControlledClassicalApproximationAt regime := by
  rcases established.1.2.1 with
    ⟨_quantum, _classical, _sameRegime, controlled⟩
  exact controlled

theorem prediction_grounded_recovery_exposes_classical_behavior
    {Description : Type uDescription} {Regime : Type uRegime}
    {Observable : Type uObservable} {Value : Type uValue}
    {Accuracy : Type uAccuracy}
    (context :
      PredictionGroundedClassicalRecoveryContext
        Description Regime Observable Value Accuracy)
    (regime : Regime)
    (established :
      context.toClassicalRecoveryContext.EstablishedAt
        context.quantumDescription regime regime) :
    context.classicalBehaviorAt context.classicalDescription regime :=
  established.2

namespace Countermodels

inductive TestQuantumDescription where
  | selected
  | control
deriving DecidableEq

inductive TestClassicalDescription where
  | selected
  | control
deriving DecidableEq

inductive TestQuantumRegime where
  | selected
  | excluded
  | control
deriving DecidableEq

inductive TestClassicalRegime where
  | selected
  | excluded
  | control
deriving DecidableEq

def testClassicalDescription :
    TestQuantumDescription -> TestClassicalDescription
  | .selected => .selected
  | .control => .control

def calculationWithoutRecoveryBridge :
    ClassicalRecoveryContext TestQuantumDescription TestClassicalDescription
      TestQuantumRegime TestClassicalRegime where
  classicalDescriptionOf := testClassicalDescription
  quantumDescriptionValidAt
    | .selected, .selected => True
    | .control, .control => True
    | _, _ => False
  controlConditionAt
    | .selected, .selected, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False
  recoveryCalculationAt
    | .selected, .selected, .selected, .selected => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False
  classicalBehaviorAt
    | .control, .control => True
    | _, _ => False

theorem calculation_and_control_do_not_supply_classical_recovery_bridge :
    calculationWithoutRecoveryBridge.SetupAt
        .selected .selected .selected ∧
      calculationWithoutRecoveryBridge.recoveryCalculationAt
        .selected .selected .selected .selected ∧
      ¬calculationWithoutRecoveryBridge.RecoveryBridgeAt
        .selected .selected .selected := by
  constructor
  · exact ⟨trivial, trivial⟩
  constructor
  · exact trivial
  · intro bridge
    have recovered :=
      bridge ⟨trivial, trivial⟩ trivial
    exact recovered

def selectedRegimeRecovery :
    ClassicalRecoveryContext TestQuantumDescription TestClassicalDescription
      TestQuantumRegime TestClassicalRegime where
  classicalDescriptionOf := testClassicalDescription
  quantumDescriptionValidAt
    | .selected, .selected => True
    | .control, .control => True
    | _, _ => False
  controlConditionAt
    | .selected, .selected, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False
  recoveryCalculationAt
    | .selected, .selected, .selected, .selected => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False
  classicalBehaviorAt
    | .selected, .selected => True
    | .control, .control => True
    | _, _ => False

theorem selected_regime_recovery_is_established :
    selectedRegimeRecovery.EstablishedAt
      .selected .selected .selected := by
  apply applicable_route_establishes_controlled_classical_recovery
  exact
    ⟨⟨trivial, trivial⟩,
      trivial,
      by intro _setup _calculation; trivial⟩

theorem classical_recovery_in_one_regime_does_not_imply_global_recovery :
    selectedRegimeRecovery.EstablishedAt
        .selected .selected .selected ∧
      ¬selectedRegimeRecovery.EstablishedAt
        .selected .selected .excluded := by
  refine ⟨selected_regime_recovery_is_established, ?_⟩
  intro established
  exact established.1.1.2

def controlledAndExact :
    ClassicalRecoveryExactnessContext TestQuantumDescription
      TestClassicalDescription TestQuantumRegime TestClassicalRegime where
  toClassicalRecoveryContext :=
    selectedRegimeRecovery
  exactClassicalReplacementAt
    | .selected, .selected, .selected, .selected => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False

theorem controlled_recovery_does_not_refute_exact_replacement :
    controlledAndExact.toClassicalRecoveryContext.EstablishedAt
        .selected .selected .selected ∧
      controlledAndExact.exactClassicalReplacementAt
          .selected .selected .selected .selected ∧
        ¬controlledAndExact.EffectiveButNotExactAt
          .selected .selected .selected := by
  refine ⟨?_, trivial, ?_⟩
  · exact selected_regime_recovery_is_established
  · intro effective
    exact effective.2 trivial

def nonexactWithoutRecovery :
    ClassicalRecoveryExactnessContext TestQuantumDescription
      TestClassicalDescription TestQuantumRegime TestClassicalRegime where
  toClassicalRecoveryContext :=
    { classicalDescriptionOf := testClassicalDescription
      quantumDescriptionValidAt
        | .control, .control => True
        | _, _ => False
      controlConditionAt
        | .selected, .selected, .selected => True
        | .control, .control, .control => True
        | _, _, _ => False
      recoveryCalculationAt
        | .selected, .selected, .selected, .selected => True
        | .control, .control, .control, .control => True
        | _, _, _, _ => False
      classicalBehaviorAt
        | .selected, .selected => True
        | .control, .control => True
        | _, _ => False }
  exactClassicalReplacementAt
    | .control, .control, .control, .control => True
    | _, _, _, _ => False

theorem failed_exact_replacement_does_not_establish_classical_recovery :
    (¬nonexactWithoutRecovery.exactClassicalReplacementAt
        .selected .selected .selected .selected) ∧
      ¬nonexactWithoutRecovery.EffectiveButNotExactAt
        .selected .selected .selected := by
  constructor
  · exact id
  · intro effective
    exact effective.1.1.1.1

def selectedEffectiveRecovery :
    ClassicalRecoveryExactnessContext TestQuantumDescription
      TestClassicalDescription TestQuantumRegime TestClassicalRegime where
  toClassicalRecoveryContext := selectedRegimeRecovery
  exactClassicalReplacementAt
    | .selected, .selected, .excluded, .excluded => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False

theorem effective_classicality_in_one_regime_does_not_imply_global_effective_classicality :
    selectedEffectiveRecovery.EffectiveButNotExactAt
        .selected .selected .selected ∧
      ¬selectedEffectiveRecovery.EffectiveButNotExactAt
        .selected .selected .excluded := by
  constructor
  · refine ⟨selected_regime_recovery_is_established, ?_⟩
    exact id
  · intro effective
    exact effective.1.1.1.2

theorem classical_recovery_distinguishes_descriptions_regimes_exactness_and_controls :
    calculationWithoutRecoveryBridge.quantumDescriptionValidAt
        .selected .selected ∧
      ¬calculationWithoutRecoveryBridge.quantumDescriptionValidAt
          .selected .control ∧
        ¬calculationWithoutRecoveryBridge.classicalBehaviorAt
            .selected .selected ∧
          calculationWithoutRecoveryBridge.classicalBehaviorAt
              .control .control ∧
            selectedRegimeRecovery.EstablishedAt
                .control .control .control ∧
              controlledAndExact.exactClassicalReplacementAt
                  .control .control .control .control ∧
                nonexactWithoutRecovery.toClassicalRecoveryContext.EstablishedAt
                    .control .control .control ∧
                  selectedEffectiveRecovery.EffectiveButNotExactAt
                    .selected .selected .selected := by
  simp [calculationWithoutRecoveryBridge, selectedRegimeRecovery,
    controlledAndExact, nonexactWithoutRecovery, selectedEffectiveRecovery,
    testClassicalDescription, ClassicalRecoveryContext.EstablishedAt,
    ClassicalRecoveryContext.RouteApplicableAt,
    ClassicalRecoveryContext.SetupAt, ClassicalRecoveryContext.RecoveryBridgeAt,
    ClassicalRecoveryExactnessContext.EffectiveButNotExactAt]

inductive PredictionDescription where
  | quantum
  | classical
  | control
deriving DecidableEq

inductive PredictionRegime where
  | selected
  | control
deriving DecidableEq

inductive PredictionObservable where
  | retained
  | omitted
  | control
deriving DecidableEq

inductive PredictionValue where
  | matched
  | mismatched
  | control
deriving DecidableEq

inductive PredictionAccuracy where
  | exact
  | control
deriving DecidableEq

/--
A genuine nonvacuous prediction match between distinct descriptions whose
approximating description has not been given a classical physical reading.
-/
def matchedPredictionWithoutClassicalInterpretation :
    PredictionGroundedClassicalRecoveryContext
      PredictionDescription PredictionRegime PredictionObservable
        PredictionValue PredictionAccuracy where
  approximation :=
    { predictions :=
        { observableIn
            | .retained, .selected => True
            | .control, .control => True
            | _, _ => False
          predicts
            | .quantum, .retained, .matched => True
            | .classical, .retained, .matched => True
            | .control, .control, .control => True
            | _, _, _ => False }
      validity :=
        { validAt
            | .quantum, .selected => True
            | .classical, .selected => True
            | .control, .control => True
            | _, _ => False }
      agreesWithin
        | .exact, left, right => left = right
        | .control, .control, .control => True
        | _, _, _ => False }
  quantumDescription := .quantum
  classicalDescription := .classical
  selectedSector := fun observable => observable = .retained
  selectedAccuracy := .exact
  classicalBehaviorAt
    | .control, .control => True
    | _, _ => False

theorem matched_prediction_without_classical_interpretation_is_controlled :
    matchedPredictionWithoutClassicalInterpretation
      |>.ControlledClassicalApproximationAt .selected := by
  refine ⟨by decide, ?_⟩
  refine ⟨trivial, trivial, ?_, ?_⟩
  · exact ⟨.retained, .matched, rfl, trivial, trivial⟩
  · intro observable selected observableIn targetValue targetPrediction
    cases observable <;> cases targetValue <;>
      simp [matchedPredictionWithoutClassicalInterpretation] at selected observableIn targetPrediction
    exact ⟨.matched, trivial, rfl⟩

theorem controlled_prediction_match_does_not_by_itself_establish_classical_recovery :
    (matchedPredictionWithoutClassicalInterpretation
        |>.ControlledClassicalApproximationAt .selected) ∧
      ¬(matchedPredictionWithoutClassicalInterpretation
          |>.ClassicalInterpretationBridgeAt .selected) ∧
        ¬(matchedPredictionWithoutClassicalInterpretation
          |>.toClassicalRecoveryContext.EstablishedAt
            .quantum .selected .selected) := by
  refine
    ⟨matched_prediction_without_classical_interpretation_is_controlled,
      ?_, ?_⟩
  · intro bridge
    have behavior :=
      bridge matched_prediction_without_classical_interpretation_is_controlled
    simp [matchedPredictionWithoutClassicalInterpretation] at behavior
  · intro established
    simpa [matchedPredictionWithoutClassicalInterpretation] using established.2

def interpretedMatchedPrediction :
    PredictionGroundedClassicalRecoveryContext
      PredictionDescription PredictionRegime PredictionObservable
        PredictionValue PredictionAccuracy where
  approximation := matchedPredictionWithoutClassicalInterpretation.approximation
  quantumDescription := .quantum
  classicalDescription := .classical
  selectedSector := fun observable => observable = .retained
  selectedAccuracy := .exact
  classicalBehaviorAt
    | .classical, .selected => True
    | .control, .control => True
    | _, _ => False

theorem interpreted_prediction_match_is_controlled :
    interpretedMatchedPrediction.ControlledClassicalApproximationAt
      .selected := by
  refine ⟨by decide, ?_⟩
  simpa [interpretedMatchedPrediction] using
    matched_prediction_without_classical_interpretation_is_controlled.2

theorem interpreted_prediction_match_has_classical_bridge :
    interpretedMatchedPrediction.ClassicalInterpretationBridgeAt
      .selected := by
  intro _controlled
  trivial

theorem interpreted_prediction_match_establishes_classical_recovery :
    interpretedMatchedPrediction.toClassicalRecoveryContext.EstablishedAt
      .quantum .selected .selected :=
  controlled_approximation_and_classical_interpretation_establish_recovery
    interpretedMatchedPrediction .selected
      interpreted_prediction_match_is_controlled
        interpreted_prediction_match_has_classical_bridge

theorem prediction_grounding_roles_distinguish_descriptions_regimes_observables_values_and_behavior :
    matchedPredictionWithoutClassicalInterpretation.quantumDescription =
        .quantum ∧
      matchedPredictionWithoutClassicalInterpretation.classicalDescription =
          .classical ∧
        matchedPredictionWithoutClassicalInterpretation.approximation.predictions.observableIn
            .retained .selected ∧
          ¬matchedPredictionWithoutClassicalInterpretation.approximation.predictions.observableIn
              .omitted .selected ∧
            matchedPredictionWithoutClassicalInterpretation.approximation.predictions.predicts
                .quantum .retained .matched ∧
              matchedPredictionWithoutClassicalInterpretation.approximation.predictions.predicts
                  .classical .retained .matched ∧
                ¬matchedPredictionWithoutClassicalInterpretation.approximation.predictions.predicts
                    .classical .retained .mismatched ∧
                  ¬matchedPredictionWithoutClassicalInterpretation.classicalBehaviorAt
                      .classical .selected ∧
                    interpretedMatchedPrediction.classicalBehaviorAt
                      .classical .selected := by
  simp [matchedPredictionWithoutClassicalInterpretation,
    interpretedMatchedPrediction]

end Countermodels

end PhysicsLogic.Paradigm.ClassicalQuantum
