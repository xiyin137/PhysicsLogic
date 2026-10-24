import PhysicsLogic.Philosophy.Representation

/-!
# Regime Validity and Controlled Approximation

Validity is indexed by a regime.  Approximation additionally requires a
selected observable sector containing an actual target prediction, an
accuracy notion, and predictive agreement in the declared direction.  The
target-prediction witness prevents an empty sector or a predictionless target
from making approximation control vacuous.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.ScaleAndRegime

open PhysicsLogic.Philosophy.Representation

universe u v w x y z uOutputAccuracy

universe uCase

/--
The actual sufficient premises of one argument, separate from its conclusion.
`Sound` is an explicit logical obligation, not a proof field. A false premise
is not the same thing as an unavailable proof, and neither relation represents
the empirical validity of an underlying physical theory.
-/
structure ScopedArgumentContext (Case : Type uCase) where
  premisesHold : Case -> Prop
  conclusionHolds : Case -> Prop

namespace ScopedArgumentContext

variable {Case : Type uCase}

def Sound (argument : ScopedArgumentContext Case) : Prop :=
  forall situation, argument.premisesHold situation -> argument.conclusionHolds situation

/--
Both alternatives have witnesses satisfying the retained constraints. This is
stronger than failure of an argument's premises. It is relative to this case
space and these constraints, not a claim of complete physical realizability.
-/
def InconclusiveOn (argument : ScopedArgumentContext Case) (retained : Case -> Prop) : Prop :=
  (exists situation, retained situation /\ argument.conclusionHolds situation) /\
    (exists situation, retained situation /\ Not (argument.conclusionHolds situation))

theorem sound_argument_establishes_its_conclusion
    (argument : ScopedArgumentContext Case) (sound : argument.Sound)
    (situation : Case) (premises : argument.premisesHold situation) :
    argument.conclusionHolds situation :=
  sound situation premises

theorem conclusion_failure_excludes_sound_premises
    (argument : ScopedArgumentContext Case) (sound : argument.Sound)
    (situation : Case) (failure : Not (argument.conclusionHolds situation)) :
    Not (argument.premisesHold situation) := by
  intro premises
  exact failure (sound situation premises)

theorem inconclusive_constraints_entail_neither_alternative
    (argument : ScopedArgumentContext Case) (retained : Case -> Prop)
    (inconclusive : argument.InconclusiveOn retained) :
    Not (forall situation, retained situation -> argument.conclusionHolds situation) /\
      Not (forall situation, retained situation -> Not (argument.conclusionHolds situation)) := by
  obtain ⟨⟨positive, positiveRetained, holds⟩, ⟨negative, negativeRetained, fails⟩⟩ := inconclusive
  exact ⟨fun allHold => fails (allHold negative negativeRetained),
    fun allFail => allFail positive positiveRetained holds⟩

theorem inconclusive_constraints_have_distinct_realizations
    (argument : ScopedArgumentContext Case) (retained : Case -> Prop)
    (inconclusive : argument.InconclusiveOn retained) :
    exists positive negative, Not (positive = negative) /\ retained positive /\ retained negative := by
  obtain ⟨⟨positive, positiveRetained, holds⟩, ⟨negative, negativeRetained, fails⟩⟩ := inconclusive
  refine ⟨positive, negative, ?_, positiveRetained, negativeRetained⟩
  intro same
  subst negative
  exact fails holds

theorem inconclusive_constraints_exhibit_a_case_outside_sound_scope
    (argument : ScopedArgumentContext Case) (sound : argument.Sound)
    (retained : Case -> Prop) (inconclusive : argument.InconclusiveOn retained) :
    exists situation, retained situation /\ Not (argument.premisesHold situation) := by
  obtain ⟨situation, retainedHere, fails⟩ := inconclusive.2
  exact ⟨situation, retainedHere,
    argument.conclusion_failure_excludes_sound_premises sound situation fails⟩

end ScopedArgumentContext

structure ValidityContext
    (Description : Type u) (Regime : Type v) where
  validAt : Description → Regime → Prop

def ValidityContext.GloballyValid
    {Description : Type u} {Regime : Type v}
    (context : ValidityContext Description Regime)
    (description : Description) : Prop :=
  ∀ regime, context.validAt description regime

def ValidityContext.RegimeRestricted
    {Description : Type u} {Regime : Type v}
    (context : ValidityContext Description Regime)
    (description : Description) : Prop :=
  ∃ validRegime invalidRegime,
    context.validAt description validRegime ∧
      ¬context.validAt description invalidRegime

theorem global_validity_excludes_regime_restriction
    {Description : Type u} {Regime : Type v}
    (context : ValidityContext Description Regime)
    (description : Description)
    (global : context.GloballyValid description) :
    ¬context.RegimeRestricted description := by
  intro restricted
  obtain ⟨validRegime, invalidRegime, valid, invalid⟩ := restricted
  exact invalid (global invalidRegime)

structure ApproximationContext
    (Description : Type u) (Regime : Type v)
    (Observable : Type w) (Value : Type x) (Accuracy : Type y) where
  predictions : PredictionContext Description Regime Observable Value
  validity : ValidityContext Description Regime
  agreesWithin : Accuracy → Value → Value → Prop

/-- The target's activity is the shared prediction-sector condition, not a
second approximation-specific notion of having a prediction. -/
def ApproximationContext.ActiveTargetSectorAt
    {Description : Type u} {Regime : Type v}
    {Observable : Type w} {Value : Type x} {Accuracy : Type y}
    (context :
      ApproximationContext Description Regime Observable Value Accuracy)
    (target : Description) (regime : Regime)
    (sector : ObservableSector Observable) : Prop :=
  context.predictions.ActivePredictionSectorAt target regime sector

def ApproximationContext.ControlledApproximation
    {Description : Type u} {Regime : Type v}
    {Observable : Type w} {Value : Type x} {Accuracy : Type y}
    (context :
      ApproximationContext Description Regime Observable Value Accuracy)
    (approximate target : Description) (regime : Regime)
    (sector : ObservableSector Observable) (accuracy : Accuracy) : Prop :=
  context.validity.validAt approximate regime ∧
    context.validity.validAt target regime ∧
      context.ActiveTargetSectorAt target regime sector ∧
        context.predictions.Approximates context.agreesWithin
          approximate target regime sector accuracy

/-- Exact quantifier scope, including one actual target and a match for every
target prediction. For multivalued predictions this is directed coverage,
not a bound on every pair of approximate and target values. -/
theorem controlled_approximation_iff_explicit_prediction_matches
    {Description : Type u} {Regime : Type v}
    {Observable : Type w} {Value : Type x} {Accuracy : Type y}
    (context : ApproximationContext Description Regime Observable Value Accuracy)
    (approximate target : Description) (regime : Regime)
    (sector : ObservableSector Observable) (accuracy : Accuracy) :
    context.ControlledApproximation approximate target regime sector accuracy ↔
      context.validity.validAt approximate regime ∧
        context.validity.validAt target regime ∧
          (∃ observable targetValue, sector observable ∧
            context.predictions.observableIn observable regime ∧
              context.predictions.predicts target observable targetValue) ∧
          ∀ observable, sector observable →
            context.predictions.observableIn observable regime →
            ∀ targetValue, context.predictions.predicts target observable targetValue →
              ∃ approximateValue,
                context.predictions.predicts approximate observable approximateValue ∧
                  context.agreesWithin accuracy approximateValue targetValue :=
  Iff.rfl

theorem controlled_approximation_exposes_regime_and_accuracy
    {Description : Type u} {Regime : Type v}
    {Observable : Type w} {Value : Type x} {Accuracy : Type y}
    (context :
      ApproximationContext Description Regime Observable Value Accuracy)
    (approximate target : Description) (regime : Regime)
    (sector : ObservableSector Observable) (accuracy : Accuracy)
    (controlled :
      context.ControlledApproximation
        approximate target regime sector accuracy) :
    context.validity.validAt approximate regime ∧
      context.validity.validAt target regime ∧
        context.ActiveTargetSectorAt target regime sector ∧
          context.predictions.Approximates context.agreesWithin
            approximate target regime sector accuracy :=
  controlled

theorem controlled_approximation_contains_matched_prediction
    {Description : Type u} {Regime : Type v}
    {Observable : Type w} {Value : Type x} {Accuracy : Type y}
    (context :
      ApproximationContext Description Regime Observable Value Accuracy)
    (approximate target : Description) (regime : Regime)
    (sector : ObservableSector Observable) (accuracy : Accuracy)
    (controlled :
      context.ControlledApproximation
        approximate target regime sector accuracy) :
    ∃ observable targetValue approximateValue,
      sector observable ∧
        context.predictions.observableIn observable regime ∧
          context.predictions.predicts target observable targetValue ∧
            context.predictions.predicts
                approximate observable approximateValue ∧
              context.agreesWithin
                accuracy approximateValue targetValue := by
  obtain ⟨observable, targetValue, inSector, observableIn, targetPrediction⟩ :=
    controlled.2.2.1
  obtain ⟨approximateValue, approximatePrediction, agreement⟩ :=
    controlled.2.2.2 observable inSector observableIn
      targetValue targetPrediction
  exact
    ⟨observable, targetValue, approximateValue, inSector, observableIn,
      targetPrediction, approximatePrediction, agreement⟩

/-- Reexpressing a prediction does not extend its regime of validity. -/
def ApproximationContext.mapValues
    {Description : Type u} {Regime : Type v}
    {Observable : Type w} {Value : Type x} {Accuracy : Type y}
    {Output : Type z} {OutputAccuracy : Type uOutputAccuracy}
    (context : ApproximationContext Description Regime Observable Value Accuracy)
    (readout : Observable → Value → Output)
    (outputAgreesWithin : OutputAccuracy → Output → Output → Prop) :
    ApproximationContext Description Regime Observable Output OutputAccuracy where
  predictions := context.predictions.mapValues readout
  validity := context.validity
  agreesWithin := outputAgreesWithin

theorem controlled_approximations_compose_with_an_explicit_accuracy_rule
    {Description : Type u} {Regime : Type v}
    {Observable : Type w} {Value : Type x} {Accuracy : Type y}
    (context : ApproximationContext Description Regime Observable Value Accuracy)
    (approximate intermediate target : Description) (regime : Regime)
    (sector : ObservableSector Observable) (first second combined : Accuracy)
    (firstApproximation : context.ControlledApproximation
      approximate intermediate regime sector first)
    (secondApproximation : context.ControlledApproximation
      intermediate target regime sector second)
    (composeAccuracy : ∀ left middle right,
      context.agreesWithin first left middle → context.agreesWithin second middle right →
        context.agreesWithin combined left right) :
    context.ControlledApproximation approximate target regime sector combined := by
  refine ⟨firstApproximation.1, secondApproximation.2.1,
    secondApproximation.2.2.1, ?_⟩
  exact directed_approximations_compose_with_an_explicit_accuracy_rule
    context.predictions context.agreesWithin _ _ _ _ _ _ _ _
      firstApproximation.2.2.2 secondApproximation.2.2.2 composeAccuracy

theorem controlled_approximation_restricts_to_an_active_sector
    {Description : Type u} {Regime : Type v}
    {Observable : Type w} {Value : Type x} {Accuracy : Type y}
    (context : ApproximationContext Description Regime Observable Value Accuracy)
    (approximate target : Description) (regime : Regime)
    (sector restricted : ObservableSector Observable) (accuracy : Accuracy)
    (controlled : context.ControlledApproximation approximate target regime sector accuracy)
    (included : ∀ observable, restricted observable → sector observable)
    (active : context.ActiveTargetSectorAt target regime restricted) :
    context.ControlledApproximation approximate target regime restricted accuracy := by
  refine ⟨controlled.1, controlled.2.1, active, ?_⟩
  intro observable selected applicable value predicted
  exact controlled.2.2.2 observable (included observable selected) applicable value predicted

theorem controlled_approximation_transfers_through_a_stable_readout
    {Description : Type u} {Regime : Type v}
    {Observable : Type w} {Value : Type x} {Accuracy : Type y}
    {Output : Type z} {OutputAccuracy : Type uOutputAccuracy}
    (context : ApproximationContext Description Regime Observable Value Accuracy)
    (readout : Observable → Value → Output)
    (outputAgreesWithin : OutputAccuracy → Output → Output → Prop)
    (approximate target : Description) (regime : Regime)
    (sector : ObservableSector Observable) (accuracy : Accuracy)
    (outputAccuracy : OutputAccuracy)
    (controlled : context.ControlledApproximation approximate target regime sector accuracy)
    (stable : ∀ observable, sector observable →
      context.predictions.observableIn observable regime →
      ∀ left right, context.agreesWithin accuracy left right →
        outputAgreesWithin outputAccuracy (readout observable left) (readout observable right)) :
    (context.mapValues readout outputAgreesWithin).ControlledApproximation
      approximate target regime sector outputAccuracy := by
  refine ⟨controlled.1, controlled.2.1, ?_, ?_⟩
  · exact (active_prediction_sector_iff_value_readout
      context.predictions readout target regime sector).mp controlled.2.2.1
  · exact directed_approximation_transfers_through_a_stable_readout
      context.predictions readout context.agreesWithin outputAgreesWithin _ _ _ _ _ _
        controlled.2.2.2 stable

namespace Countermodels

inductive Regime where
  | controlled
  | extrapolated
  | control
deriving DecidableEq

inductive ApproximationDescription where
  | approximate
  | target
  | control
deriving DecidableEq

inductive Observable where
  | measured
  | control
deriving DecidableEq

inductive Value where
  | approximate
  | target
  | control
deriving DecidableEq

inductive Accuracy where
  | strict
  | loose
  | control
deriving DecidableEq

def restrictedValidity :
    ValidityContext ApproximationDescription Regime where
  validAt
    | .approximate, .controlled => True
    | .target, .controlled => True
    | .control, .control => True
    | _, _ => False

theorem formal_description_is_regime_restricted :
    restrictedValidity.RegimeRestricted .approximate := by
  exact ⟨.controlled, .extrapolated, trivial, id⟩

theorem validity_in_one_regime_does_not_imply_global_validity :
    restrictedValidity.validAt .approximate .controlled ∧
      ¬restrictedValidity.GloballyValid .approximate := by
  constructor
  · trivial
  · intro global
    have invalid := global .extrapolated
    exact invalid

def validButInaccurate :
    ApproximationContext
      ApproximationDescription Regime Observable Value Accuracy where
  predictions :=
    { observableIn
        | .measured, .controlled => True
        | .control, .control => True
        | _, _ => False
      predicts
        | .approximate, .measured, .approximate => True
        | .target, .measured, .target => True
        | .control, .control, .control => True
        | _, _, _ => False }
  validity := restrictedValidity
  agreesWithin
    | .strict, observedValue, referenceValue =>
      observedValue = referenceValue
    | .loose, .approximate, .target => True
    | .loose, observedValue, referenceValue =>
      observedValue = referenceValue
    | .control, .control, .control => True
    | _, _, _ => False

theorem approximation_roles_distinguish_regimes_observables_and_accuracy :
    validButInaccurate.validity.validAt .approximate .controlled ∧
      validButInaccurate.validity.validAt .target .controlled ∧
      ¬validButInaccurate.validity.validAt .approximate .extrapolated ∧
      validButInaccurate.validity.validAt .control .control ∧
      validButInaccurate.predictions.observableIn
        .measured .controlled ∧
      ¬validButInaccurate.predictions.observableIn
        .measured .control ∧
      validButInaccurate.predictions.predicts
        .approximate .measured .approximate ∧
      validButInaccurate.predictions.predicts
        .target .measured .target ∧
      validButInaccurate.predictions.predicts
        .control .control .control ∧
      ¬validButInaccurate.agreesWithin .strict .approximate .target ∧
      validButInaccurate.agreesWithin .loose .approximate .target ∧
      validButInaccurate.agreesWithin .control .control .control := by
  simp [validButInaccurate, restrictedValidity]

theorem loose_accuracy_realizes_a_controlled_physical_approximation :
    validButInaccurate.ControlledApproximation
      .approximate .target .controlled
        (fun observable => observable = .measured) .loose := by
  refine ⟨trivial, trivial, ⟨.measured, .target, rfl, trivial, trivial⟩,
    ?_⟩
  intro observable selected observableIn targetValue predicted
  cases observable <;> cases targetValue <;>
    simp [validButInaccurate] at selected observableIn predicted
  exact ⟨.approximate, trivial, trivial⟩

theorem joint_validity_does_not_imply_controlled_approximation :
    validButInaccurate.validity.validAt .approximate .controlled ∧
      validButInaccurate.validity.validAt .target .controlled ∧
      ¬validButInaccurate.ControlledApproximation
        .approximate .target .controlled
          (fun observable => observable = .measured) .strict := by
  refine ⟨trivial, trivial, ?_⟩
  intro controlled
  obtain ⟨approximateValue, approximatePrediction, agreement⟩ :=
    controlled.2.2.2 .measured rfl trivial .target trivial
  cases approximateValue <;>
    simp [validButInaccurate] at approximatePrediction agreement

theorem empty_sector_makes_prediction_agreement_vacuous :
    validButInaccurate.validity.validAt .approximate .controlled ∧
      validButInaccurate.validity.validAt .target .controlled ∧
        validButInaccurate.predictions.Approximates
            validButInaccurate.agreesWithin
              .approximate .target .controlled (fun _ => False) .strict ∧
          ¬validButInaccurate.ControlledApproximation
            .approximate .target .controlled (fun _ => False) .strict := by
  refine ⟨trivial, trivial, ?_, ?_⟩
  · intro _observable inSector
    exact False.elim inSector
  · intro controlled
    obtain ⟨_observable, _value, inSector, _observableIn, _prediction⟩ :=
      controlled.2.2.1
    exact inSector

def predictionlessTarget :
    ApproximationContext
      ApproximationDescription Regime Observable Value Accuracy where
  predictions :=
    { observableIn
        | .measured, .controlled => True
        | .control, .control => True
        | _, _ => False
      predicts
        | .approximate, .measured, .approximate => True
        | .control, .control, .control => True
        | _, _, _ => False }
  validity := restrictedValidity
  agreesWithin := validButInaccurate.agreesWithin

theorem predictionless_selected_target_retains_control_prediction :
    predictionlessTarget.predictions.observableIn
        .measured .controlled ∧
      predictionlessTarget.predictions.predicts
        .approximate .measured .approximate ∧
      ¬predictionlessTarget.predictions.predicts
        .target .measured .target ∧
      predictionlessTarget.predictions.observableIn
        .control .control ∧
      predictionlessTarget.predictions.predicts
        .control .control .control ∧
      predictionlessTarget.validity.validAt .control .control := by
  simp [predictionlessTarget, restrictedValidity]

theorem predictionless_target_makes_directional_agreement_vacuous :
    predictionlessTarget.predictions.Approximates
        predictionlessTarget.agreesWithin
          .approximate .target .controlled
            (fun observable => observable = .measured) .strict ∧
      ¬predictionlessTarget.ControlledApproximation
        .approximate .target .controlled
          (fun observable => observable = .measured) .strict := by
  constructor
  · intro _observable _inSector _observableIn _targetValue targetPrediction
    cases _targetValue <;>
      simp [predictionlessTarget] at targetPrediction
  · intro controlled
    obtain ⟨_observable, _value, _inSector, _observableIn, prediction⟩ :=
      controlled.2.2.1
    cases _observable <;> cases _value <;>
      simp [predictionlessTarget] at prediction

end Countermodels

end PhysicsLogic.Paradigm.ScaleAndRegime
