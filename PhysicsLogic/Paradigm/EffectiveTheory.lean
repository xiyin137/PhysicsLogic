import PhysicsLogic.Paradigm.ScaleAndRegime

/-!
# Effective Theories, Power Counting, and Expansion Control

A power counting relates terms to contribution orders in a regime. A
systematic effective expansion may resum a selected leading sector while
treating corrections perturbatively; systematic organization is therefore
not equivalent to uniform perturbativity.

Finite-order calculation, control of the omitted remainder, and empirical
adequacy are also distinct. The one-paper gradient-series convergence and
asymptotic semantics live in HohenbergKohn1964, not in this shared layer.
The contexts below keep those propositions separate and require an explicit
bridge before truncation control is transported to controlled predictive
agreement.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.EffectiveTheory

open PhysicsLogic.Philosophy.Representation
open PhysicsLogic.Paradigm.ScaleAndRegime

universe u v w x y z

structure PowerCountingContext
    (Term : Type u) (Order : Type v) (Regime : Type w) where
  contributesAt : Term → Regime → Order → Prop
  noLaterThan : Order → Order → Prop
  suppressedRelativeTo : Regime → Term → Term → Prop
  retainedThrough : Term → Order → Prop
  resummedAt : Term → Regime → Prop
  perturbativeAt : Term → Regime → Prop

/--
The order assignment is physically meaningful in a regime when a term at a
strictly later order is suppressed relative to one at an earlier order.
-/
def PowerCountingContext.SoundAt
    {Term : Type u} {Order : Type v} {Regime : Type w}
    (context : PowerCountingContext Term Order Regime)
    (regime : Regime) : Prop :=
  ∀ leading correction leadingOrder correctionOrder,
    context.contributesAt leading regime leadingOrder →
      context.contributesAt correction regime correctionOrder →
        context.noLaterThan leadingOrder correctionOrder →
          ¬context.noLaterThan correctionOrder leadingOrder →
            context.suppressedRelativeTo regime correction leading

/--
A selected pair of contributions occupies a strict order comparison in the
declared regime. This proposition records the applicability premises of the
universal soundness law without presupposing its suppression conclusion.
-/
def PowerCountingContext.StrictContributionComparisonAt
    {Term : Type u} {Order : Type v} {Regime : Type w}
    (context : PowerCountingContext Term Order Regime)
    (leading correction : Term)
    (leadingOrder correctionOrder : Order)
    (regime : Regime) : Prop :=
  context.contributesAt leading regime leadingOrder ∧
    context.contributesAt correction regime correctionOrder ∧
      context.noLaterThan leadingOrder correctionOrder ∧
        ¬context.noLaterThan correctionOrder leadingOrder

/-- The soundness law has at least one strict contribution comparison. -/
def PowerCountingContext.HasStrictContributionComparisonAt
    {Term : Type u} {Order : Type v} {Regime : Type w}
    (context : PowerCountingContext Term Order Regime)
    (regime : Regime) : Prop :=
  ∃ leading correction leadingOrder correctionOrder,
    context.StrictContributionComparisonAt
      leading correction leadingOrder correctionOrder regime

/--
Sound power counting with a concrete strict order comparison. The witness
prevents the universal suppression law from being satisfied on an empty or
comparison-free contribution scope.
-/
def PowerCountingContext.NonvacuousSoundAt
    {Term : Type u} {Order : Type v} {Regime : Type w}
    (context : PowerCountingContext Term Order Regime)
    (regime : Regime) : Prop :=
  context.SoundAt regime ∧
    context.HasStrictContributionComparisonAt regime

def PowerCountingContext.CompleteThrough
    {Term : Type u} {Order : Type v} {Regime : Type w}
    (context : PowerCountingContext Term Order Regime)
    (regime : Regime) (requestedOrder : Order) : Prop :=
  ∀ term contributionOrder,
    context.contributesAt term regime contributionOrder →
      context.noLaterThan contributionOrder requestedOrder →
        context.retainedThrough term requestedOrder

def PowerCountingContext.TreatmentsAreSeparatedAt
    {Term : Type u} {Order : Type v} {Regime : Type w}
    (context : PowerCountingContext Term Order Regime)
    (regime : Regime) (requestedOrder : Order) : Prop :=
  ∀ term,
    context.retainedThrough term requestedOrder →
      (context.resummedAt term regime ∨
        context.perturbativeAt term regime) ∧
      ¬(context.resummedAt term regime ∧
        context.perturbativeAt term regime)

def PowerCountingContext.HasResummedLeadingSector
    {Term : Type u} {Order : Type v} {Regime : Type w}
    (context : PowerCountingContext Term Order Regime)
    (regime : Regime) (leadingOrder : Order) : Prop :=
  ∃ term,
    context.contributesAt term regime leadingOrder ∧
      context.retainedThrough term leadingOrder ∧
        context.resummedAt term regime

def PowerCountingContext.UniformlyPerturbativeThrough
    {Term : Type u} {Order : Type v} {Regime : Type w}
    (context : PowerCountingContext Term Order Regime)
    (regime : Regime) (requestedOrder : Order) : Prop :=
  ∀ term,
    context.retainedThrough term requestedOrder →
      context.perturbativeAt term regime

theorem sound_power_counting_orders_physical_suppression
    {Term : Type u} {Order : Type v} {Regime : Type w}
    (context : PowerCountingContext Term Order Regime)
    (regime : Regime)
    (sound : context.SoundAt regime)
    (leading correction : Term)
    (leadingOrder correctionOrder : Order)
    (leadingContribution :
      context.contributesAt leading regime leadingOrder)
    (correctionContribution :
      context.contributesAt correction regime correctionOrder)
    (ordered : context.noLaterThan leadingOrder correctionOrder)
    (strict : ¬context.noLaterThan correctionOrder leadingOrder) :
    context.suppressedRelativeTo regime correction leading :=
  sound leading correction leadingOrder correctionOrder
    leadingContribution correctionContribution ordered strict

theorem soundness_and_strict_comparison_form_nonvacuous_power_counting
    {Term : Type u} {Order : Type v} {Regime : Type w}
    (context : PowerCountingContext Term Order Regime)
    (regime : Regime)
    (sound : context.SoundAt regime)
    (leading correction : Term)
    (leadingOrder correctionOrder : Order)
    (comparison :
      context.StrictContributionComparisonAt
        leading correction leadingOrder correctionOrder regime) :
    context.NonvacuousSoundAt regime :=
  ⟨sound,
    ⟨leading, correction, leadingOrder, correctionOrder, comparison⟩⟩

theorem nonvacuous_sound_power_counting_exhibits_suppressed_comparison
    {Term : Type u} {Order : Type v} {Regime : Type w}
    (context : PowerCountingContext Term Order Regime)
    (regime : Regime)
    (sound : context.NonvacuousSoundAt regime) :
    ∃ leading correction leadingOrder correctionOrder,
      context.StrictContributionComparisonAt
          leading correction leadingOrder correctionOrder regime ∧
        context.suppressedRelativeTo regime correction leading := by
  rcases sound.2 with
    ⟨leading, correction, leadingOrder, correctionOrder,
      leadingContribution, correctionContribution, ordered, strict⟩
  exact
    ⟨leading, correction, leadingOrder, correctionOrder,
      ⟨leadingContribution, correctionContribution, ordered, strict⟩,
      sound.1 leading correction leadingOrder correctionOrder
        leadingContribution correctionContribution ordered strict⟩

/-!
## Finite truncations and their epistemic status

The truncation type may be an order, a cutoff prescription, or a selected
paper-local truncation. The relations are indexed by regime because the same
finite expression can be controlled in one regime and uncontrolled in
another.
-/

structure TruncationAssessmentContext
    (Truncation : Type u) (Regime : Type v) where
  calculationCompleteAt : Truncation → Regime → Prop
  remainderControlledAt : Truncation → Regime → Prop
  empiricallyAdequateAt : Truncation → Regime → Prop

def TruncationAssessmentContext.ControlledAt
    {Truncation : Type u} {Regime : Type v}
    (context : TruncationAssessmentContext Truncation Regime)
    (truncation : Truncation) (regime : Regime) : Prop :=
  context.calculationCompleteAt truncation regime ∧
    context.remainderControlledAt truncation regime

def TruncationAssessmentContext.EmpiricallyAdequateButUncontrolledAt
    {Truncation : Type u} {Regime : Type v}
    (context : TruncationAssessmentContext Truncation Regime)
    (truncation : Truncation) (regime : Regime) : Prop :=
  context.calculationCompleteAt truncation regime ∧
    context.empiricallyAdequateAt truncation regime ∧
      ¬context.remainderControlledAt truncation regime

theorem empirically_adequate_but_uncontrolled_excludes_controlled_truncation
    {Truncation : Type u} {Regime : Type v}
    (context : TruncationAssessmentContext Truncation Regime)
    (truncation : Truncation) (regime : Regime)
    (status : context.EmpiricallyAdequateButUncontrolledAt truncation regime) :
    ¬context.ControlledAt truncation regime :=
  fun controlled => status.2.2 controlled.2

theorem controlled_truncation_exposes_calculation_and_remainder_control
    {Truncation : Type u} {Regime : Type v}
    (context : TruncationAssessmentContext Truncation Regime)
    (truncation : Truncation) (regime : Regime)
    (controlled : context.ControlledAt truncation regime) :
    context.calculationCompleteAt truncation regime ∧
      context.remainderControlledAt truncation regime :=
  controlled

/-!
An estimate on omitted terms does not by itself identify the descriptions,
observable sector, or accuracy relation to which the estimate applies. Those
semantics live in `ApproximationContext`; the bridge between the two remains
an explicit proposition rather than a proof field.
-/

structure PredictiveTruncationContext
    (Truncation : Type u) (Regime : Type v)
    (Description : Type w) (Observable : Type x)
    (Value : Type y) (Accuracy : Type z) where
  assessment : TruncationAssessmentContext Truncation Regime
  truncatedDescription : Truncation → Description
  targetDescription : Description
  approximation :
    ApproximationContext Description Regime Observable Value Accuracy

def PredictiveTruncationContext.TruncationAccuracyBridgeAt
    {Truncation : Type u} {Regime : Type v}
    {Description : Type w} {Observable : Type x}
    {Value : Type y} {Accuracy : Type z}
    (context :
      PredictiveTruncationContext
        Truncation Regime Description Observable Value Accuracy)
    (truncation : Truncation) (regime : Regime)
    (sector : ObservableSector Observable) (accuracy : Accuracy) : Prop :=
  context.assessment.ControlledAt truncation regime →
    context.approximation.ControlledApproximation
      (context.truncatedDescription truncation)
        context.targetDescription regime sector accuracy

/--
The uniform bridge is the stronger claim that the pointwise bridge holds for
every truncation, regime, accuracy notion, and sector containing an actual
target prediction. Most paper-local error estimates realize only
`TruncationAccuracyBridgeAt`.
-/
def PredictiveTruncationContext.TruncationAccuracyBridge
    {Truncation : Type u} {Regime : Type v}
    {Description : Type w} {Observable : Type x}
    {Value : Type y} {Accuracy : Type z}
    (context :
      PredictiveTruncationContext
        Truncation Regime Description Observable Value Accuracy) : Prop :=
  ∀ truncation regime sector accuracy,
    context.approximation.ActiveTargetSectorAt
        context.targetDescription regime sector →
      context.TruncationAccuracyBridgeAt
        truncation regime sector accuracy

theorem controlled_truncation_yields_controlled_prediction_at_through_bridge
    {Truncation : Type u} {Regime : Type v}
    {Description : Type w} {Observable : Type x}
    {Value : Type y} {Accuracy : Type z}
    (context :
      PredictiveTruncationContext
        Truncation Regime Description Observable Value Accuracy)
    (truncation : Truncation) (regime : Regime)
    (sector : ObservableSector Observable) (accuracy : Accuracy)
    (controlled : context.assessment.ControlledAt truncation regime)
    (bridge :
      context.TruncationAccuracyBridgeAt
        truncation regime sector accuracy) :
    context.approximation.ControlledApproximation
      (context.truncatedDescription truncation)
        context.targetDescription regime sector accuracy :=
  bridge controlled

theorem controlled_truncation_yields_controlled_prediction_through_bridge
    {Truncation : Type u} {Regime : Type v}
    {Description : Type w} {Observable : Type x}
    {Value : Type y} {Accuracy : Type z}
    (context :
      PredictiveTruncationContext
        Truncation Regime Description Observable Value Accuracy)
    (truncation : Truncation) (regime : Regime)
    (sector : ObservableSector Observable) (accuracy : Accuracy)
    (controlled : context.assessment.ControlledAt truncation regime)
    (activeTarget :
      context.approximation.ActiveTargetSectorAt
        context.targetDescription regime sector)
    (bridge : context.TruncationAccuracyBridge) :
    context.approximation.ControlledApproximation
      (context.truncatedDescription truncation)
        context.targetDescription regime sector accuracy :=
  controlled_truncation_yields_controlled_prediction_at_through_bridge
    context truncation regime sector accuracy controlled
      (bridge truncation regime sector accuracy activeTarget)

namespace Countermodels

inductive Term where
  | leading
  | correction
deriving DecidableEq

inductive Order where
  | leading
  | subleading
deriving DecidableEq

def noLaterThan : Order → Order → Prop
  | .leading, _ => True
  | .subleading, .subleading => True
  | .subleading, .leading => False

def mixedTreatment :
    PowerCountingContext Term Order Unit where
  contributesAt
    | .leading, _, order => order = .leading
    | .correction, _, order => order = .subleading
  noLaterThan := noLaterThan
  suppressedRelativeTo := fun _ correctionTerm leadingTerm =>
    correctionTerm = .correction ∧ leadingTerm = .leading
  retainedThrough
    | .leading, _ => True
    | .correction, .leading => False
    | .correction, .subleading => True
  resummedAt := fun term _ => term = .leading
  perturbativeAt := fun term _ => term = .correction

theorem mixed_power_counting_is_sound :
    mixedTreatment.SoundAt () := by
  intro leadingTerm correctionTerm leadingOrder correctionOrder
    leadingContribution correctionContribution ordered strict
  cases leadingTerm <;> cases correctionTerm <;>
    cases leadingOrder <;> cases correctionOrder <;>
      simp_all [mixedTreatment, noLaterThan]

theorem mixed_power_counting_has_strict_contribution_comparison :
    mixedTreatment.StrictContributionComparisonAt
      .leading .correction .leading .subleading () := by
  exact ⟨rfl, rfl, trivial, id⟩

theorem mixed_power_counting_is_nonvacuously_sound :
    mixedTreatment.NonvacuousSoundAt () :=
  soundness_and_strict_comparison_form_nonvacuous_power_counting
    mixedTreatment () mixed_power_counting_is_sound
      .leading .correction .leading .subleading
      mixed_power_counting_has_strict_contribution_comparison

theorem expansion_is_complete_through_subleading_order :
    mixedTreatment.CompleteThrough () .subleading := by
  intro term contributionOrder contributes ordered
  cases term <;> cases contributionOrder <;>
    simp [mixedTreatment, noLaterThan] at contributes ordered ⊢

theorem retained_terms_have_separated_treatments :
    mixedTreatment.TreatmentsAreSeparatedAt () .subleading := by
  intro term retained
  cases term <;> simp [mixedTreatment]

theorem leading_sector_is_resummed :
    mixedTreatment.HasResummedLeadingSector () .leading := by
  exact ⟨.leading, rfl, trivial, rfl⟩

theorem expansion_is_not_uniformly_perturbative :
    ¬mixedTreatment.UniformlyPerturbativeThrough () .subleading := by
  intro uniformlyPerturbative
  have leadingPerturbative :=
    uniformlyPerturbative .leading trivial
  cases leadingPerturbative

theorem systematic_expansion_need_not_be_uniformly_perturbative :
    mixedTreatment.NonvacuousSoundAt () ∧
      mixedTreatment.CompleteThrough () .subleading ∧
      mixedTreatment.TreatmentsAreSeparatedAt () .subleading ∧
      mixedTreatment.HasResummedLeadingSector () .leading ∧
      ¬mixedTreatment.UniformlyPerturbativeThrough () .subleading :=
  ⟨mixed_power_counting_is_nonvacuously_sound,
    expansion_is_complete_through_subleading_order,
    retained_terms_have_separated_treatments,
    leading_sector_is_resummed,
    expansion_is_not_uniformly_perturbative⟩

inductive CountingRegime where
  | selected
  | control
deriving DecidableEq

def emptyPowerCounting :
    PowerCountingContext Term Order CountingRegime where
  contributesAt
    | .leading, .control, .leading => True
    | .correction, .control, .subleading => True
    | _, _, _ => False
  noLaterThan := noLaterThan
  suppressedRelativeTo := fun regime correctionTerm leadingTerm =>
    regime = .control ∧
      correctionTerm = .correction ∧ leadingTerm = .leading
  retainedThrough := mixedTreatment.retainedThrough
  resummedAt := fun term regime =>
    term = .leading ∧ regime = .control
  perturbativeAt := fun term regime =>
    term = .correction ∧ regime = .control

theorem empty_selected_power_counting_retains_nonvacuous_control :
    ¬emptyPowerCounting.contributesAt .leading .selected .leading ∧
      emptyPowerCounting.contributesAt .leading .control .leading ∧
      emptyPowerCounting.contributesAt .correction .control .subleading ∧
      emptyPowerCounting.suppressedRelativeTo
        .control .correction .leading ∧
      emptyPowerCounting.NonvacuousSoundAt .control := by
  refine ⟨by simp [emptyPowerCounting], trivial, trivial,
    ⟨rfl, rfl, rfl⟩, ?_⟩
  constructor
  · intro leadingTerm correctionTerm leadingOrder correctionOrder
      leadingContribution correctionContribution ordered strict
    cases leadingTerm <;> cases correctionTerm <;>
      cases leadingOrder <;> cases correctionOrder <;>
        simp [emptyPowerCounting, noLaterThan] at *
  · exact ⟨.leading, .correction, .leading, .subleading,
      trivial, trivial, trivial, id⟩

theorem universal_soundness_can_hold_without_any_contribution_comparison :
    emptyPowerCounting.SoundAt .selected ∧
      ¬emptyPowerCounting.HasStrictContributionComparisonAt .selected ∧
        ¬emptyPowerCounting.NonvacuousSoundAt .selected := by
  have sound : emptyPowerCounting.SoundAt .selected := by
    intro leadingTerm correctionTerm leadingOrder correctionOrder
      leadingContribution
    cases leadingTerm <;> cases leadingOrder <;>
      simp [emptyPowerCounting] at leadingContribution
  have noComparison :
      ¬emptyPowerCounting.HasStrictContributionComparisonAt .selected := by
    rintro ⟨leadingTerm, _correction, leadingOrder, _correctionOrder,
      leadingContribution, _comparison⟩
    cases leadingTerm <;> cases leadingOrder <;>
      simp [emptyPowerCounting] at leadingContribution
  exact ⟨sound, noComparison, fun nonvacuous => noComparison nonvacuous.2⟩

inductive Regime where
  | ordinary
  | enhanced
  | control
deriving DecidableEq

def regimeDependent :
    PowerCountingContext Term Order Regime where
  contributesAt
    | .leading, .ordinary, .subleading => True
    | .leading, .enhanced, .leading => True
    | .correction, .control, .subleading => True
    | _, _, _ => False
  noLaterThan := noLaterThan
  suppressedRelativeTo := fun regime correctionTerm leadingTerm =>
    regime = .control ∧
      correctionTerm = .correction ∧ leadingTerm = .leading
  retainedThrough := mixedTreatment.retainedThrough
  resummedAt := fun term regime =>
    term = .leading ∧ regime = .enhanced
  perturbativeAt := fun term regime =>
    (term = .leading ∧ regime = .ordinary) ∨
      (term = .correction ∧ regime = .control)

theorem regime_power_counting_distinguishes_terms_orders_and_control :
    regimeDependent.contributesAt .leading .ordinary .subleading ∧
      regimeDependent.contributesAt .leading .enhanced .leading ∧
      ¬regimeDependent.contributesAt .leading .ordinary .leading ∧
      regimeDependent.contributesAt .correction .control .subleading ∧
      regimeDependent.resummedAt .leading .enhanced ∧
      regimeDependent.perturbativeAt .leading .ordinary ∧
      regimeDependent.perturbativeAt .correction .control := by
  simp [regimeDependent]

theorem same_term_has_different_orders_in_different_regimes :
    regimeDependent.contributesAt .leading .ordinary .subleading ∧
      regimeDependent.contributesAt .leading .enhanced .leading ∧
      Order.subleading ≠ Order.leading := by
  exact ⟨trivial, trivial, by intro equality; cases equality⟩

inductive TestTruncation where
  | selected
  | alternative
  | control
deriving DecidableEq

inductive TestRegime where
  | declared
  | extrapolated
  | control
deriving DecidableEq

def goodFitWithoutRemainderControl :
    TruncationAssessmentContext TestTruncation TestRegime where
  calculationCompleteAt
    | .selected, .declared => True
    | .control, .control => True
    | _, _ => False
  remainderControlledAt
    | .control, .control => True
    | _, _ => False
  empiricallyAdequateAt
    | .selected, .declared => True
    | .control, .control => True
    | _, _ => False

theorem missing_selected_remainder_control_retains_controlled_reference :
    goodFitWithoutRemainderControl.calculationCompleteAt
        .selected .declared ∧
      goodFitWithoutRemainderControl.empiricallyAdequateAt
        .selected .declared ∧
      ¬goodFitWithoutRemainderControl.remainderControlledAt
        .selected .declared ∧
      goodFitWithoutRemainderControl.ControlledAt
        .control .control := by
  simp [TruncationAssessmentContext.ControlledAt,
    goodFitWithoutRemainderControl]

theorem empirical_adequacy_does_not_supply_remainder_control :
    goodFitWithoutRemainderControl.EmpiricallyAdequateButUncontrolledAt
      .selected .declared :=
  ⟨trivial, trivial, id⟩

def indexSensitiveAssessment :
    TruncationAssessmentContext TestTruncation TestRegime where
  calculationCompleteAt
    | .selected, .declared => True
    | .control, .control => True
    | _, _ => False
  remainderControlledAt
    | .selected, .declared => True
    | .control, .control => True
    | _, _ => False
  empiricallyAdequateAt
    | .selected, .declared => True
    | .control, .control => True
    | _, _ => False

theorem truncation_control_is_indexed_by_truncation_and_regime :
    indexSensitiveAssessment.ControlledAt .selected .declared ∧
      ¬indexSensitiveAssessment.ControlledAt .alternative .declared ∧
      ¬indexSensitiveAssessment.ControlledAt .selected .extrapolated := by
  simp [TruncationAssessmentContext.ControlledAt, indexSensitiveAssessment]

inductive PredictionDescription where
  | truncated
  | target
  | control
deriving DecidableEq

inductive TestObservable where
  | selected
  | control
deriving DecidableEq

inductive PredictionValue where
  | approximate
  | target
  | control
deriving DecidableEq

inductive TestAccuracy where
  | declared
  | stricter
  | control
deriving DecidableEq

def controlLabelsWithoutPredictiveAgreement :
    PredictiveTruncationContext
      TestTruncation TestRegime PredictionDescription TestObservable
        PredictionValue TestAccuracy where
  assessment :=
    { calculationCompleteAt
        | .selected, .declared => True
        | .control, .control => True
        | _, _ => False
      remainderControlledAt
        | .selected, .declared => True
        | .control, .control => True
        | _, _ => False
      empiricallyAdequateAt
        | .control, .control => True
        | _, _ => False }
  truncatedDescription
    | .control => .control
    | _ => .truncated
  targetDescription := .target
  approximation :=
    { predictions :=
        { observableIn
            | .selected, .declared => True
            | .control, .control => True
            | _, _ => False
          predicts
            | .truncated, .selected, .approximate => True
            | .target, .selected, .target => True
            | .target, .control, .control => True
            | .control, .control, .control => True
            | _, _, _ => False }
      validity :=
        { validAt
            | .truncated, .declared => True
            | .target, .declared => True
            | .target, .control => True
            | .control, .control => True
            | _, _ => False }
      agreesWithin := fun _ candidateValue referenceValue =>
        candidateValue = referenceValue }

theorem finite_order_control_labels_do_not_supply_accuracy_bridge :
    controlLabelsWithoutPredictiveAgreement.assessment.ControlledAt
        .selected .declared ∧
      ¬controlLabelsWithoutPredictiveAgreement.approximation.ControlledApproximation
        .truncated .target .declared
          (fun observable => observable = .selected) .stricter ∧
      ¬controlLabelsWithoutPredictiveAgreement.TruncationAccuracyBridge := by
  have controlled :
      controlLabelsWithoutPredictiveAgreement.assessment.ControlledAt
        .selected .declared :=
    ⟨trivial, trivial⟩
  have notPredictive :
      ¬controlLabelsWithoutPredictiveAgreement.approximation.ControlledApproximation
        .truncated .target .declared
          (fun observable => observable = .selected) .stricter := by
    intro predictive
    obtain ⟨approximateValue, approximatePrediction, agreement⟩ :=
      predictive.2.2.2 .selected rfl trivial .target trivial
    cases approximateValue <;>
      simp [controlLabelsWithoutPredictiveAgreement]
        at approximatePrediction agreement
  refine ⟨controlled, notPredictive, ?_⟩
  intro bridge
  have activeTarget :
      controlLabelsWithoutPredictiveAgreement.approximation.ActiveTargetSectorAt
        .target .declared
          (fun observable => observable = .selected) :=
    ⟨.selected, .target, rfl, trivial, trivial⟩
  exact notPredictive
    (bridge .selected .declared
      (fun observable => observable = .selected) .stricter
        activeTarget controlled)

theorem finite_order_control_labels_do_not_supply_selected_accuracy_bridge :
    controlLabelsWithoutPredictiveAgreement.assessment.ControlledAt
        .selected .declared ∧
      ¬controlLabelsWithoutPredictiveAgreement.TruncationAccuracyBridgeAt
        .selected .declared
          (fun observable => observable = .selected) .stricter := by
  refine ⟨⟨trivial, trivial⟩, ?_⟩
  intro bridge
  have prediction := bridge ⟨trivial, trivial⟩
  obtain ⟨approximateValue, approximatePrediction, agreement⟩ :=
    prediction.2.2.2 .selected rfl trivial .target trivial
  cases approximateValue <;>
    simp [controlLabelsWithoutPredictiveAgreement]
      at approximatePrediction agreement

theorem failed_selected_prediction_bridge_retains_successful_control_bridge :
    controlLabelsWithoutPredictiveAgreement.assessment.ControlledAt
        .control .control ∧
      controlLabelsWithoutPredictiveAgreement.TruncationAccuracyBridgeAt
        .control .control
          (fun observable => observable = .control) .control ∧
      ¬controlLabelsWithoutPredictiveAgreement.approximation.predictions.observableIn
        .selected .control ∧
      controlLabelsWithoutPredictiveAgreement.approximation.predictions.predicts
        .control .control .control := by
  refine ⟨⟨trivial, trivial⟩, ?_, id, trivial⟩
  intro _controlled
  refine ⟨trivial, trivial, ⟨.control, .control, rfl, trivial, trivial⟩, ?_⟩
  intro observable selected _ targetValue targetPrediction
  subst observable
  cases targetValue with
  | approximate => exact False.elim targetPrediction
  | target => exact False.elim targetPrediction
  | control => exact ⟨.control, trivial, rfl⟩

def accuracyScopedPredictionControl :
    PredictiveTruncationContext
      TestTruncation TestRegime PredictionDescription TestObservable
        PredictionValue TestAccuracy where
  assessment :=
    { calculationCompleteAt
        | .selected, .declared => True
        | .control, .control => True
        | _, _ => False
      remainderControlledAt
        | .selected, .declared => True
        | .control, .control => True
        | _, _ => False
      empiricallyAdequateAt
        | .selected, .declared => True
        | .control, .control => True
        | _, _ => False }
  truncatedDescription
    | .control => .control
    | _ => .truncated
  targetDescription := .target
  approximation :=
    { predictions :=
        { observableIn
            | .selected, .declared => True
            | .control, .control => True
            | _, _ => False
          predicts
            | .truncated, .selected, .approximate => True
            | .target, .selected, .target => True
            | .target, .control, .control => True
            | .control, .control, .control => True
            | _, _, _ => False }
      validity :=
        { validAt
            | .truncated, .declared => True
            | .target, .declared => True
            | .target, .control => True
            | .control, .control => True
            | _, _ => False }
      agreesWithin := fun accuracy candidateValue referenceValue =>
        match accuracy with
        | .declared => True
        | .stricter => candidateValue = referenceValue
        | .control => candidateValue = referenceValue }

theorem selected_accuracy_control_does_not_globalize_to_stricter_accuracy :
    accuracyScopedPredictionControl.TruncationAccuracyBridgeAt
        .selected .declared
          (fun observable => observable = .selected) .declared ∧
      ¬accuracyScopedPredictionControl.TruncationAccuracyBridgeAt
        .selected .declared
          (fun observable => observable = .selected) .stricter ∧
      ¬accuracyScopedPredictionControl.TruncationAccuracyBridge := by
  have controlled :
      accuracyScopedPredictionControl.assessment.ControlledAt
        .selected .declared :=
    ⟨trivial, trivial⟩
  have declaredBridge :
      accuracyScopedPredictionControl.TruncationAccuracyBridgeAt
        .selected .declared
          (fun observable => observable = .selected) .declared := by
    intro _controlled
    refine
      ⟨trivial, trivial,
        ⟨.selected, .target, rfl, trivial, trivial⟩, ?_⟩
    intro observable selected _ targetValue targetPrediction
    subst observable
    cases targetValue with
    | approximate => exact False.elim targetPrediction
    | target => exact ⟨.approximate, trivial, trivial⟩
    | control => exact False.elim targetPrediction
  have notStricter :
      ¬accuracyScopedPredictionControl.TruncationAccuracyBridgeAt
        .selected .declared
          (fun observable => observable = .selected) .stricter := by
    intro stricterBridge
    have prediction := stricterBridge controlled
    obtain ⟨approximateValue, approximatePrediction, agreement⟩ :=
      prediction.2.2.2 .selected rfl trivial .target trivial
    cases approximateValue <;>
      simp [accuracyScopedPredictionControl]
        at approximatePrediction agreement
  refine ⟨declaredBridge, notStricter, ?_⟩
  intro uniformBridge
  have activeTarget :
      accuracyScopedPredictionControl.approximation.ActiveTargetSectorAt
        .target .declared
          (fun observable => observable = .selected) :=
    ⟨.selected, .target, rfl, trivial, trivial⟩
  exact notStricter
    (uniformBridge .selected .declared
      (fun observable => observable = .selected) .stricter activeTarget)

theorem accuracy_roles_distinguish_prediction_values_and_control_regimes :
    accuracyScopedPredictionControl.approximation.agreesWithin
        .declared .approximate .target ∧
      ¬accuracyScopedPredictionControl.approximation.agreesWithin
        .stricter .approximate .target ∧
      accuracyScopedPredictionControl.assessment.ControlledAt
        .control .control ∧
      accuracyScopedPredictionControl.TruncationAccuracyBridgeAt
        .control .control
          (fun observable => observable = .control) .control ∧
      ¬accuracyScopedPredictionControl.assessment.ControlledAt
        .alternative .declared := by
  refine
    ⟨trivial,
      fun equality => PredictionValue.noConfusion equality,
      ⟨trivial, trivial⟩, ?_, ?_⟩
  · intro _controlled
    refine
      ⟨trivial, trivial,
        ⟨.control, .control, rfl, trivial, trivial⟩, ?_⟩
    intro observable selected _ targetValue targetPrediction
    subst observable
    cases targetValue with
    | approximate => exact False.elim targetPrediction
    | target => exact False.elim targetPrediction
    | control => exact ⟨.control, trivial, rfl⟩
  · intro controlled
    exact controlled.1

end Countermodels

end PhysicsLogic.Paradigm.EffectiveTheory
