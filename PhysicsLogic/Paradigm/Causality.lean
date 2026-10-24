/-!
# Intervention, Association, and Common Causes

Observed association, raw outcome-support change under an intervention,
controlled interventionist influence, and common-cause support screening are
separate relations. In particular, association is not defined as causation,
and a putative intervention does not establish influence unless it is
physically available, preserves the relevant background, and controls
alternative outcome channels. Support screening is conditional on the named
common cause and is not a probabilistic conditional-independence claim.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.Causality

universe uCause uOutcome uBackground uIntervention uRegime

structure InterventionContext
    (Cause : Type uCause) (Outcome : Type uOutcome)
    (Background : Type uBackground) (Intervention : Type uIntervention)
    (Regime : Type uRegime) where
  observedTogether : Cause → Outcome → Background → Regime → Prop
  baselinePossible : Outcome → Background → Regime → Prop
  setsCause : Intervention → Cause → Prop
  interventionAvailableAt :
    Intervention → Background → Regime → Prop
  relevantBackgroundPreservedAt :
    Intervention → Background → Regime → Prop
  alternativeOutcomeChannelsControlledAt :
    Intervention → Outcome → Background → Regime → Prop
  underInterventionPossible :
    Intervention → Outcome → Background → Regime → Prop

variable
  {Cause : Type uCause} {Outcome : Type uOutcome}
  {Background : Type uBackground} {Intervention : Type uIntervention}
  {Regime : Type uRegime}

def InterventionContext.ObservedAssociationAt
    (context :
      InterventionContext Cause Outcome Background Intervention Regime)
    (cause : Cause) (outcome : Outcome) (regime : Regime) : Prop :=
  ∃ background, context.observedTogether cause outcome background regime

def InterventionContext.OutcomeSupportChangesUnderAt
    (context :
      InterventionContext Cause Outcome Background Intervention Regime)
    (cause : Cause) (outcome : Outcome) (regime : Regime) : Prop :=
  ∃ background intervention,
    context.setsCause intervention cause ∧
      ((context.baselinePossible outcome background regime ∧
          ¬context.underInterventionPossible
            intervention outcome background regime) ∨
        (context.underInterventionPossible
            intervention outcome background regime ∧
          ¬context.baselinePossible outcome background regime))

def InterventionContext.ControlledInterventionAt
    (context :
      InterventionContext Cause Outcome Background Intervention Regime)
    (intervention : Intervention) (outcome : Outcome)
    (background : Background) (regime : Regime) : Prop :=
  context.interventionAvailableAt intervention background regime ∧
    context.relevantBackgroundPreservedAt intervention background regime ∧
      context.alternativeOutcomeChannelsControlledAt
        intervention outcome background regime

def InterventionContext.InterventionallyInfluencesAt
    (context :
      InterventionContext Cause Outcome Background Intervention Regime)
    (cause : Cause) (outcome : Outcome) (regime : Regime) : Prop :=
  ∃ background intervention,
    context.setsCause intervention cause ∧
      context.ControlledInterventionAt
        intervention outcome background regime ∧
      ((context.baselinePossible outcome background regime ∧
          ¬context.underInterventionPossible
            intervention outcome background regime) ∨
        (context.underInterventionPossible
            intervention outcome background regime ∧
          ¬context.baselinePossible outcome background regime))

theorem controlled_outcome_change_under_targeted_intervention_realizes_influence
    (context :
      InterventionContext Cause Outcome Background Intervention Regime)
    (cause : Cause) (outcome : Outcome) (regime : Regime)
    (background : Background) (intervention : Intervention)
    (targets : context.setsCause intervention cause)
    (available :
      context.interventionAvailableAt intervention background regime)
    (preservesBackground :
      context.relevantBackgroundPreservedAt intervention background regime)
    (controlsAlternatives :
      context.alternativeOutcomeChannelsControlledAt
        intervention outcome background regime)
    (change :
      (context.baselinePossible outcome background regime ∧
          ¬context.underInterventionPossible
            intervention outcome background regime) ∨
        (context.underInterventionPossible
            intervention outcome background regime ∧
          ¬context.baselinePossible outcome background regime)) :
    context.InterventionallyInfluencesAt cause outcome regime :=
  ⟨background, intervention, targets,
    ⟨available, preservesBackground, controlsAlternatives⟩, change⟩

theorem interventionist_influence_implies_outcome_support_change
    (context :
      InterventionContext Cause Outcome Background Intervention Regime)
    (cause : Cause) (outcome : Outcome) (regime : Regime)
    (influence : context.InterventionallyInfluencesAt cause outcome regime) :
    context.OutcomeSupportChangesUnderAt cause outcome regime := by
  obtain ⟨background, intervention, targets, _controlled, change⟩ :=
    influence
  exact ⟨background, intervention, targets, change⟩

theorem interventionist_influence_requires_a_controlled_intervention
    (context :
      InterventionContext Cause Outcome Background Intervention Regime)
    (cause : Cause) (outcome : Outcome) (regime : Regime)
    (influence : context.InterventionallyInfluencesAt cause outcome regime) :
    ∃ background intervention,
      context.setsCause intervention cause ∧
        context.ControlledInterventionAt
          intervention outcome background regime := by
  obtain ⟨background, intervention, targets, controlled, _change⟩ :=
    influence
  exact ⟨background, intervention, targets, controlled⟩

/-!
## Performed interventions

The base context deliberately allows a physically available intervention to
support a prospective or counterfactual influence claim.  The extension below
adds an independent performance relation for papers that report an actual
intervention.  Performance neither supplies control nor an outcome change.
-/

structure PerformedInterventionContext
    (Cause : Type uCause) (Outcome : Type uOutcome)
    (Background : Type uBackground) (Intervention : Type uIntervention)
    (Regime : Type uRegime)
    extends
      InterventionContext Cause Outcome Background Intervention Regime where
  interventionPerformedAt :
    Intervention → Background → Regime → Prop

def PerformedInterventionContext.PerformedInterventionallyInfluencesAt
    (context :
      PerformedInterventionContext
        Cause Outcome Background Intervention Regime)
    (cause : Cause) (outcome : Outcome) (regime : Regime) : Prop :=
  ∃ background intervention,
    context.setsCause intervention cause ∧
      context.interventionPerformedAt intervention background regime ∧
        context.ControlledInterventionAt
          intervention outcome background regime ∧
          ((context.baselinePossible outcome background regime ∧
              ¬context.underInterventionPossible
                intervention outcome background regime) ∨
            (context.underInterventionPossible
                intervention outcome background regime ∧
              ¬context.baselinePossible outcome background regime))

theorem performed_controlled_outcome_change_realizes_performed_influence
    (context :
      PerformedInterventionContext
        Cause Outcome Background Intervention Regime)
    (cause : Cause) (outcome : Outcome) (regime : Regime)
    (background : Background) (intervention : Intervention)
    (targets : context.setsCause intervention cause)
    (performed :
      context.interventionPerformedAt intervention background regime)
    (available :
      context.interventionAvailableAt intervention background regime)
    (preservesBackground :
      context.relevantBackgroundPreservedAt intervention background regime)
    (controlsAlternatives :
      context.alternativeOutcomeChannelsControlledAt
        intervention outcome background regime)
    (change :
      (context.baselinePossible outcome background regime ∧
          ¬context.underInterventionPossible
            intervention outcome background regime) ∨
        (context.underInterventionPossible
            intervention outcome background regime ∧
          ¬context.baselinePossible outcome background regime)) :
    context.PerformedInterventionallyInfluencesAt cause outcome regime :=
  ⟨background, intervention, targets, performed,
    ⟨available, preservesBackground, controlsAlternatives⟩, change⟩

theorem performed_interventionist_influence_implies_interventionist_influence
    (context :
      PerformedInterventionContext
        Cause Outcome Background Intervention Regime)
    (cause : Cause) (outcome : Outcome) (regime : Regime)
    (influence :
      context.PerformedInterventionallyInfluencesAt cause outcome regime) :
    context.InterventionallyInfluencesAt cause outcome regime := by
  obtain ⟨background, intervention, targets, _performed, controlled, change⟩ :=
    influence
  exact ⟨background, intervention, targets, controlled, change⟩

theorem performed_interventionist_influence_exhibits_performance
    (context :
      PerformedInterventionContext
        Cause Outcome Background Intervention Regime)
    (cause : Cause) (outcome : Outcome) (regime : Regime)
    (influence :
      context.PerformedInterventionallyInfluencesAt cause outcome regime) :
    ∃ background intervention,
      context.setsCause intervention cause ∧
        context.interventionPerformedAt intervention background regime := by
  obtain ⟨background, intervention, targets, performed, _controlled, _change⟩ :=
    influence
  exact ⟨background, intervention, targets, performed⟩

universe uCommon uLeft uRight uScreenBackground

structure SupportScreeningContext
    (CommonCause : Type uCommon) (LeftOutcome : Type uLeft)
    (RightOutcome : Type uRight) (Background : Type uScreenBackground) where
  conditionedJoint :
    CommonCause → LeftOutcome → RightOutcome → Background → Prop
  conditionedLeft : CommonCause → LeftOutcome → Background → Prop
  conditionedRight : CommonCause → RightOutcome → Background → Prop

variable
  {CommonCause : Type uCommon} {LeftOutcome : Type uLeft}
  {RightOutcome : Type uRight} {ScreenBackground : Type uScreenBackground}

def SupportScreeningContext.SupportScreensOffAt
    (context :
      SupportScreeningContext
        CommonCause LeftOutcome RightOutcome ScreenBackground)
    (common : CommonCause) (background : ScreenBackground) : Prop :=
  ∀ left right,
    context.conditionedJoint common left right background ↔
      context.conditionedLeft common left background ∧
        context.conditionedRight common right background

/-- A substantive screening claim supplies an actual common-cause value. -/
def SupportScreeningContext.HasSupportScreenedCommonCauseAt
    (context :
      SupportScreeningContext
        CommonCause LeftOutcome RightOutcome ScreenBackground)
    (background : ScreenBackground) : Prop :=
  ∃ common, context.SupportScreensOffAt common background

namespace Countermodels

inductive TestCause where
  | selected
  | control
deriving DecidableEq

inductive TestOutcome where
  | selected
  | alternative
  | control
deriving DecidableEq

inductive TestBackground where
  | selected
  | control
deriving DecidableEq

inductive TestIntervention where
  | selected
  | control
deriving DecidableEq

inductive TestRegime where
  | selected
  | control
deriving DecidableEq

def associatedWithoutInfluence :
    InterventionContext
      TestCause TestOutcome TestBackground TestIntervention TestRegime where
  observedTogether
    | .selected, .selected, .selected, .selected => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False
  baselinePossible
    | .selected, .selected, .selected => True
    | _, _, _ => False
  setsCause
    | .selected, .selected => True
    | .control, .control => True
    | _, _ => False
  interventionAvailableAt
    | .selected, .selected, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False
  relevantBackgroundPreservedAt
    | .selected, .selected, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False
  alternativeOutcomeChannelsControlledAt
    | .selected, .selected, .selected, .selected => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False
  underInterventionPossible
    | .selected, .selected, .selected, .selected => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False

theorem association_obtains :
    associatedWithoutInfluence.ObservedAssociationAt
      .selected .selected .selected :=
  ⟨.selected, trivial⟩

theorem no_intervention_changes_outcome :
    ¬associatedWithoutInfluence.InterventionallyInfluencesAt
      .selected .selected .selected := by
  intro influence
  obtain ⟨background, intervention, targets, controlled, change⟩ := influence
  cases background <;> cases intervention <;>
    simp [associatedWithoutInfluence] at targets controlled change

theorem observed_association_does_not_imply_interventionist_causation :
    associatedWithoutInfluence.ObservedAssociationAt
        .selected .selected .selected ∧
      ¬associatedWithoutInfluence.InterventionallyInfluencesAt
        .selected .selected .selected :=
  ⟨association_obtains, no_intervention_changes_outcome⟩

def supportChangeWithoutAlternativeChannelControl :
    InterventionContext
      TestCause TestOutcome TestBackground TestIntervention TestRegime where
  observedTogether
    | .control, .control, .control, .control => True
    | _, _, _, _ => False
  baselinePossible
    | .selected, .selected, .selected => True
    | _, _, _ => False
  setsCause
    | .selected, .selected => True
    | .control, .control => True
    | _, _ => False
  interventionAvailableAt
    | .selected, .selected, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False
  relevantBackgroundPreservedAt
    | .selected, .selected, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False
  alternativeOutcomeChannelsControlledAt
    | .control, .control, .control, .control => True
    | _, _, _, _ => False
  underInterventionPossible
    | .control, .control, .control, .control => True
    | _, _, _, _ => False

theorem uncontrolled_intervention_changes_outcome_support :
    supportChangeWithoutAlternativeChannelControl
      |>.OutcomeSupportChangesUnderAt .selected .selected .selected :=
  ⟨.selected, .selected, trivial, Or.inl ⟨trivial, id⟩⟩

theorem uncontrolled_outcome_change_is_not_interventionist_influence :
    ¬(supportChangeWithoutAlternativeChannelControl
      |>.InterventionallyInfluencesAt .selected .selected .selected) := by
  intro influence
  obtain ⟨_background, _intervention, _targets, controlled, _change⟩ :=
    influence
  rcases controlled with ⟨available, _preserved, channels⟩
  cases _background <;> cases _intervention <;>
    simp [supportChangeWithoutAlternativeChannelControl]
      at _targets available channels

theorem outcome_support_change_without_channel_control_does_not_establish_influence :
    (supportChangeWithoutAlternativeChannelControl
        |>.OutcomeSupportChangesUnderAt .selected .selected .selected) ∧
      ¬(supportChangeWithoutAlternativeChannelControl
        |>.InterventionallyInfluencesAt .selected .selected .selected) :=
  ⟨uncontrolled_intervention_changes_outcome_support,
    uncontrolled_outcome_change_is_not_interventionist_influence⟩

def availableButUnperformed :
    PerformedInterventionContext
      TestCause TestOutcome TestBackground TestIntervention TestRegime where
  toInterventionContext :=
    { observedTogether
        | .control, .control, .control, .control => True
        | _, _, _, _ => False
      baselinePossible := fun _ _ _ => False
      setsCause
        | .selected, .selected => True
        | .control, .control => True
        | _, _ => False
      interventionAvailableAt
        | .selected, .selected, .selected => True
        | .control, .control, .control => True
        | _, _, _ => False
      relevantBackgroundPreservedAt
        | .selected, .selected, .selected => True
        | .control, .control, .control => True
        | _, _, _ => False
      alternativeOutcomeChannelsControlledAt
        | .selected, .selected, .selected, .selected => True
        | .control, .control, .control, .control => True
        | _, _, _, _ => False
      underInterventionPossible
        | .selected, .selected, .selected, .selected => True
        | .control, .control, .control, .control => True
        | _, _, _, _ => False }
  interventionPerformedAt
    | .control, .control, .control => True
    | _, _, _ => False

theorem available_intervention_realizes_unperformed_influence :
    availableButUnperformed.InterventionallyInfluencesAt
      .selected .selected .selected :=
  ⟨.selected, .selected, trivial, ⟨trivial, trivial, trivial⟩,
    Or.inr ⟨trivial, id⟩⟩

theorem available_influence_does_not_imply_performed_influence :
    availableButUnperformed.InterventionallyInfluencesAt
        .selected .selected .selected ∧
      ¬availableButUnperformed.PerformedInterventionallyInfluencesAt
        .selected .selected .selected := by
  constructor
  · exact available_intervention_realizes_unperformed_influence
  · intro influence
    obtain ⟨_background, _intervention, _targets, performed,
      _controlled, _change⟩ := influence
    cases _background <;> cases _intervention <;>
      simp [availableButUnperformed] at _targets performed

def performedWithoutOutcomeChange :
    PerformedInterventionContext
      TestCause TestOutcome TestBackground TestIntervention TestRegime where
  toInterventionContext :=
    { observedTogether
        | .selected, .selected, .selected, .selected => True
        | .control, .control, .control, .control => True
        | _, _, _, _ => False
      baselinePossible
        | .selected, .selected, .selected => True
        | _, _, _ => False
      setsCause
        | .selected, .selected => True
        | .control, .control => True
        | _, _ => False
      interventionAvailableAt
        | .selected, .selected, .selected => True
        | .control, .control, .control => True
        | _, _, _ => False
      relevantBackgroundPreservedAt
        | .selected, .selected, .selected => True
        | .control, .control, .control => True
        | _, _, _ => False
      alternativeOutcomeChannelsControlledAt
        | .selected, .selected, .selected, .selected => True
        | .control, .control, .control, .control => True
        | _, _, _, _ => False
      underInterventionPossible
        | .selected, .selected, .selected, .selected => True
        | .control, .control, .control, .control => True
        | _, _, _, _ => False }
  interventionPerformedAt
    | .selected, .selected, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False

theorem a_controlled_intervention_was_performed :
    performedWithoutOutcomeChange.interventionPerformedAt
        .selected .selected .selected ∧
      performedWithoutOutcomeChange.ControlledInterventionAt
        .selected .selected .selected .selected :=
  ⟨trivial, trivial, trivial, trivial⟩

theorem performed_controlled_intervention_without_change_does_not_establish_influence :
    performedWithoutOutcomeChange.interventionPerformedAt
        .selected .selected .selected ∧
      performedWithoutOutcomeChange.ControlledInterventionAt
        .selected .selected .selected .selected ∧
        ¬performedWithoutOutcomeChange.PerformedInterventionallyInfluencesAt
          .selected .selected .selected := by
  refine ⟨trivial, ⟨trivial, trivial, trivial⟩, ?_⟩
  intro influence
  obtain ⟨_background, _intervention, _targets, _performed,
    _controlled, change⟩ := influence
  cases _background <;> cases _intervention <;>
    simp [performedWithoutOutcomeChange] at _targets _performed change

theorem causal_roles_distinguish_causes_outcomes_backgrounds_and_performed_controls :
    associatedWithoutInfluence.observedTogether
        .selected .selected .selected .selected ∧
      ¬associatedWithoutInfluence.observedTogether
        .selected .alternative .selected .selected ∧
      associatedWithoutInfluence.InterventionallyInfluencesAt
        .control .control .control ∧
      supportChangeWithoutAlternativeChannelControl.InterventionallyInfluencesAt
        .control .control .control ∧
      availableButUnperformed.PerformedInterventionallyInfluencesAt
        .control .control .control ∧
      performedWithoutOutcomeChange.PerformedInterventionallyInfluencesAt
        .control .control .control := by
  refine ⟨trivial, id, ?_, ?_, ?_, ?_⟩
  · exact ⟨.control, .control, trivial, ⟨trivial, trivial, trivial⟩,
      Or.inr ⟨trivial, id⟩⟩
  · exact ⟨.control, .control, trivial, ⟨trivial, trivial, trivial⟩,
      Or.inr ⟨trivial, id⟩⟩
  · exact ⟨.control, .control, trivial, trivial,
      ⟨trivial, trivial, trivial⟩, Or.inr ⟨trivial, id⟩⟩
  · exact ⟨.control, .control, trivial, trivial,
      ⟨trivial, trivial, trivial⟩, Or.inr ⟨trivial, id⟩⟩

inductive TestCommonCause where
  | selected
  | control
deriving DecidableEq

inductive ScreenedOutcome where
  | realized
  | excluded
  | control
deriving DecidableEq

def perfectlySupportScreenedMixture :
    SupportScreeningContext
      TestCommonCause ScreenedOutcome ScreenedOutcome TestBackground where
  conditionedJoint
    | .selected, .realized, .realized, .selected => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False
  conditionedLeft
    | .selected, .realized, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False
  conditionedRight
    | .selected, .realized, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False

theorem a_support_screened_common_cause_exists :
    perfectlySupportScreenedMixture
      |>.HasSupportScreenedCommonCauseAt .selected := by
  refine ⟨.selected, ?_⟩
  intro left right
  cases left <;> cases right <;> simp [perfectlySupportScreenedMixture]

theorem support_screening_distinguishes_common_causes_outcomes_and_backgrounds :
    perfectlySupportScreenedMixture.conditionedJoint
        .selected .realized .realized .selected ∧
      ¬perfectlySupportScreenedMixture.conditionedJoint
        .selected .realized .excluded .selected ∧
      perfectlySupportScreenedMixture.conditionedLeft
        .selected .realized .selected ∧
      perfectlySupportScreenedMixture.conditionedRight
        .selected .realized .selected ∧
      perfectlySupportScreenedMixture.HasSupportScreenedCommonCauseAt
        .control ∧
      perfectlySupportScreenedMixture.conditionedJoint
        .control .control .control .control := by
  refine ⟨trivial, id, trivial, trivial, ?_, trivial⟩
  refine ⟨.control, ?_⟩
  intro left right
  cases left <;> cases right <;> simp [perfectlySupportScreenedMixture]

end Countermodels

end PhysicsLogic.Paradigm.Causality
