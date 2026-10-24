import PhysicsLogic.Paradigm.Causality
import PhysicsLogic.Paradigm.ReductionAndEmergence
import PhysicsLogic.Philosophy.TheoryModel

/-!
# Modes of Physical Explanation

Prediction, causal influence, mechanism, structural necessity, unification,
universality, and dual-description calculation are
different relations. This module states the premises required by each
explanatory pattern without selecting one global philosophy of explanation.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.ExplanationModes

open PhysicsLogic.Paradigm.Causality
open PhysicsLogic.Paradigm.ReductionAndEmergence
open PhysicsLogic.Philosophy.TheoryModel

universe
  uCause uOutcome uBackground uIntervention uRegime uMechanism
  uComponent uActivity uOrganization uPhenomenon
  uModel uConstraint uScheme uDomain
  uMicro uMacro uFeature uBehavior
  uDescription uObservable uValue

structure CausalExplanationContext
    (Cause : Type uCause) (Outcome : Type uOutcome)
    (Background : Type uBackground) (Intervention : Type uIntervention)
    (Regime : Type uRegime) (Mechanism : Type uMechanism) where
  intervention :
    InterventionContext Cause Outcome Background Intervention Regime
  mediatedBy : Mechanism → Cause → Outcome → Regime → Prop
  causallyExplains : Mechanism → Cause → Outcome → Regime → Prop

variable
  {Cause : Type uCause} {Outcome : Type uOutcome}
  {Background : Type uBackground} {Intervention : Type uIntervention}
  {Regime : Type uRegime} {Mechanism : Type uMechanism}

def CausalExplanationContext.MediationBridge
    (context :
      CausalExplanationContext
        Cause Outcome Background Intervention Regime Mechanism) :
    Prop :=
  ∀ mechanism cause outcome regime,
    context.intervention.InterventionallyInfluencesAt
        cause outcome regime →
      context.mediatedBy mechanism cause outcome regime →
        context.causallyExplains mechanism cause outcome regime

theorem intervention_and_mediation_yield_causal_explanation
    (context :
      CausalExplanationContext
        Cause Outcome Background Intervention Regime Mechanism)
    (mechanism : Mechanism) (cause : Cause)
    (outcome : Outcome) (regime : Regime)
    (influence :
      context.intervention.InterventionallyInfluencesAt
        cause outcome regime)
    (mediation : context.mediatedBy mechanism cause outcome regime)
    (bridge : context.MediationBridge) :
    context.causallyExplains mechanism cause outcome regime :=
  bridge mechanism cause outcome regime influence mediation

structure MechanisticExplanationContext
    (Component : Type uComponent) (Activity : Type uActivity)
    (Organization : Type uOrganization)
    (Phenomenon : Type uPhenomenon) (Regime : Type uRegime) where
  componentIn : Component → Organization → Regime → Prop
  activityOf : Activity → Component → Regime → Prop
  organizedAs : Organization → Regime → Prop
  organizationProduces :
    Organization → Phenomenon → Regime → Prop
  predictsPhenomenon : Phenomenon → Regime → Prop

variable
  {Component : Type uComponent} {Activity : Type uActivity}
  {Organization : Type uOrganization}
  {Phenomenon : Type uPhenomenon}

def MechanisticExplanationContext.MechanismRealizedFor
    (context :
      MechanisticExplanationContext
        Component Activity Organization Phenomenon Regime)
    (phenomenon : Phenomenon) (regime : Regime) : Prop :=
  ∃ component activity organization,
    context.componentIn component organization regime ∧
      context.activityOf activity component regime ∧
        context.organizedAs organization regime ∧
          context.organizationProduces organization phenomenon regime

def MechanisticExplanationContext.MechanisticallyExplains
    (context :
      MechanisticExplanationContext
        Component Activity Organization Phenomenon Regime)
    (phenomenon : Phenomenon) (regime : Regime) : Prop :=
  context.MechanismRealizedFor phenomenon regime ∧
    context.predictsPhenomenon phenomenon regime

theorem organized_production_and_prediction_yield_mechanistic_explanation
    (context :
      MechanisticExplanationContext
        Component Activity Organization Phenomenon Regime)
    (phenomenon : Phenomenon) (regime : Regime)
    (realized : context.MechanismRealizedFor phenomenon regime)
    (prediction : context.predictsPhenomenon phenomenon regime) :
    context.MechanisticallyExplains phenomenon regime :=
  ⟨realized, prediction⟩

structure StructuralExplanationContext
    (Model : Type uModel) (Constraint : Type uConstraint)
    (Phenomenon : Type uPhenomenon) (Regime : Type uRegime) where
  satisfies : Model → Constraint → Regime → Prop
  phenomenonObtains : Model → Phenomenon → Regime → Prop

variable
  {Model : Type uModel} {Constraint : Type uConstraint}

def StructuralExplanationContext.ConstraintNecessitates
    (context :
      StructuralExplanationContext Model Constraint Phenomenon Regime)
    (constraint : Constraint) (phenomenon : Phenomenon)
    (regime : Regime) : Prop :=
  ∀ model,
    context.satisfies model constraint regime →
      context.phenomenonObtains model phenomenon regime

def StructuralExplanationContext.StructurallyExplains
    (context :
      StructuralExplanationContext Model Constraint Phenomenon Regime)
    (model : Model) (phenomenon : Phenomenon)
    (regime : Regime) : Prop :=
  ∃ constraint,
    context.satisfies model constraint regime ∧
      context.ConstraintNecessitates constraint phenomenon regime

theorem satisfied_necessitating_constraint_yields_structural_explanation
    (context :
      StructuralExplanationContext Model Constraint Phenomenon Regime)
    (model : Model) (constraint : Constraint)
    (phenomenon : Phenomenon) (regime : Regime)
    (satisfies : context.satisfies model constraint regime)
    (necessitates :
      context.ConstraintNecessitates constraint phenomenon regime) :
    context.StructurallyExplains model phenomenon regime :=
  ⟨constraint, satisfies, necessitates⟩

theorem structural_explanation_entails_explained_phenomenon
    (context :
      StructuralExplanationContext Model Constraint Phenomenon Regime)
    (model : Model) (phenomenon : Phenomenon)
    (regime : Regime)
    (explanation :
      context.StructurallyExplains model phenomenon regime) :
    context.phenomenonObtains model phenomenon regime := by
  obtain ⟨_constraint, satisfies, necessitates⟩ := explanation
  exact necessitates model satisfies

structure UnificationContext
    (Scheme : Type uScheme) (Domain : Type uDomain)
    (Phenomenon : Type uPhenomenon) (Regime : Type uRegime) where
  appliesTo : Scheme → Domain → Regime → Prop
  derives : Scheme → Domain → Phenomenon → Regime → Prop

variable {Scheme : Type uScheme} {Domain : Type uDomain}

def UnificationContext.UnifiesAcrossDomains
    (context : UnificationContext Scheme Domain Phenomenon Regime)
    (scheme : Scheme) (phenomenon : Phenomenon)
    (regime : Regime) : Prop :=
  ∃ firstDomain secondDomain,
    firstDomain ≠ secondDomain ∧
      context.appliesTo scheme firstDomain regime ∧
        context.appliesTo scheme secondDomain regime ∧
          context.derives scheme firstDomain phenomenon regime ∧
            context.derives scheme secondDomain phenomenon regime

theorem one_scheme_deriving_two_domains_realizes_unification
    (context : UnificationContext Scheme Domain Phenomenon Regime)
    (scheme : Scheme) (phenomenon : Phenomenon)
    (regime : Regime) (firstDomain secondDomain : Domain)
    (distinct : firstDomain ≠ secondDomain)
    (firstApplication : context.appliesTo scheme firstDomain regime)
    (secondApplication : context.appliesTo scheme secondDomain regime)
    (firstDerivation :
      context.derives scheme firstDomain phenomenon regime)
    (secondDerivation :
      context.derives scheme secondDomain phenomenon regime) :
    context.UnifiesAcrossDomains scheme phenomenon regime :=
  ⟨firstDomain, secondDomain, distinct,
    firstApplication, secondApplication,
    firstDerivation, secondDerivation⟩

structure UniversalityExplanationContext
    (Microdescription : Type uMicro) (Macrodescription : Type uMacro)
    (Feature : Type uFeature) (Behavior : Type uBehavior) where
  realization :
    RealizationContext Microdescription Macrodescription Behavior
  hasFeature : Microdescription → Feature → Prop

variable
  {Microdescription : Type uMicro} {Macrodescription : Type uMacro}
  {Feature : Type uFeature} {Behavior : Type uBehavior}

def UniversalityExplanationContext.AllRealizersShare
    (context :
      UniversalityExplanationContext
        Microdescription Macrodescription Feature Behavior)
    (macroDescription : Macrodescription) (feature : Feature) : Prop :=
  ∀ microDescription,
    context.realization.realizes microDescription macroDescription →
      context.hasFeature microDescription feature

def UniversalityExplanationContext.FeatureControls
    (context :
      UniversalityExplanationContext
        Microdescription Macrodescription Feature Behavior)
    (feature : Feature) (behavior : Behavior) : Prop :=
  ∀ microDescription,
    context.hasFeature microDescription feature →
      context.realization.microSupports microDescription behavior

def UniversalityExplanationContext.UniversalityExplains
    (context :
      UniversalityExplanationContext
        Microdescription Macrodescription Feature Behavior)
    (macroDescription : Macrodescription)
    (feature : Feature) (behavior : Behavior) : Prop :=
  context.realization.MultipleRealization macroDescription ∧
    context.AllRealizersShare macroDescription feature ∧
      context.FeatureControls feature behavior ∧
        context.realization.RobustlyRealized macroDescription behavior

theorem shared_controlling_feature_yields_universality_explanation
    (context :
      UniversalityExplanationContext
        Microdescription Macrodescription Feature Behavior)
    (macroDescription : Macrodescription)
    (feature : Feature) (behavior : Behavior)
    (multiple :
      context.realization.MultipleRealization macroDescription)
    (shared : context.AllRealizersShare macroDescription feature)
    (controls : context.FeatureControls feature behavior)
    (derivation : context.realization.DerivationBridge) :
    context.UniversalityExplains
      macroDescription feature behavior := by
  refine ⟨multiple, shared, controls, ?_⟩
  exact
    robust_realization_is_compatible_with_derivational_reduction
      context.realization macroDescription behavior derivation
        (fun microDescription realizes =>
          controls microDescription
            (shared microDescription realizes))
        (by
          obtain
            ⟨first, _second, firstRealizes, _secondRealizes, _distinct⟩ :=
              multiple
          exact ⟨first, firstRealizes⟩)

structure DualityExplanationContext
    (Description : Type uDescription) (Observable : Type uObservable)
    (Value : Type uValue) (Regime : Type uRegime) where
  duality : DualityContext Description Observable Value Regime
  calculationExplains :
    Description → Observable → Regime → Prop

variable
  {Description : Type uDescription} {Observable : Type uObservable}
  {Value : Type uValue}

def DualityExplanationContext.ExplanationTransferBridge
    (context :
      DualityExplanationContext Description Observable Value Regime) :
    Prop :=
  ∀ left right observable regime,
    context.duality.physicallyDual left right regime →
      context.calculationExplains left observable regime →
        context.calculationExplains right
          (context.duality.translateObservable left right observable)
          regime

theorem duality_transfers_explanation_only_through_explanatory_bridge
    (context :
      DualityExplanationContext Description Observable Value Regime)
    (left right : Description) (observable : Observable)
    (regime : Regime)
    (dual : context.duality.physicallyDual left right regime)
    (sourceExplanation :
      context.calculationExplains left observable regime)
    (bridge : context.ExplanationTransferBridge) :
    context.calculationExplains right
      (context.duality.translateObservable left right observable)
      regime :=
  bridge left right observable regime dual sourceExplanation

namespace Countermodels

inductive ExplanationMechanism where
  | selected
  | control
deriving DecidableEq

inductive ExplanationRegime where
  | selected
  | control
deriving DecidableEq

def causalInfluenceWithoutExplanation :
    CausalExplanationContext
      Causality.Countermodels.TestCause
      Causality.Countermodels.TestOutcome
      Causality.Countermodels.TestBackground
      Causality.Countermodels.TestIntervention
      Causality.Countermodels.TestRegime ExplanationMechanism where
  intervention :=
    Causality.Countermodels.availableButUnperformed.toInterventionContext
  mediatedBy
    | .control, .control, .control, .control => True
    | _, _, _, _ => False
  causallyExplains
    | .control, .control, .control, .control => True
    | _, _, _, _ => False

theorem intervention_changes_outcome :
    causalInfluenceWithoutExplanation.intervention.InterventionallyInfluencesAt
      .selected .selected .selected :=
  Causality.Countermodels.available_intervention_realizes_unperformed_influence

theorem causal_influence_without_mediation_is_not_causal_explanation :
    causalInfluenceWithoutExplanation.intervention.InterventionallyInfluencesAt
        .selected .selected .selected ∧
      ¬causalInfluenceWithoutExplanation.causallyExplains
        .selected .selected .selected .selected :=
  ⟨intervention_changes_outcome, id⟩

def mediationWithoutInfluence :
    CausalExplanationContext
      Causality.Countermodels.TestCause
      Causality.Countermodels.TestOutcome
      Causality.Countermodels.TestBackground
      Causality.Countermodels.TestIntervention
      Causality.Countermodels.TestRegime ExplanationMechanism where
  intervention := Causality.Countermodels.associatedWithoutInfluence
  mediatedBy
    | .selected, .selected, .selected, .selected => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False
  causallyExplains
    | .control, .control, .control, .control => True
    | _, _, _, _ => False

theorem mediation_without_interventionist_influence_is_not_causal_explanation :
    mediationWithoutInfluence.mediatedBy
        .selected .selected .selected .selected ∧
      ¬mediationWithoutInfluence.intervention.InterventionallyInfluencesAt
          .selected .selected .selected ∧
        ¬mediationWithoutInfluence.causallyExplains
          .selected .selected .selected .selected :=
  ⟨trivial, Causality.Countermodels.no_intervention_changes_outcome, id⟩

theorem causal_explanation_controls_distinguish_mediation_influence_and_regimes :
    causalInfluenceWithoutExplanation.intervention.InterventionallyInfluencesAt
        .selected .selected .selected ∧
      ¬causalInfluenceWithoutExplanation.mediatedBy
        .selected .selected .selected .selected ∧
      causalInfluenceWithoutExplanation.mediatedBy
        .control .control .control .control ∧
      causalInfluenceWithoutExplanation.causallyExplains
        .control .control .control .control ∧
      mediationWithoutInfluence.mediatedBy
        .selected .selected .selected .selected ∧
      ¬mediationWithoutInfluence.causallyExplains
        .selected .selected .selected .selected ∧
      mediationWithoutInfluence.causallyExplains
        .control .control .control .control :=
  ⟨intervention_changes_outcome, id, trivial, trivial, trivial, id, trivial⟩

inductive ExplanationComponent where
  | selected
  | control
deriving DecidableEq

inductive ExplanationActivity where
  | selected
  | control
deriving DecidableEq

inductive ExplanationOrganization where
  | selected
  | control
deriving DecidableEq

inductive ExplanationPhenomenon where
  | selected
  | control
deriving DecidableEq

def predictionWithoutMechanism :
    MechanisticExplanationContext
      ExplanationComponent ExplanationActivity ExplanationOrganization
        ExplanationPhenomenon ExplanationRegime where
  componentIn
    | .control, .control, .control => True
    | _, _, _ => False
  activityOf
    | .selected, .selected, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False
  organizedAs
    | .selected, .selected => True
    | .control, .control => True
    | _, _ => False
  organizationProduces
    | .selected, .selected, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False
  predictsPhenomenon
    | .selected, .selected => True
    | .control, .control => True
    | _, _ => False

theorem prediction_without_mechanism_is_not_mechanistic_explanation :
    predictionWithoutMechanism.predictsPhenomenon .selected .selected ∧
      ¬predictionWithoutMechanism.MechanisticallyExplains
        .selected .selected := by
  constructor
  · trivial
  · intro explanation
    obtain
      ⟨component, activity, organization, componentIn,
        activityOf, organized, produces⟩ := explanation.1
    cases component <;> cases organization <;>
      simp [predictionWithoutMechanism] at componentIn

inductive ExplanationModel where
  | selected
  | control
deriving DecidableEq

inductive ExplanationConstraint where
  | selected
  | control
deriving DecidableEq

def obtainsWithoutConstraint :
    StructuralExplanationContext
      ExplanationModel ExplanationConstraint ExplanationPhenomenon
        ExplanationRegime where
  satisfies
    | .control, .control, .control => True
    | _, _, _ => False
  phenomenonObtains
    | .selected, .selected, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False

theorem occurrence_without_necessitating_structure_is_not_structural_explanation :
    obtainsWithoutConstraint.phenomenonObtains
        .selected .selected .selected ∧
      ¬obtainsWithoutConstraint.StructurallyExplains
        .selected .selected .selected := by
  constructor
  · trivial
  · intro explanation
    obtain ⟨constraint, satisfies, necessitates⟩ := explanation
    cases constraint <;> exact satisfies

def vacuousStructuralNecessity :
    StructuralExplanationContext
      ExplanationModel ExplanationConstraint ExplanationPhenomenon
        ExplanationRegime where
  satisfies
    | .control, .control, .control => True
    | _, _, _ => False
  phenomenonObtains
    | .control, .control, .control => True
    | _, _, _ => False

theorem structural_necessity_can_hold_without_satisfied_structure :
    vacuousStructuralNecessity.ConstraintNecessitates
        .selected .selected .selected ∧
      (¬∃ model,
        vacuousStructuralNecessity.satisfies
          model .selected .selected) ∧
      ¬vacuousStructuralNecessity.StructurallyExplains
        .selected .selected .selected := by
  refine ⟨?_, ?_, ?_⟩
  · intro model satisfies
    cases model <;> exact False.elim satisfies
  · intro witness
    obtain ⟨_model, satisfies⟩ := witness
    cases _model <;> exact satisfies
  · intro explanation
    obtain ⟨constraint, satisfies, _necessitates⟩ := explanation
    cases constraint <;> exact satisfies

theorem mechanistic_and_structural_failures_retain_realized_control_explanations :
    ¬predictionWithoutMechanism.componentIn
        .selected .selected .selected ∧
      predictionWithoutMechanism.MechanisticallyExplains
        .control .control ∧
      ¬obtainsWithoutConstraint.satisfies
        .selected .selected .selected ∧
      obtainsWithoutConstraint.StructurallyExplains
        .control .control .control ∧
      ¬vacuousStructuralNecessity.satisfies
        .selected .selected .selected ∧
      vacuousStructuralNecessity.StructurallyExplains
        .control .control .control := by
  refine ⟨id, ?_, id, ?_, id, ?_⟩
  · exact ⟨⟨.control, .control, .control,
      trivial, trivial, trivial, trivial⟩, trivial⟩
  · refine ⟨.control, trivial, ?_⟩
    intro model satisfies
    cases model <;> exact satisfies
  · refine ⟨.control, trivial, ?_⟩
    intro model satisfies
    cases model <;> exact satisfies

inductive TestDomain where
  | first
  | second
  | control
deriving DecidableEq

inductive ExplanationScheme where
  | selected
  | control
deriving DecidableEq

def singleDomainScheme :
    UnificationContext
      ExplanationScheme TestDomain ExplanationPhenomenon
        ExplanationRegime where
  appliesTo
    | .selected, .first, .selected => True
    | .control, .first, .control => True
    | .control, .second, .control => True
    | _, _, _ => False
  derives
    | .selected, .first, .selected, .selected => True
    | .control, .first, .control, .control => True
    | .control, .second, .control, .control => True
    | _, _, _, _ => False

theorem explaining_one_domain_does_not_establish_unification :
    singleDomainScheme.derives .selected .first .selected .selected ∧
      ¬singleDomainScheme.UnifiesAcrossDomains
        .selected .selected .selected := by
  constructor
  · trivial
  · intro unifies
    obtain
      ⟨firstDomain, secondDomain, distinct,
        firstApplies, secondApplies,
        firstDerives, secondDerives⟩ := unifies
    cases firstDomain <;> cases secondDomain <;>
      simp [singleDomainScheme] at firstApplies secondApplies distinct

def twoDomainApplicationWithoutDerivation :
    UnificationContext
      ExplanationScheme TestDomain ExplanationPhenomenon
        ExplanationRegime where
  appliesTo
    | .selected, .first, .selected => True
    | .selected, .second, .selected => True
    | .control, .first, .control => True
    | .control, .second, .control => True
    | _, _, _ => False
  derives
    | .control, .first, .control, .control => True
    | .control, .second, .control, .control => True
    | _, _, _, _ => False

theorem applying_one_scheme_to_two_domains_without_deriving_them_is_not_unification :
    twoDomainApplicationWithoutDerivation.appliesTo
        .selected .first .selected ∧
      twoDomainApplicationWithoutDerivation.appliesTo
        .selected .second .selected ∧
        ¬twoDomainApplicationWithoutDerivation.UnifiesAcrossDomains
          .selected .selected .selected := by
  refine ⟨trivial, trivial, ?_⟩
  intro unifies
  obtain
    ⟨_firstDomain, _secondDomain, _distinct,
      _firstApplication, _secondApplication,
        firstDerivation, _secondDerivation⟩ := unifies
  cases _firstDomain <;> exact firstDerivation

inductive TestMicrodescription where
  | first
  | second
  | control
deriving DecidableEq

inductive TestMacrodescription where
  | selected
  | control
deriving DecidableEq

inductive TestFeature where
  | selected
  | control
deriving DecidableEq

inductive TestBehavior where
  | selected
  | control
deriving DecidableEq

def robustBehaviorWithoutSharedFeature :
    UniversalityExplanationContext
      TestMicrodescription TestMacrodescription TestFeature TestBehavior where
  realization :=
    { realizes
        | .first, .selected => True
        | .second, .selected => True
        | .control, .control => True
        | _, _ => False
      microSupports
        | .first, .selected => True
        | .second, .selected => True
        | .control, .control => True
        | _, _ => False
      macroExhibits
        | .selected, .selected => True
        | .control, .control => True
        | _, _ => False }
  hasFeature
    | .first, .selected => True
    | .control, .control => True
    | _, _ => False

theorem robust_behavior_does_not_identify_a_shared_universality_feature :
    robustBehaviorWithoutSharedFeature.realization.RobustlyRealized
        .selected .selected ∧
      ¬∃ feature,
        robustBehaviorWithoutSharedFeature.AllRealizersShare
          .selected feature := by
  constructor
  · refine ⟨⟨.first, trivial⟩, trivial, ?_⟩
    intro microDescription realizes
    cases microDescription <;> exact realizes
  · intro sharedFeature
    obtain ⟨feature, shared⟩ := sharedFeature
    cases feature with
    | selected => exact shared .second trivial
    | control => exact shared .first trivial

def singletonRobustFeature :
    UniversalityExplanationContext
      TestMicrodescription TestMacrodescription TestFeature TestBehavior where
  realization :=
    { realizes
        | .first, .selected => True
        | .first, .control => True
        | .second, .control => True
        | _, _ => False
      microSupports
        | .first, .selected => True
        | .first, .control => True
        | .second, .control => True
        | _, _ => False
      macroExhibits
        | .selected, .selected => True
        | .control, .control => True
        | _, _ => False }
  hasFeature
    | .first, .selected => True
    | .first, .control => True
    | .second, .control => True
    | _, _ => False

theorem one_robust_realizer_is_not_a_universality_explanation :
    singletonRobustFeature.AllRealizersShare .selected .selected ∧
      singletonRobustFeature.FeatureControls .selected .selected ∧
        singletonRobustFeature.realization.RobustlyRealized
          .selected .selected ∧
          ¬singletonRobustFeature.UniversalityExplains
            .selected .selected .selected := by
  refine
    ⟨?_, ?_, ⟨⟨.first, trivial⟩, trivial, ?_⟩, ?_⟩
  · intro microDescription realizes
    cases microDescription <;> exact realizes
  · intro microDescription feature
    cases microDescription <;> exact feature
  · intro microDescription realizes
    cases microDescription <;> exact realizes
  intro explanation
  obtain
    ⟨firstMicro, secondMicro, _firstRealizes, _secondRealizes, distinct⟩ :=
      explanation.1
  cases firstMicro <;> cases secondMicro <;>
    simp [singletonRobustFeature]
      at _firstRealizes _secondRealizes distinct

theorem unification_and_universality_failures_retain_nonvacuous_controls :
    singleDomainScheme.UnifiesAcrossDomains
        .control .control .control ∧
      twoDomainApplicationWithoutDerivation.UnifiesAcrossDomains
        .control .control .control ∧
      singletonRobustFeature.UniversalityExplains
        .control .control .control ∧
      robustBehaviorWithoutSharedFeature.realization.realizes
        .control .control ∧
      robustBehaviorWithoutSharedFeature.hasFeature
        .control .control := by
  refine ⟨⟨.first, .second, by decide,
    trivial, trivial, trivial, trivial⟩,
    ⟨.first, .second, by decide,
      trivial, trivial, trivial, trivial⟩, ?_, trivial, trivial⟩
  refine ⟨⟨.first, .second, trivial, trivial, by decide⟩,
    ?_, ?_, ⟨⟨.first, trivial⟩, trivial, ?_⟩⟩
  · intro microDescription realizes
    cases microDescription <;> exact realizes
  · intro microDescription feature
    cases microDescription <;> exact feature
  · intro microDescription realizes
    cases microDescription <;> exact realizes

inductive DualDescription where
  | calculational
  | target
  | control
deriving DecidableEq

inductive DualObservable where
  | selected
  | control
deriving DecidableEq

inductive DualValue where
  | selected
  | control
deriving DecidableEq

def empiricallyDualWithoutExplanationTransfer :
    DualityExplanationContext
      DualDescription DualObservable DualValue ExplanationRegime where
  duality :=
    { observableIn
        | .calculational, .selected, .selected => True
        | .target, .selected, .selected => True
        | .control, .control, .control => True
        | _, _, _ => False
      predicts
        | .calculational, .selected, .selected, .selected => True
        | .target, .selected, .selected, .selected => True
        | .control, .control, .control, .control => True
        | _, _, _, _ => False
      translateObservable := fun _ _ observable => observable
      physicallyDual
        | .calculational, .target, .selected => True
        | .control, .control, .control => True
        | _, _, _ => False }
  calculationExplains
    | .calculational, .selected, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False

theorem dual_descriptions_have_mapped_empirical_agreement :
    empiricallyDualWithoutExplanationTransfer.duality.MappedEmpiricalAgreementAt
      .calculational .target .selected
        (fun observable => observable = .selected) := by
  refine ⟨⟨.selected, rfl, trivial⟩, ?_⟩
  intro observable selected observableIn
  subst observable
  exact ⟨trivial, fun value => by
    cases value <;> simp [empiricallyDualWithoutExplanationTransfer]⟩

theorem empirical_duality_does_not_by_itself_transfer_explanation :
    empiricallyDualWithoutExplanationTransfer.duality.MappedEmpiricalAgreementAt
        .calculational .target .selected
          (fun observable => observable = .selected) ∧
      empiricallyDualWithoutExplanationTransfer.calculationExplains
        .calculational .selected .selected ∧
      ¬empiricallyDualWithoutExplanationTransfer.calculationExplains
        .target .selected .selected := by
  exact
    ⟨dual_descriptions_have_mapped_empirical_agreement,
      trivial, id⟩

theorem mapped_agreement_and_source_explanation_do_not_supply_explanation_transfer_bridge :
    empiricallyDualWithoutExplanationTransfer.duality.MappedEmpiricalAgreementAt
        .calculational .target .selected
          (fun observable => observable = .selected) ∧
      empiricallyDualWithoutExplanationTransfer.calculationExplains
        .calculational .selected .selected ∧
      ¬empiricallyDualWithoutExplanationTransfer.ExplanationTransferBridge := by
  refine ⟨dual_descriptions_have_mapped_empirical_agreement, trivial, ?_⟩
  intro bridge
  have target := bridge
    .calculational .target .selected .selected trivial trivial
  exact target

theorem dual_explanations_distinguish_descriptions_observables_regimes_and_controls :
    empiricallyDualWithoutExplanationTransfer.duality.physicallyDual
        .calculational .target .selected ∧
      empiricallyDualWithoutExplanationTransfer.duality.observableIn
        .calculational .selected .selected ∧
      empiricallyDualWithoutExplanationTransfer.duality.predicts
        .target .selected .selected .selected ∧
      empiricallyDualWithoutExplanationTransfer.calculationExplains
        .calculational .selected .selected ∧
      ¬empiricallyDualWithoutExplanationTransfer.calculationExplains
        .target .selected .selected ∧
      empiricallyDualWithoutExplanationTransfer.duality.physicallyDual
        .control .control .control ∧
      empiricallyDualWithoutExplanationTransfer.duality.observableIn
        .control .control .control ∧
      empiricallyDualWithoutExplanationTransfer.duality.predicts
        .control .control .control .control ∧
      empiricallyDualWithoutExplanationTransfer.calculationExplains
        .control .control .control := by
  simp [empiricallyDualWithoutExplanationTransfer]

end Countermodels

end PhysicsLogic.Paradigm.ExplanationModes
